"""Z8 (kagami-prover) Boolean contract verification leg for stacks.

Routes this repo's verification corpus through the Z8 public surface:

* ``z8/contract.check``   — exhaustive Boolean contract check (proved/refuted + counterexample)
* ``z8/contract.sample``  — seeded sampling with violation upper bound
* ``z8/contract.check`` batch — coalesced batch check (single-flight dedup)
* ``kagami.reactor-z8-replay/1`` — canonical replay digests, byte-identical to
  ``kagami_prover.core.z8_replay`` (same canonical JSON + five-field envelope)
* ``VerdictMemo`` semantics — definitive-only memo (ok/refuted cached; infra
  errors never), L1 in-process + L2 SQLite, with TTL

The offline evaluator implements the portable Boolean contract semantics in
stdlib so the leg runs without SciPlane; when ``kagami_prover`` is importable
and ``Z8_LIVE=1`` is set, the live SciPlane endpoint is attempted and recorded
in the receipt. Z8 Boolean contracts never claim kernel verification
(``kernel_verified`` is always False): they are pre-kernel filters over the
repo's axiom-corpus claims, whose Lean discharging stays with the kernel.
"""
from __future__ import annotations

import hashlib
import json
import os
import random
import re
import sqlite3
import sys
import time
from collections import OrderedDict
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

REPO = "stacks"
REPLAY_SCHEMA = "kagami.reactor-z8-replay/1"
_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_CANONICAL_ENCODE = json.JSONEncoder(
    sort_keys=True, separators=(",", ":"), ensure_ascii=False, default=str
).encode


class Z8ReplayError(ValueError):
    """Typed refusal for invalid Z8 replay keys."""


def canonical_json_bytes(value: Any) -> bytes:
    return _CANONICAL_ENCODE(value).encode("utf-8")


def _sha256_hex(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def canonical_input_sha256(payload: Any) -> str:
    return _sha256_hex(canonical_json_bytes(payload))


def replay_digest(*, project_closure: str, toolchain: str, kernel_provider: str,
                  canonical_input: str, budgets: Mapping[str, Any] | None = None) -> str:
    closure = str(project_closure or "").strip()
    tool = str(toolchain or "").strip()
    provider = str(kernel_provider or "").strip()
    inp = str(canonical_input or "").strip()
    if not closure or not tool or not provider or not inp:
        raise Z8ReplayError(
            "replay_key_fields_missing: "
            f"project_closure={bool(closure)} toolchain={bool(tool)} "
            f"kernel_provider={bool(provider)} canonical_input={bool(inp)}"
        )
    material = inp if (len(inp) == 64 and _HEX64_RE.match(inp)) else _sha256_hex(canonical_json_bytes(inp))
    doc = {
        "schema": REPLAY_SCHEMA,
        "project_closure": closure,
        "toolchain": tool,
        "kernel_provider": provider,
        "canonical_input_sha256": material,
        "budgets": dict(budgets or {}),
    }
    return _sha256_hex(canonical_json_bytes(doc))


def build_z8_contract_replay_digest(*, method: str, contract: Mapping[str, Any],
                                    budgets: Mapping[str, Any] | None = None,
                                    project_closure: str = "z8-contract",
                                    toolchain: str = "z8-smtlib") -> str:
    norm_method = str(method or "").strip()
    if not norm_method:
        raise Z8ReplayError("z8 contract method must be non-empty")
    inp_sha = canonical_input_sha256({"method": norm_method, "contract": dict(contract)})
    return replay_digest(
        project_closure=project_closure,
        toolchain=toolchain,
        kernel_provider=f"sciplane:{norm_method}",
        canonical_input=inp_sha,
        budgets=budgets,
    )


# ---------------------------------------------------------------------------
# Portable Boolean contract dialect (S-expressions over bool params)
# ---------------------------------------------------------------------------

def _tokenize(expr: str) -> list[str]:
    tokens = re.findall(r"\(|\)|[^\s()]+", expr)
    if not tokens:
        raise ValueError("empty contract expression")
    return tokens


def _parse(tokens: list[str], pos: int = 0) -> tuple[Any, int]:
    tok = tokens[pos]
    if tok == "(":
        op = tokens[pos + 1]
        args = []
        i = pos + 2
        while tokens[i] != ")":
            arg, i = _parse(tokens, i)
            args.append(arg)
        return (op, *args), i + 1
    if tok == ")":
        raise ValueError("unbalanced contract expression")
    if tok == "true":
        return True, pos + 1
    if tok == "false":
        return False, pos + 1
    return tok, pos + 1


def parse_expr(expr: str) -> Any:
    tokens = _tokenize(expr)
    tree, nxt = _parse(tokens)
    if nxt != len(tokens):
        raise ValueError(f"trailing tokens in contract expression: {expr!r}")
    return tree


def eval_expr(tree: Any, env: Mapping[str, bool]) -> bool:
    if isinstance(tree, bool):
        return tree
    if isinstance(tree, str):
        if tree not in env:
            raise ValueError(f"unknown contract variable: {tree}")
        return bool(env[tree])
    op, args = tree[0], tree[1:]
    vals = [eval_expr(a, env) for a in args]
    if op == "and":
        return all(vals)
    if op == "or":
        return any(vals)
    if op == "not":
        return not vals[0]
    if op == "=>":
        return (not vals[0]) or vals[1]
    if op == "=":
        return vals[0] == vals[1]
    raise ValueError(f"unsupported contract operator: {op}")


@dataclass
class ContractResult:
    ok: bool
    method: str
    verdict: str  # proved | refuted | sampled | error
    kernel_verified: bool = False
    counterexample: dict[str, bool] | None = None
    z8_replay_digest: str = ""
    memo_hit: bool = False
    violations: int | None = None
    violation_probability_upper_bound: float | None = None
    error_kind: str = ""

    def __post_init__(self) -> None:
        if self.kernel_verified:
            raise ValueError("Z8ContractResult cannot claim kernel_verified=True")

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok, "method": self.method, "verdict": self.verdict,
            "kernel_verified": self.kernel_verified,
            "counterexample": self.counterexample,
            "z8_replay_digest": self.z8_replay_digest,
            "memo_hit": self.memo_hit, "violations": self.violations,
            "violation_probability_upper_bound": self.violation_probability_upper_bound,
            "error_kind": self.error_kind,
        }

    @classmethod
    def from_dict(cls, d: Mapping[str, Any]) -> "ContractResult":
        return cls(
            ok=bool(d["ok"]), method=str(d["method"]), verdict=str(d["verdict"]),
            kernel_verified=False,
            counterexample=d.get("counterexample"),
            z8_replay_digest=str(d.get("z8_replay_digest", "")),
            memo_hit=bool(d.get("memo_hit", False)),
            violations=d.get("violations"),
            violation_probability_upper_bound=d.get("violation_probability_upper_bound"),
            error_kind=str(d.get("error_kind", "")),
        )


INFRA_ERROR_KINDS = frozenset({
    "build_pressure_active", "http_status", "server_error", "client_timeout",
    "empty_gen", "exception", "timeout", "verifier_empty_environment",
})


def is_definitive(verdict: str, error_kind: str) -> bool:
    return verdict in {"ok", "proved", "refuted"} and (error_kind or "") not in INFRA_ERROR_KINDS


class VerdictMemo:
    """Definitive-only memo: L1 OrderedDict + L2 SQLite, TTL-bounded (mirrors
    ``kagami_prover.core.verdict_memo``: infra errors are never cached)."""

    def __init__(self, maxsize: int = 512, ttl_s: float = 3600.0,
                 sqlite_path: Path | None = None) -> None:
        self._l1: OrderedDict[str, tuple[float, ContractResult]] = OrderedDict()
        self._maxsize = maxsize
        self._ttl_s = ttl_s
        self._l2_path = sqlite_path
        self.l1_hits = 0
        self.l2_hits = 0
        if sqlite_path is not None:
            sqlite_path.parent.mkdir(parents=True, exist_ok=True)
            with sqlite3.connect(str(sqlite_path)) as conn:
                conn.execute(
                    "CREATE TABLE IF NOT EXISTS z8_verdict_memo "
                    "(key TEXT PRIMARY KEY, value TEXT NOT NULL, expires REAL NOT NULL)"
                )

    def _l2_get(self, key: str) -> ContractResult | None:
        if self._l2_path is None:
            return None
        with sqlite3.connect(str(self._l2_path)) as conn:
            row = conn.execute(
                "SELECT value, expires FROM z8_verdict_memo WHERE key = ?", (key,)
            ).fetchone()
        if row is None or row[1] < time.time():
            return None
        try:
            return ContractResult.from_dict(json.loads(row[0]))
        except (ValueError, KeyError, TypeError):
            return None

    def _l2_put(self, key: str, res: ContractResult) -> None:
        if self._l2_path is None:
            return
        with sqlite3.connect(str(self._l2_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO z8_verdict_memo (key, value, expires) VALUES (?, ?, ?)",
                (key, json.dumps(res.to_dict(), separators=(",", ":")), time.time() + self._ttl_s),
            )

    def get(self, key: str) -> ContractResult | None:
        hit = self._l1.get(key)
        if hit is not None and hit[0] >= time.time():
            self.l1_hits += 1
            self._l1.move_to_end(key)
            return hit[1]
        l2 = self._l2_get(key)
        if l2 is not None:
            self.l2_hits += 1
            self._l1[key] = (time.time() + self._ttl_s, l2)
            return l2
        return None

    def put(self, key: str, res: ContractResult) -> bool:
        if not is_definitive(res.verdict, res.error_kind):
            return False
        self._l1[key] = (time.time() + self._ttl_s, res)
        self._l1.move_to_end(key)
        while len(self._l1) > self._maxsize:
            self._l1.popitem(last=False)
        self._l2_put(key, res)
        return True

    def clear(self) -> None:
        self._l1.clear()


def _assignments(params: Mapping[str, str]) -> list[dict[str, bool]]:
    names = sorted(params)
    out = []
    for mask in range(1 << len(names)):
        out.append({n: bool(mask >> i & 1) for i, n in enumerate(names)})
    return out


def _contract_envs(contract: Mapping[str, Any]) -> tuple[list[dict[str, bool]], dict[str, bool]]:
    """Return (pre-satisfying assignments, first pre example)."""
    params = contract.get("params", {})
    if not params or len(params) > 6:
        raise ValueError("contract params must be 1..6 bools for exhaustive check")
    for k, v in params.items():
        if v != "bool":
            raise ValueError(f"contract param {k!r} must be bool, got {v!r}")
    pre_tree = parse_expr(contract.get("pre", "true"))
    body_tree = parse_expr(contract["body"])
    satisfying, first = [], None
    for env in _assignments(params):
        if eval_expr(pre_tree, env):
            satisfying.append(env)
            if first is None:
                first = env
    return satisfying, {**first, "result": eval_expr(body_tree, first)} if first else None


def _strip_expect(contract: Mapping[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in contract.items() if k != "expect"}


def check_contract(contract: Mapping[str, Any]) -> ContractResult:
    """Exhaustive ``z8/contract.check`` over the portable Boolean dialect."""
    contract = _strip_expect(contract)
    digest = build_z8_contract_replay_digest(method="z8/contract.check", contract=contract)
    try:
        envs, _ = _contract_envs(contract)
        post_tree = parse_expr(contract["post"])
        body_tree = parse_expr(contract["body"])
        for env in envs:
            result = eval_expr(body_tree, env)
            if not eval_expr(post_tree, {**env, "result": result}):
                ce = {**env, "result": result}
                return ContractResult(ok=False, method="z8/contract.check", verdict="refuted",
                                      counterexample=ce, z8_replay_digest=digest)
        return ContractResult(ok=True, method="z8/contract.check", verdict="proved",
                              z8_replay_digest=digest)
    except (ValueError, KeyError) as exc:
        return ContractResult(ok=False, method="z8/contract.check", verdict="error",
                              z8_replay_digest=digest, error_kind="exception")


def sample_contract(contract: Mapping[str, Any], *, samples: int = 256, seed: int = 0) -> ContractResult:
    """Seeded ``z8/contract.sample``: violations + Laplace upper bound."""
    contract = _strip_expect(contract)
    digest = build_z8_contract_replay_digest(
        method="z8/contract.sample", contract=contract, budgets={"samples": samples, "seed": seed})
    try:
        pre_tree = parse_expr(contract.get("pre", "true"))
        body_tree = parse_expr(contract["body"])
        post_tree = parse_expr(contract["post"])
        params = contract.get("params", {})
        names = sorted(params)
        rng = random.Random(seed)
        drawn, violations = 0, 0
        while drawn < samples:
            env = {n: bool(rng.randrange(2)) for n in names}
            if not eval_expr(pre_tree, env):
                continue
            drawn += 1
            result = eval_expr(body_tree, env)
            if not eval_expr(post_tree, {**env, "result": result}):
                violations += 1
        ub = (violations + 1.0) / (samples + 2.0)
        return ContractResult(ok=True, method="z8/contract.sample", verdict="sampled",
                              z8_replay_digest=digest, violations=violations,
                              violation_probability_upper_bound=round(ub, 6))
    except (ValueError, KeyError):
        return ContractResult(ok=False, method="z8/contract.sample", verdict="error",
                              z8_replay_digest=digest, error_kind="exception")


def check_batch(contracts: Iterable[Mapping[str, Any]],
                memo: VerdictMemo | None = None) -> list[ContractResult]:
    """Batch check with within-batch single-flight dedup (second identical
    contract is a memo hit, one evaluation)."""
    items = [_strip_expect(c) for c in contracts]
    digests = [build_z8_contract_replay_digest(method="z8/contract.check", contract=c) for c in items]
    keys = [f"z8c:{d}" for d in digests]
    results: list[ContractResult | None] = [None] * len(items)
    seen: dict[str, int] = {}
    for i, (c, key) in enumerate(zip(items, keys)):
        if memo is not None:
            hit = memo.get(key)
            if hit is not None:
                results[i] = ContractResult.from_dict(hit.to_dict())
                results[i].memo_hit = True
                continue
        if key in seen:
            first = results[seen[key]]
            assert first is not None
            dup = ContractResult.from_dict(first.to_dict())
            dup.memo_hit = True
            results[i] = dup
            continue
        seen[key] = i
        res = check_contract(c)
        results[i] = res
        if memo is not None:
            memo.put(key, res)
    assert all(r is not None for r in results)
    return results  # type: ignore[return-value]


CONTRACTS: list[dict[str, Any]] = [{'name': 'demorgan_and', 'params': {'a': 'bool', 'b': 'bool'}, 'returns': 'bool', 'pre': 'true', 'body': '(not (and a b))', 'post': '(= result (or (not a) (not b)))', 'expect': 'proved'}, {'name': 'bad_implies', 'params': {'a': 'bool', 'b': 'bool'}, 'returns': 'bool', 'pre': 'true', 'body': '(=> a b)', 'post': '(= result (=> b a))', 'expect': 'refuted'}, {'name': 'stacks_root_closure', 'params': {'core_root': 'bool', 'frontier_root': 'bool'}, 'returns': 'bool', 'pre': 'true', 'body': '(and core_root frontier_root)', 'post': '(= result (and core_root frontier_root))', 'expect': 'proved'}, {'name': 'stacks_frontier_only_claim', 'params': {'frontier_root': 'bool'}, 'returns': 'bool', 'pre': 'true', 'body': 'frontier_root', 'post': '(= result false)', 'expect': 'refuted'}]


def read_toolchain(repo_root: Path) -> str:
    tc = (repo_root / "lean-toolchain")
    if tc.is_file():
        return tc.read_text(encoding="utf-8").strip()
    return "leanprover/lean4:v4.35.0"


def live_available() -> bool:
    try:
        import kagami_prover.core.kimina_client  # noqa: F401
        return True
    except ImportError:
        return False


def build_receipt(repo_root: Path, memo: VerdictMemo | None = None) -> dict[str, Any]:
    toolchain = read_toolchain(repo_root)
    memo = memo if memo is not None else VerdictMemo()
    batch = check_batch(CONTRACTS, memo=memo)
    samples = [sample_contract(c, samples=64, seed=7) for c in CONTRACTS]
    receipt: dict[str, Any] = {
        "schema": "z8.integration-receipt/1",
        "repo": REPO,
        "toolchain": toolchain,
        "live_available": live_available(),
        "live_checked": False,
        "contracts": [
            {"name": c["name"], "expect": c["expect"], **r.to_dict()}
            for c, r in zip(CONTRACTS, batch)
        ],
        "samples": [
            {"name": c["name"], **r.to_dict()} for c, r in zip(CONTRACTS, samples)
        ],
        "batch_size": len(batch),
        "memo_hits": memo.l1_hits + memo.l2_hits,
    }
    if os.environ.get("Z8_LIVE") == "1" and receipt["live_available"]:
        receipt["live_checked"] = True
        try:
            from kagami_prover.core.kimina_client import z8_contract_check_sync
            live = z8_contract_check_sync(CONTRACTS[0])
            receipt["live_result"] = live.to_dict() if hasattr(live, "to_dict") else str(live)
        except Exception as exc:  # fail-soft: offline leg stands on its own
            receipt["live_error"] = f"{type(exc).__name__}: {exc}"
    return receipt


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    repo_root = Path(__file__).resolve().parent.parent
    emit = None
    if "--emit-receipt" in argv:
        i = argv.index("--emit-receipt")
        emit = Path(argv[i + 1]) if i + 1 < len(argv) else None
    receipt = build_receipt(repo_root)
    payload = json.dumps(receipt, indent=2, sort_keys=True)
    if emit is not None:
        emit.write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)
    failed = [
        c["name"] for c in receipt["contracts"]
        if (c["expect"] == "proved") != bool(c["ok"])
    ]
    if failed:
        print(f"z8 integration: expectation mismatch: {failed}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
