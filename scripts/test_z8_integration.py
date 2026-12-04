"""Warden: the stacks Z8 leg is live (contract/sample/batch/replay/memo)."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest

_REPO_ROOT = Path(__file__).resolve().parent.parent
_mod_path = _REPO_ROOT / "scripts" / "z8_integration.py"
_spec = importlib.util.spec_from_file_location("z8_integration", _mod_path)
assert _spec is not None and _spec.loader is not None
z8 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(z8)

DEMORGAN = {
    "name": "demorgan_and",
    "params": {"a": "bool", "b": "bool"},
    "returns": "bool",
    "pre": "true",
    "body": "(not (and a b))",
    "post": "(= result (or (not a) (not b)))",
}
BAD_IMPLIES = {
    "name": "bad_implies",
    "params": {"a": "bool", "b": "bool"},
    "returns": "bool",
    "pre": "true",
    "body": "(=> a b)",
    "post": "(= result (=> b a))",
}


def test_golden_digest_byte_compatible_with_kagami_prover() -> None:
    # Pinned from kagami_prover.core.z8_replay.build_z8_contract_replay_digest
    assert z8.build_z8_contract_replay_digest(
        method="z8/contract.check", contract=DEMORGAN
    ) == "ed7112cfd8b514c4c23e88431ea27c986d1eb18dbd88a9088b8c9e28a7f8bfe4"
    assert z8.build_z8_contract_replay_digest(
        method="z8/contract.sample", contract=DEMORGAN,
        budgets={"samples": 64, "seed": 7},
    ) == "53ddd6cd3e062bd8ae63dc1d86286b434c36505182eff45ffd307cf2ad58e4f9"


def test_contract_check_proved_and_refuted() -> None:
    proved = z8.check_contract(DEMORGAN)
    assert proved.ok is True and proved.verdict == "proved"
    assert proved.kernel_verified is False
    refuted = z8.check_contract(BAD_IMPLIES)
    assert refuted.ok is False and refuted.verdict == "refuted"
    assert refuted.counterexample is not None
    assert set(refuted.counterexample) == {"a", "b", "result"}


def test_sample_deterministic_and_method_sensitive() -> None:
    s1 = z8.sample_contract(DEMORGAN, samples=64, seed=7)
    s2 = z8.sample_contract(DEMORGAN, samples=64, seed=7)
    assert s1.to_dict() == s2.to_dict()
    assert s1.violations == 0
    assert 0.0 < (s1.violation_probability_upper_bound or 0.0) < 0.1
    c = z8.check_contract(DEMORGAN)
    assert c.z8_replay_digest != s1.z8_replay_digest


def test_batch_single_flight_and_order() -> None:
    memo = z8.VerdictMemo()
    out = z8.check_batch([DEMORGAN, BAD_IMPLIES, DEMORGAN], memo=memo)
    assert [r.verdict for r in out] == ["proved", "refuted", "proved"]
    assert out[0].memo_hit is False and out[2].memo_hit is True
    assert out[0].z8_replay_digest == out[2].z8_replay_digest


def test_memo_definitive_only_and_l2_roundtrip(tmp_path) -> None:
    db = tmp_path / "z8.sqlite"
    m1 = z8.VerdictMemo(sqlite_path=db)
    err = z8.ContractResult(ok=False, method="m", verdict="error", error_kind="timeout")
    assert m1.put("z8c:err", err) is False  # infra errors are never cached
    ref = z8.check_contract(BAD_IMPLIES)
    assert m1.put("z8c:ref", ref) is True
    m2 = z8.VerdictMemo(sqlite_path=db)
    hit = m2.get("z8c:ref")
    assert hit is not None and hit.verdict == "refuted" and hit.kernel_verified is False
    assert m2.l2_hits == 1


def test_replay_digest_fields_required_and_sensitive() -> None:
    d1 = z8.replay_digest(project_closure="x", toolchain="t", kernel_provider="p",
                          canonical_input="abc")
    d2 = z8.replay_digest(project_closure="y", toolchain="t", kernel_provider="p",
                          canonical_input="abc")
    assert len(d1) == 64 and d1 != d2
    with pytest.raises(z8.Z8ReplayError):
        z8.replay_digest(project_closure="", toolchain="t", kernel_provider="p",
                         canonical_input="abc")


def test_receipt_schema_and_toolchain_pin() -> None:
    receipt = z8.build_receipt(_REPO_ROOT)
    assert receipt["schema"] == "z8.integration-receipt/1"
    assert receipt["repo"] == z8.REPO
    tc_file = _REPO_ROOT / "lean-toolchain"
    if tc_file.is_file():
        assert receipt["toolchain"] == tc_file.read_text().strip()
    assert receipt["batch_size"] == len(receipt["contracts"]) >= 3
    for c in receipt["contracts"]:
        assert c["kernel_verified"] is False  # Z8 contracts never claim kernel proof
        assert len(c["z8_replay_digest"]) == 64
        assert (c["expect"] == "proved") == bool(c["ok"])
    json.dumps(receipt)  # serializable


def test_kernel_verified_true_refused() -> None:
    with pytest.raises(ValueError, match="kernel_verified"):
        z8.ContractResult(ok=True, method="m", verdict="proved", kernel_verified=True)
