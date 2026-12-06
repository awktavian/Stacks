"""Offline toolchain-pin and own-import regression checks.

Run: python3 -m unittest discover -s tests -p "test_toolchain_pin.py" -v
No Lake build, no compiler, no dependency download: three root files
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), optionally the
fetched Mathlib checkout under `.lake/packages/mathlib` (gitignored and
regenerable, so its crosscheck legs run only when present), and one
`git grep` scan of tracked `.lean` contents.

Why this exists, part 1 (pin consistency): the Tri-foam pin
(b52197b6 / c8329496f) moved `lean-toolchain` v4.35.0-rc4 -> v4.35.0 and
Mathlib 1f414401 -> 56a00585 by hand, re-pinning all inherited deps from
Mathlib's own manifest ("crosscheck ALL MATCH"). That crosscheck lived
only in the commit message. A partial bump -- toolchain without
manifest, manifest without lakefile, or an inherited dep pinned off
Mathlib's manifest -- breaks `lake build` obscurely and is currently
caught by nothing faster than a full build. These tests pin the
in-repo legs always, and the Mathlib-manifest legs whenever the
checkout is present.

Why this exists, part 2 (own imports): `test_root_module_coverage`
guards the three root files only. A dangling own-module import in any
of the other tracked `.lean` files (320,860 own imports at the current
pin) is invisible to the offline suite and surfaces only in a full
build. This scan resolves every own-module import in tracked files
against the tracked module set. Measured ~50 s on this lane
(2026-12-06, `git grep -h ... HEAD -- '*.lean'` over 62,975 files);
sparse-safe because it reads git objects, not the working tree.

The scan must also cover the `import all <Module>` form (Lean's
module-system import-all modifier, `Lean.Elab.ParseImportsFast`:
`public? meta? import all? Module`): 1,657 own-module lines at the
current pin use it, and an earlier revision of this scan -- whose
pattern required the module name immediately after `import` -- missed
every one of them, so a dangling `import all StacksFrontier.…` name
passed this suite green and failed only in a full build.
`test_import_all_own_imports_are_scanned` pins that form.

The same holds for the wrapped form, the formatter's layout for long
names: the module name on the line after `import` (`public import`
then two-space-indented `StacksFrontier.…`). 1,822 such lines at the
current pin, every one an own-module import, were invisible to both
this scan (single-line `git grep` + same-line pattern, so the grep
never emitted them) and to the root-coverage scan's line pattern.
`test_multiline_own_imports_are_scanned` and
`test_import_pattern_covers_wrapped_and_all_forms` pin that form; the
grep leg now emits bare `…import (all)?` lines with `-A1` and the
patterns accept whitespace (including newlines) between tokens.
"""

import json
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

MATHLIB_REV_IN_LAKEFILE = re.compile(
    r'name\s*=\s*"mathlib".*?rev\s*=\s*"([0-9a-f]{40})"', re.DOTALL
)
# Whitespace between tokens is `\s+`, not `[ \t]+`: the formatter wraps
# long module names onto the next line (`public import\n  StacksFrontier.…`;
# 1,822 such lines at the current pin, every one an own-module import).
# A same-line-only pattern silently skipped every one of them. The
# `git grep` leg below must therefore also emit bare `…import (all)?`
# lines, with `-A1` supplying the wrapped name line (grep prints the
# match and its context contiguously, separated from other matches only
# by `--` lines that this anchored pattern never starts a match on).
OWN_IMPORT_LINE = re.compile(
    r"^[ \t]*(?:(?:public|private)\s+)?(?:meta\s+)?"
    r"import\s+(?:all\s+)?(StacksCore(?:\.\S+)?|StacksFrontier(?:\.\S+)?)",
    re.MULTILINE,
)
# Generous cap: the scan is measured at ~50 s; this only bounds a hung git.
GREP_TIMEOUT_S = 600


def _manifest_packages():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return {p["name"]: p for p in manifest["packages"]}


def _toolchain_version():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    return toolchain.split(":", 1)[1] if ":" in toolchain else toolchain


class PinConsistencyTest(unittest.TestCase):
    def test_lakefile_mathlib_rev_matches_manifest(self):
        """`lakefile.toml` and `lake-manifest.json` must name the same
        Mathlib commit; otherwise lake resolves a different Mathlib
        than the manifest records."""
        text = (ROOT / "lakefile.toml").read_text()
        match = MATHLIB_REV_IN_LAKEFILE.search(text)
        self.assertIsNotNone(match, "lakefile.toml names no mathlib rev")
        packages = _manifest_packages()
        self.assertEqual(
            match.group(1), packages["mathlib"]["rev"],
            "lakefile.toml mathlib rev != lake-manifest.json mathlib rev",
        )

    def test_cli_input_rev_matches_toolchain(self):
        """Mathlib's manifest pins `Cli` by toolchain tag (inputRev
        `v4.35.0`); a toolchain bump that leaves it stale builds
        against the old toolchain's Cli."""
        packages = _manifest_packages()
        self.assertEqual(
            packages["Cli"].get("inputRev"), _toolchain_version(),
            "lake-manifest.json Cli inputRev != lean-toolchain version",
        )

    @unittest.skipUnless(
        (ROOT / ".lake" / "packages" / "mathlib" / "lean-toolchain").is_file(),
        "Mathlib checkout not fetched (.lake is gitignored); "
        "in-repo pin legs above still run",
    )
    def test_mathlib_toolchain_matches_repo(self):
        """The fetched Mathlib must be built with the same toolchain
        this repo pins; a mismatch is the classic rc/final drift."""
        repo = (ROOT / "lean-toolchain").read_text().strip()
        mathlib = (
            ROOT / ".lake" / "packages" / "mathlib" / "lean-toolchain"
        ).read_text().strip()
        self.assertEqual(repo, mathlib, "Mathlib toolchain != repo toolchain")

    @unittest.skipUnless(
        (ROOT / ".lake" / "packages" / "mathlib" / "lake-manifest.json").is_file(),
        "Mathlib checkout not fetched (.lake is gitignored); "
        "in-repo pin legs above still run",
    )
    def test_inherited_revs_match_mathlib_manifest(self):
        """Every inherited package must be pinned at the rev Mathlib's
        own manifest records -- the manual crosscheck the Tri-foam
        pin commit message performed, now enforced."""
        mathlib_manifest = json.loads(
            (ROOT / ".lake" / "packages" / "mathlib" / "lake-manifest.json").read_text()
        )
        mathlib_packages = {p["name"]: p for p in mathlib_manifest["packages"]}
        for name, package in sorted(_manifest_packages().items()):
            if not package.get("inherited") or name not in mathlib_packages:
                continue
            self.assertEqual(
                package["rev"], mathlib_packages[name]["rev"],
                f"inherited package {name} is pinned off Mathlib's manifest",
            )


class OwnImportResolutionTest(unittest.TestCase):
    def test_all_own_imports_resolve(self):
        """Every own-module import in every tracked `.lean` file names
        a tracked module; a dangling name fails only in a full build
        without this scan."""
        listing = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "--", "*.lean"],
            capture_output=True, text=True, check=True,
        ).stdout.splitlines()
        modules = {f[:-5].replace("/", ".") for f in listing if f}
        modules.update(("StacksCore", "StacksFrontier"))
        grep = subprocess.run(
            [
                "git", "-C", str(ROOT), "grep", "-h", "-E", "-A1",
                r"^[[:space:]]*(public |private )?(meta )?import (all )?"
                r"(StacksCore|StacksFrontier)([.]|$)"
                r"|^[[:space:]]*(public |private )?(meta )?import( all)?[[:space:]]*$",
                "HEAD", "--", "*.lean",
            ],
            capture_output=True, text=True, check=True, timeout=GREP_TIMEOUT_S,
        ).stdout
        unresolved = set()
        for match in OWN_IMPORT_LINE.finditer(grep):
            name = match.group(1)
            if name not in modules:
                unresolved.add(name)
        self.assertEqual(
            unresolved, set(),
            f"own-module imports with no tracked file: {sorted(unresolved)[:20]}"
            + (f" (+{len(unresolved) - 20} more)" if len(unresolved) > 20 else ""),
        )

    def test_import_all_own_imports_are_scanned(self):
        """The `import all <OwnModule>` form must be extracted by the
        scan's line pattern; the pre-fix pattern required the module
        name immediately after `import` and silently skipped all
        1,657 such lines (a dangling name among them passed green)."""
        samples = {
            "import all StacksFrontier.DoesNotExist": "StacksFrontier.DoesNotExist",
            "import all StacksFrontier.Algebra.Category.Grp.DirectSumCoproduct": (
                "StacksFrontier.Algebra.Category.Grp.DirectSumCoproduct"
            ),
            "import StacksFrontier.DoesNotExist": "StacksFrontier.DoesNotExist",
            "public import StacksCore.AlsoMissing": "StacksCore.AlsoMissing",
            # The formerly root-level `Ideal.lean` (4926d5931), moved into
            # the StacksCore tier by the out-of-tier orphan guard in
            # test_root_module_coverage: its re-export line must scan as
            # an own-module import.
            "public import StacksCore.Ideal": "StacksCore.Ideal",
            # The formerly root-level `AlgebraicGeometry.lean` (781ee8dbe,
            # FOAM-AX2611-17210), moved into the StacksCore tier by the
            # out-of-tier orphan guard in test_root_module_coverage (the
            # same invisibility class as `Ideal.lean`): its re-export line
            # must scan as an own-module import.
            "public import StacksCore.AlgebraicGeometry": (
                "StacksCore.AlgebraicGeometry"
            ),
        }
        for line, expected in samples.items():
            match = OWN_IMPORT_LINE.search("\n" + line + "\n")
            self.assertIsNotNone(match, f"scan pattern missed import line: {line}")
            self.assertEqual(match.group(1), expected, line)

    def test_multiline_own_imports_are_scanned(self):
        """The wrapped form -- module name on the line after `import`,
        used by 1,822 `public import` / `import all` / `import` lines in
        tracked files at the current pin (every one an own
        `StacksFrontier.…` module; the formatter wraps long names) --
        must be extracted by the scan's line pattern. The pre-fix
        pattern required the module name on the same line as `import`,
        so a dangling wrapped name passed this suite green and failed
        only in a full build."""
        samples = {
            "public import\n  StacksFrontier.DoesNotExist": "StacksFrontier.DoesNotExist",
            "public import\n  StacksFrontier.Algebra.Category.ModuleCat."
            "Sheaf.DifferentialGradedChaoticRestrictionQuasiCoherent": (
                "StacksFrontier.Algebra.Category.ModuleCat."
                "Sheaf.DifferentialGradedChaoticRestrictionQuasiCoherent"
            ),
            "import all\n  StacksCore.AlsoMissing": "StacksCore.AlsoMissing",
            "public import all\n  StacksFrontier.AlsoMissing": (
                "StacksFrontier.AlsoMissing"
            ),
            "import\n  StacksFrontier.AlsoMissing": "StacksFrontier.AlsoMissing",
            "public meta import\n  StacksFrontier.AlsoMissing": (
                "StacksFrontier.AlsoMissing"
            ),
            "public import\n  Mathlib.AlgebraicGeometry.Noetherian": None,
        }
        for snippet, expected in samples.items():
            matches = [
                match.group(1)
                for match in OWN_IMPORT_LINE.finditer("\n" + snippet + "\n")
            ]
            if expected is None:
                self.assertNotIn(
                    "Mathlib.AlgebraicGeometry.Noetherian", matches, snippet
                )
                continue
            self.assertIn(
                expected, matches, f"scan pattern missed wrapped import: {snippet!r}"
            )


if __name__ == "__main__":
    unittest.main()
