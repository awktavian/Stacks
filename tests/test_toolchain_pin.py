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
checkout is present. The manifest's own rev table (`PINNED_MANIFEST_REVS`,
9 packages) is pinned literally and checked always, so an inherited-rev
drift or a new/dropped manifest package fails offline even with no
checkout -- the checkout legs then only crosscheck that this table still
agrees with Mathlib's own manifest.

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

The same holds for the bare `Stacks` root module: the scan's
alternation named only `StacksCore`/`StacksFrontier`, so
`import Stacks` / `import Stacks.DoesNotExist` were invisible to it
(a dangling bare-`Stacks` name passed green and failed only in a
full build). `test_bare_stacks_own_imports_are_scanned` pins the
bare root in the plain, `all`, `public`/`private`/`meta` and
wrapped forms, that tier names still capture in full, and that a
longer external name sharing the prefix is not captured as own.

Why this exists, part 3 (build-configuration pins): the legs above pin
manifest *revs* literally, but the rest of the build configuration could
still drift while every always-run leg passed green. The toolchain
string itself was never pinned absolutely -- `test_cli_input_rev_matches_toolchain`
only checks the manifest `Cli` inputRev against whatever `lean-toolchain`
says, so a coordinated toolchain bump (say, back to `v4.35.0-rc4`, with
the `Cli` inputRev reverted to match) passed every always-run leg; the
only leg naming the toolchain absolutely was the Mathlib-checkout
crosscheck, which skips without `.lake/packages/mathlib`. Likewise the
manifest legs pinned each package's rev but not its `url`/`scope`/
`inputRev`, so repointing a package at a fork (same rev, different
upstream) or moving its requested branch passed green. And nothing at
all read `lakefile.toml` beyond the Mathlib rev regex: dropping
`StacksFrontier` from `defaultTargets`, retargeting a `[[lean_lib]]`
root (or deleting a tier library), flipping `autoImplicit` to true, or
adding a second direct `[[require]]` made whole tiers invisible to the
default build while the root-coverage suite -- which hardcodes the
root *filenames* rather than the lakefile that builds them -- passed
green. `test_toolchain_is_pinned_literally`,
`test_manifest_package_identity_is_pinned_literally` and
`test_lakefile_structure_is_pinned_literally` pin those three legs
literally, always-run, so an intentional bump or lakefile refactor
updates the pinned tables in the same commit; the friction is the pin.
Each leg was demonstrated red on mutated copies in /tmp (toolchain
reverted to rc4 with `Cli` inputRev reverted to match; mathlib `url`
repointed at a fork; `StacksFrontier` dropped from `defaultTargets`
and `autoImplicit` flipped to true) where the pre-existing legs all
passed, and green on the real tree.
"""

import json
import re
import subprocess
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

MATHLIB_REV_IN_LAKEFILE = re.compile(
    r'name\s*=\s*"mathlib".*?rev\s*=\s*"([0-9a-f]{40})"', re.DOTALL
)
# The full `lake-manifest.json` rev table at the current pin, pinned
# literally so the check runs with no Mathlib checkout present (the
# checkout crosslegs below skip without `.lake/packages/mathlib`, and a
# manifest-only rev bump -- say, `batteries` alone -- passed every
# always-run leg here and surfaced only at fetch/build time). An
# intentional dependency bump updates this table in the same commit as
# the manifest; that friction is the pin.
PINNED_MANIFEST_REVS = {
    "Cli": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
    "LeanSearchClient": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
    "Qq": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
    "aesop": "4a174c490d8707121c4a9290800489f105d85e07",
    "batteries": "66e469188fe07963e5cf666c7d4433f45b8131c5",
    "importGraph": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
    "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    "plausible": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
    "proofwidgets": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
}
# The toolchain, pinned absolutely (not just relative to the manifest
# `Cli` inputRev): a coordinated bump of `lean-toolchain` and that
# inputRev passed every always-run leg before this. An intentional
# toolchain bump updates this line in the same commit.
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
# The manifest's top-level fields at the current pin.
PINNED_MANIFEST_TOP_LEVEL = {
    "version": "1.2.0",
    "packagesDir": ".lake/packages",
    "name": "Stacks",
    "lakeDir": ".lake",
    "fixedToolchain": False,
}
# Each manifest package's identity beyond its rev (see
# `PINNED_MANIFEST_REVS`): upstream `url`, `scope`, requested branch
# (`inputRev`), package `type`, and which lakefile the package ships.
# A fork repoint (`url`) at the same rev, or a branch move
# (`inputRev`), passed every rev leg before this. Pinned literally;
# an intentional dependency bump updates this table in the same
# commit as the manifest.
PINNED_MANIFEST_IDENTITY = {
    "Cli": {
        "url": "https://github.com/leanprover/lean4-cli",
        "scope": "leanprover",
        "type": "git",
        "inputRev": "v4.35.0",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "LeanSearchClient": {
        "url": "https://github.com/leanprover-community/LeanSearchClient",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "main",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "Qq": {
        "url": "https://github.com/leanprover-community/quote4",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "master",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "aesop": {
        "url": "https://github.com/leanprover-community/aesop",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "master",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "batteries": {
        "url": "https://github.com/leanprover-community/batteries",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "main",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "importGraph": {
        "url": "https://github.com/leanprover-community/import-graph",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "main",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "mathlib": {
        "url": "https://github.com/leanprover-community/mathlib4",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.lean",
        "subDir": None,
    },
    "plausible": {
        "url": "https://github.com/leanprover-community/plausible",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "main",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.toml",
        "subDir": None,
    },
    "proofwidgets": {
        "url": "https://github.com/leanprover-community/ProofWidgets4",
        "scope": "leanprover-community",
        "type": "git",
        "inputRev": "main",
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.lean",
        "subDir": None,
    },
}
# The full parsed `lakefile.toml` at the current pin. Nothing read this
# file beyond the Mathlib rev regex before this, so dropping a tier
# from `defaultTargets`, retargeting or deleting a `[[lean_lib]]`
# root, flipping a `leanOptions` gate (e.g. `autoImplicit`), or adding
# a second direct `[[require]]` passed every leg while making modules
# invisible to the default build. Compared as a parsed structure, so
# comments and formatting changes do not fail it; semantic changes do.
PINNED_LAKEFILE = {
    "name": "Stacks",
    "version": "0.1.0",
    "defaultTargets": ["StacksCore", "StacksFrontier", "Stacks"],
    "lintDriver": "batteries/runLinter",
    "leanOptions": {
        "pp": {"unicode": {"fun": True}},
        "autoImplicit": False,
        "relaxedAutoImplicit": False,
        "maxSynthPendingDepth": 3,
        "weak": {
            "linter": {
                "flexible": True,
                "mathlibStandardSet": True,
                "style": {"header": False},
                "overlappingInstances": False,
            }
        },
    },
    "require": [
        {
            "name": "mathlib",
            "scope": "leanprover-community",
            "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
        }
    ],
    "lean_lib": [
        {"name": "StacksCore", "roots": ["StacksCore"]},
        {"name": "StacksFrontier", "roots": ["StacksFrontier"]},
        {"name": "Stacks", "roots": ["Stacks"]},
    ],
}
# Whitespace between tokens is `\s+`, not `[ \t]+`: the formatter wraps
# long module names onto the next line (`public import\n  StacksFrontier.…`;
# 1,822 such lines at the current pin, every one an own-module import).
# A same-line-only pattern silently skipped every one of them. The
# `git grep` leg below must therefore also emit bare `…import (all)?`
# lines, with `-A1` supplying the wrapped name line (grep prints the
# match and its context contiguously, separated from other matches only
# by `--` lines that this anchored pattern never starts a match on).
# The alternation also names the bare `Stacks` root module (and any
# future `Stacks.*` module) as an own module, after the two tier
# roots: `import Stacks` / `import Stacks.DoesNotExist` were
# invisible to this scan before, so a dangling bare-`Stacks` name
# passed green. The trailing `(?!\w)` is a name boundary: without
# it, `import StacksCoreFoo` (an external name sharing the prefix)
# was captured truncated as the own module `StacksCore`.
OWN_IMPORT_LINE = re.compile(
    r"^[ \t]*(?:(?:public|private)\s+)?(?:meta\s+)?"
    r"import\s+(?:all\s+)?"
    r"(StacksCore(?:\.\S+)?|StacksFrontier(?:\.\S+)?|Stacks(?:\.\S+)?)"
    r"(?!\w)",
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

    def test_manifest_revs_match_pinned_table(self):
        """Every `lake-manifest.json` package rev matches the literal
        pinned table, the package set is exactly the pinned set, and
        `mathlib` is the only direct (non-inherited) package -- the one
        `lakefile.toml` requires. A manifest-only rev bump, a new or
        dropped package, or a new direct requirement passes the
        checkout legs' skip and fails here, offline, before any fetch
        or build."""
        packages = _manifest_packages()
        self.assertEqual(
            set(packages), set(PINNED_MANIFEST_REVS),
            "lake-manifest.json package set != pinned set "
            f"(extra: {sorted(set(packages) - set(PINNED_MANIFEST_REVS))}, "
            f"missing: {sorted(set(PINNED_MANIFEST_REVS) - set(packages))})",
        )
        for name, rev in sorted(PINNED_MANIFEST_REVS.items()):
            self.assertEqual(
                packages[name]["rev"], rev,
                f"lake-manifest.json {name} rev != pinned rev",
            )
            self.assertEqual(
                bool(packages[name].get("inherited")), name != "mathlib",
                f"lake-manifest.json {name} inherited flag != pinned flag "
                "(only mathlib is a direct lakefile requirement)",
            )

    def test_toolchain_is_pinned_literally(self):
        """`lean-toolchain` names the pinned toolchain absolutely, not
        just relative to the manifest `Cli` inputRev (which
        `test_cli_input_rev_matches_toolchain` crosschecks). Without
        this leg, a coordinated bump of both files -- e.g. a revert to
        `v4.35.0-rc4` with the `Cli` inputRev reverted to match --
        passed every always-run leg offline; only the Mathlib-checkout
        crosscheck below named the toolchain absolutely, and it skips
        without `.lake/packages/mathlib`."""
        self.assertEqual(
            (ROOT / "lean-toolchain").read_text().strip(),
            PINNED_TOOLCHAIN,
            "lean-toolchain != pinned toolchain (an intentional toolchain "
            "bump updates PINNED_TOOLCHAIN in the same commit)",
        )

    def test_manifest_package_identity_is_pinned_literally(self):
        """Every `lake-manifest.json` package's identity -- `url`,
        `scope`, `inputRev`, `type`, `manifestFile`, `configFile`,
        `subDir` -- matches the literal pinned table, and the
        manifest's top-level fields match. The rev table
        (`test_manifest_revs_match_pinned_table`) pins *which commit*
        but not *which upstream*: repointing `mathlib` (or any
        inherited package) at a fork at the same rev, or moving a
        package's requested branch, passed every rev leg and surfaced
        only at fetch/build time."""
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        for key, expected in sorted(PINNED_MANIFEST_TOP_LEVEL.items()):
            self.assertEqual(
                manifest.get(key), expected,
                f"lake-manifest.json top-level {key} != pinned value",
            )
        packages = _manifest_packages()
        self.assertEqual(
            set(packages), set(PINNED_MANIFEST_IDENTITY),
            "lake-manifest.json package set != pinned set",
        )
        for name, identity in sorted(PINNED_MANIFEST_IDENTITY.items()):
            package = packages[name]
            for field, expected in sorted(identity.items()):
                self.assertEqual(
                    package.get(field), expected,
                    f"lake-manifest.json {name} {field} != pinned value",
                )

    def test_lakefile_structure_is_pinned_literally(self):
        """The parsed `lakefile.toml` equals the pinned structure:
        `name`, `version`, `defaultTargets`, `lintDriver`,
        `leanOptions`, the direct `require` list, and every
        `[[lean_lib]]` name/roots. Before this leg, only the Mathlib
        rev was read from this file, so dropping `StacksFrontier`
        from `defaultTargets`, retargeting or deleting a tier
        `[[lean_lib]]` (making its modules invisible to the default
        build), flipping `autoImplicit` on, or adding a second direct
        requirement passed every always-run leg -- the root-coverage
        suite hardcodes the root filenames, not the lakefile that
        builds them."""
        parsed = tomllib.loads((ROOT / "lakefile.toml").read_text())
        self.assertEqual(
            parsed, PINNED_LAKEFILE,
            "lakefile.toml != pinned structure (an intentional lakefile "
            "change updates PINNED_LAKEFILE in the same commit)",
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
        modules.update(("Stacks", "StacksCore", "StacksFrontier"))
        grep = subprocess.run(
            [
                "git", "-C", str(ROOT), "grep", "-h", "-E", "-A1",
                r"^[[:space:]]*(public |private )?(meta )?import (all )?"
                r"(StacksCore|StacksFrontier|Stacks)([.]|$)"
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

    def test_bare_stacks_own_imports_are_scanned(self):
        """The bare `Stacks` root module (and any future `Stacks.*`
        module) is an own module: `import Stacks` and
        `import Stacks.DoesNotExist` must be extracted by the scan's
        line pattern, in the plain, `all`, `public`/`private`/`meta`
        and wrapped forms. The pre-fix pattern named only
        `StacksCore`/`StacksFrontier`, so a dangling
        `import Stacks.DoesNotExist` passed this suite green and
        failed only in a full build -- the same invisibility class
        as the `import all` and wrapped forms above. Full tier names
        must still capture in full (never truncated to `Stacks`),
        and a longer external name sharing the prefix
        (`StacksCoreFoo`) must not be captured as an own module at
        all: the pattern requires a name boundary after the root."""
        samples = {
            "import Stacks": "Stacks",
            "public import Stacks": "Stacks",
            "private import Stacks": "Stacks",
            "import all Stacks": "Stacks",
            "public import all Stacks": "Stacks",
            "public meta import Stacks": "Stacks",
            "import Stacks.DoesNotExist": "Stacks.DoesNotExist",
            "public import Stacks.DoesNotExist": "Stacks.DoesNotExist",
            "import all Stacks.DoesNotExist": "Stacks.DoesNotExist",
            "public import\n  Stacks": "Stacks",
            "import all\n  Stacks.Wrapped": "Stacks.Wrapped",
            "public import all\n  Stacks.DoesNotExist": (
                "Stacks.DoesNotExist"
            ),
            # Tier names capture in full, never truncated to `Stacks`.
            "import StacksCore.Foo": "StacksCore.Foo",
            "import StacksFrontier.Bar": "StacksFrontier.Bar",
            "public import StacksCore": "StacksCore",
        }
        for snippet, expected in samples.items():
            matches = [
                match.group(1)
                for match in OWN_IMPORT_LINE.finditer("\n" + snippet + "\n")
            ]
            self.assertIn(
                expected, matches,
                f"scan pattern missed bare Stacks import: {snippet!r}",
            )
            self.assertNotIn(
                "Stacks", matches if expected != "Stacks" else [],
                f"scan pattern truncated a tier name to `Stacks`: {snippet!r}",
            )
        for snippet in (
            "import StacksCoreFoo",
            "import StacksFrontierFoo.Bar",
            "import StacksFoo.Bar",
            "import Mathlib.AlgebraicGeometry.Noetherian",
        ):
            matches = [
                match.group(1)
                for match in OWN_IMPORT_LINE.finditer("\n" + snippet + "\n")
            ]
            self.assertEqual(
                matches, [],
                f"scan pattern captured a non-own import as own: {snippet!r}",
            )


if __name__ == "__main__":
    unittest.main()
