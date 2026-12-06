"""Pure-Python regression for root-list coverage of the library's own modules.

Run: python3 -m unittest discover -s tests -p "test_root_module_coverage.py" -v
No Lake build, no compiler, no dependency download: one `git ls-files`
listing and three root files.

Why this exists: `lake build` and the estate proof-report producer see a
module only if the import closure from the root files reaches it. The two
tier roots `StacksCore.lean` and `StacksFrontier.lean` re-export every
tracked module of their tier directly, and `Stacks.lean` imports both roots;
that flat coverage is the contract this test pins. A module that is tracked
but not re-exported by its tier root is invisible to every downstream
compiler adjudication -- it is never built, never axiom-checked, and its
proof status reads UNKNOWN forever. A root import that names no tracked file
breaks `lake build` outright. Both cases were unguarded before this test.

The same invisibility applies to a tracked `.lean` file that lives outside
both tiers and the three roots: `test_every_tracked_tier_module_is_reexported`
only loops the tier directories, so a root-level `Ideal.lean` (landed by
4926d5931, FOAM-AX2612-04152) sat in the tree with no importer and no
`lean_lib` root -- never built, never checked -- while this suite passed
green. `test_no_tracked_module_outside_tiers_and_roots` closes that hole:
every tracked `.lean` is one of the three roots or under a tier directory.

The import pattern must also follow the wrapped form -- module name on
the line after `import` (1,822 `public import` / `import all` / `import`
lines in tracked non-root files at the current pin, every one an own
`StacksFrontier.…` module) -- so a wrapped re-export or dangling wrapped
name in a root file is seen by this suite rather than only by a build.
`test_import_pattern_covers_wrapped_and_all_forms` pins that form.
"""

import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Optional `all` after `import`: Lean's module-system `import all <Module>`
# form (1,657 own-module lines at the current pin, none yet in the roots).
# Without it, a module re-exported by a root via `import all` would be
# reported as not re-exported.
# Whitespace between tokens is `\s+`, not `[ \t]+`: the formatter wraps
# long module names onto the next line (`public import\n  StacksFrontier.…`,
# 1,822 such lines in tracked non-root files at the current pin, every one
# an own module), so the module name need not sit on the `import` line.
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)",
    re.MULTILINE,
)

TIER_ROOTS = ("StacksCore.lean", "StacksFrontier.lean")
MAIN_ROOT = "Stacks.lean"


def tracked_lean_files():
    listing = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "--", "*.lean"],
        capture_output=True, text=True, check=True,
    ).stdout.splitlines()
    return [f for f in listing if f]


def root_import_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return IMPORT.findall(text)


class RootCoverageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = tracked_lean_files()
        cls.modules = {f[:-5].replace("/", "."): f for f in cls.files}

    def test_import_pattern_covers_wrapped_and_all_forms(self):
        """The root scan must extract the wrapped form -- module name on
        the line after `import` (`public import\\n  StacksFrontier.…`,
        the formatter's wrapping for long names, 1,822 lines in tracked
        non-root files at the current pin) -- as well as `import all`,
        `public meta import` and the plain single-line form. A wrapped
        re-export line in a root file that this pattern missed would
        report its module as not re-exported (false red) or, for a
        dangling wrapped name, pass green and fail only in a build."""
        samples = {
            "public import StacksCore.Foo": "StacksCore.Foo",
            "import StacksFrontier.Bar": "StacksFrontier.Bar",
            "import all StacksFrontier.Bar": "StacksFrontier.Bar",
            "public import all StacksFrontier.Bar": "StacksFrontier.Bar",
            "public meta import StacksFrontier.Bar": "StacksFrontier.Bar",
            "public import\n  StacksFrontier.Wrapped": "StacksFrontier.Wrapped",
            "import all\n  StacksCore.Wrapped": "StacksCore.Wrapped",
            "public import all\n  StacksFrontier.Wrapped": "StacksFrontier.Wrapped",
            "import\n  StacksFrontier.Wrapped": "StacksFrontier.Wrapped",
        }
        for snippet, expected in samples.items():
            names = IMPORT.findall("\n" + snippet + "\n")
            self.assertIn(
                expected, names, f"root scan pattern missed import: {snippet!r}"
            )

    def test_main_root_reexports_both_tiers(self):
        """`import Stacks` must pull in both tier roots; otherwise the
        consumer-facing entry module hides a whole tier."""
        names = set(root_import_names(MAIN_ROOT))
        for tier in ("StacksCore", "StacksFrontier"):
            self.assertIn(tier, names, f"{MAIN_ROOT} does not import the {tier} root")

    def test_own_module_root_imports_resolve(self):
        """Every own-module import in a tier root names a tracked file;
        a dangling name fails `lake build` of that root."""
        for root_file in (MAIN_ROOT,) + TIER_ROOTS:
            for name in root_import_names(root_file):
                if not (name == "StacksCore" or name == "StacksFrontier"
                        or name.startswith("StacksCore.")
                        or name.startswith("StacksFrontier.")):
                    continue  # external package (Mathlib, batteries, ...)
                self.assertIn(
                    name, self.modules,
                    f"{root_file} imports {name}, which has no tracked .lean file",
                )

    def test_no_duplicate_reexports(self):
        """Each tier root lists each of its modules exactly once."""
        for root_file in TIER_ROOTS:
            names = root_import_names(root_file)
            seen = set()
            for name in names:
                self.assertNotIn(name, seen, f"{root_file} re-exports {name} twice")
                seen.add(name)

    def test_no_tracked_module_outside_tiers_and_roots(self):
        """Every tracked `.lean` file is a root file or lives under a tier
        directory; a stray out-of-tier file (e.g. the root-level
        `Ideal.lean` landed by 4926d5931) belongs to no `lean_lib` root,
        so `lake build` never compiles it and no other leg here sees it."""
        roots = {MAIN_ROOT, *TIER_ROOTS}
        stray = [
            path for path in sorted(self.modules.values())
            if path not in roots
            and not path.startswith("StacksCore/")
            and not path.startswith("StacksFrontier/")
        ]
        self.assertEqual(
            stray, [],
            "tracked .lean files outside the tier directories and the three "
            f"root files (invisible to lake build): {stray}",
        )

    def test_every_tracked_tier_module_is_reexported(self):
        """Every tracked module under a tier directory is re-exported by
        that tier's root; an unlisted module is never compiled."""
        listed = {root_file: set(root_import_names(root_file)) for root_file in TIER_ROOTS}
        for module, path in sorted(self.modules.items()):
            for tier in ("StacksCore", "StacksFrontier"):
                if not path.startswith(tier + "/"):
                    continue
                self.assertIn(
                    module, listed[tier + ".lean"],
                    f"{path} is tracked but not re-exported by {tier}.lean "
                    f"-- invisible to lake build and every proof-report producer",
                )


if __name__ == "__main__":
    unittest.main()
