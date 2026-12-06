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

The scan must also strip Lean comments before extracting imports:
`--` line comments and nested `/- -/` block comments are blanked
(preserving line structure), because the raw-line pattern counted a
re-export line inside a block comment as coverage. Commenting a
re-export out -- the natural way to temporarily disable a broken
module -- therefore passed this suite green while `lake build` never
compiled the module, the same invisibility class as the out-of-tier
orphans above. `test_commented_out_reexports_are_not_coverage` pins
that a block-commented (including nested) or line-commented re-export
is not coverage, while a real import carrying a trailing comment, or
with a comment between its tokens, still is.

The own-module filter must also name the bare `Stacks` root module
(and any future `Stacks.*` module), not only the two tiers: a root
importing `Stacks` / a dangling `Stacks.DoesNotExist` was skipped
as if external and passed green. `is_own_module` owns that
definition and `test_bare_stacks_root_imports_are_own_and_resolve`
pins it, including that an external name sharing the prefix
letters (`StacksCoreFoo`) stays out of the own set.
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


def _strip_lean_comments(text):
    """Blank out Lean comments (preserving newlines and offsets).

    Handles `--` line comments and nested `/- -/` block comments
    (including `/--` doc comments, which start with `/-`), and keeps
    double-quoted string contents intact so a comment opener inside a
    string is not mistaken for a comment. Comment characters are
    replaced with spaces so the line-anchored import pattern sees the
    same line structure. Root files are pure import lists today; this
    exists so that commenting a re-export out can never again read as
    coverage to the scan.
    """
    out = []
    i, n = 0, len(text)
    NORMAL, LINE, BLOCK, STRING = range(4)
    state = NORMAL
    depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if state == NORMAL:
            if ch == '"' :
                state = STRING
                out.append(ch)
                i += 1
            elif ch == "-" and nxt == "-":
                state = LINE
                out.append("  ")
                i += 2
            elif ch == "/" and nxt == "-":
                state = BLOCK
                depth = 1
                out.append("  ")
                i += 2
            else:
                out.append(ch)
                i += 1
        elif state == LINE:
            if ch == "\n":
                state = NORMAL
                out.append(ch)
            else:
                out.append(" ")
            i += 1
        elif state == BLOCK:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
                if depth == 0:
                    state = NORMAL
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:  # STRING
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            else:
                if ch == '"':
                    state = NORMAL
                i += 1
    return "".join(out)


def root_import_names_from_text(text):
    return IMPORT.findall(_strip_lean_comments(text))


def root_import_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return root_import_names_from_text(text)


def is_own_module(name):
    """Whether an imported module name belongs to this repo.

    The three own roots are `Stacks` (the main root,
    `Stacks.lean`), `StacksCore` and `StacksFrontier`, plus any
    module under them (`Stacks.*`, `StacksCore.*`,
    `StacksFrontier.*`). The bare `Stacks` root was missing from
    this test's own-module filter before, so a root file importing
    `Stacks` (or a dangling `Stacks.DoesNotExist`) was skipped as
    if it were an external package (Mathlib, batteries, ...) and
    passed green. The dotted-prefix form (not a bare string
    prefix) keeps an external name sharing the letters
    (`StacksCoreFoo`) out of the own set."""
    return (
        name in ("Stacks", "StacksCore", "StacksFrontier")
        or name.startswith(("Stacks.", "StacksCore.", "StacksFrontier."))
    )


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

    def test_commented_out_reexports_are_not_coverage(self):
        """A re-export line inside a Lean comment must not count as
        coverage: `root_import_names` strips `--` line comments and
        (nested) `/- -/` block comments before extracting imports, so
        commenting a re-export out -- the natural way to temporarily
        disable a broken module -- drops it from the covered set and
        fails `test_every_tracked_tier_module_is_reexported` instead
        of passing green while `lake build` never compiles it. Before
        this, the raw-line pattern counted a block-commented
        `public import StacksCore.B` as a re-export (false pass)."""
        samples = {
            # Block-commented re-export: must NOT be extracted.
            "public import StacksCore.A\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.C": (
                ["StacksCore.A", "StacksCore.C"]
            ),
            # Nested block comment (Lean block comments nest).
            "/- outer /- inner -/ public import StacksCore.B -/\n"
            "public import StacksCore.C": ["StacksCore.C"],
            # Line-commented re-export: must NOT be extracted.
            "-- public import StacksCore.B\npublic import StacksCore.C": (
                ["StacksCore.C"]
            ),
            # A real import carrying a trailing comment still counts.
            "public import StacksCore.A -- see note\n"
            "public import StacksCore.C /- note -/": (
                ["StacksCore.A", "StacksCore.C"]
            ),
            # A comment between tokens does not hide a real import.
            "public /- note -/ import StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"root scan miscounted commented import: {snippet!r}",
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
                if not is_own_module(name):
                    continue  # external package (Mathlib, batteries, ...)
                self.assertIn(
                    name, self.modules,
                    f"{root_file} imports {name}, which has no tracked .lean file",
                )

    def test_bare_stacks_root_imports_are_own_and_resolve(self):
        """The bare `Stacks` root module counts as own, so a root
        importing it (or a dangling `Stacks.DoesNotExist`) is
        resolved against the tracked module set instead of being
        skipped as external. The pre-fix filter named only
        `StacksCore`/`StacksFrontier`, so such an import in
        `Stacks.lean` or a tier root passed this suite green and
        failed only in a full build -- the same invisibility class
        as the commented-out re-exports above. External names
        sharing the prefix letters (`StacksCoreFoo`) and other
        packages (`Mathlib.…`) stay out of the own set."""
        for name in ("Stacks", "Stacks.DoesNotExist", "StacksCore",
                     "StacksCore.Foo", "StacksFrontier",
                     "StacksFrontier.Bar"):
            self.assertTrue(is_own_module(name), name)
        for name in ("Mathlib.AlgebraicGeometry.Noetherian",
                     "Batteries.Data.List", "StacksCoreFoo",
                     "StacksFrontierFoo.Bar", "StacksFoo.Bar"):
            self.assertFalse(is_own_module(name), name)
        # The root scan must also extract the bare-`Stacks` lines
        # (plain, `all`, and wrapped) so the resolve leg above ever
        # sees them.
        snippets = {
            "public import Stacks": ["Stacks"],
            "import all Stacks": ["Stacks"],
            "public import\n  Stacks.DoesNotExist": ["Stacks.DoesNotExist"],
        }
        for snippet, expected in snippets.items():
            self.assertEqual(
                root_import_names_from_text(snippet), expected, snippet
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
