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
re-export line inside a block comment as coverage. String and char
contents are blanked for the same reason (mirroring the whole-tree
scan in `test_toolchain_pin`): the earlier stripper kept string
contents, so a re-export line inside a multiline string counted as
coverage, and it had no char-literal state, so a `'"'` char literal
flipped it into a string state that counted a block-commented
re-export after it as coverage. `test_string_and_char_literal_
imports_are_not_coverage` pins both. Commenting a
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

The stripper must also lex a quoted identifier `«...»` as one
identifier token running to the first `»` (guillemets do not nest;
verified against the pinned lean binary), not as comment/string
content: pre-fix, a `"` inside `«a"b»` paired with the next real
string opener (counting a string-contained re-export as coverage)
and a `/-` inside `«a/-b»` opened a phantom block comment (hiding
a real re-export), mirroring the whole-tree scan in
`test_toolchain_pin`. `test_guillemet_quoted_identifiers_are_not_
coverage` pins the identifier as one verbatim token here too. A
module name may itself be spelled with guillemets
(`«StacksCore.Foo»`, `«StacksCore».Foo`, `StacksCore.«Foo»`, all
valid Lean); the pre-fix scan captured the raw quoted token, which
`is_own_module` skipped as external, so a dangling quoted name
passed green -- `test_guillemet_quoted_module_names_are_own_and_
resolve` pins the de-quoted extraction here too. A multiline
`«...»` identifier is still one token: verbatim passthrough let an
import-shaped continuation line inside one count as coverage (a
false pass -- the worst direction for this suite), so a multiline
identifier is emitted with newlines replaced by NUL, gluing its
content onto one logical line while leaving a valid multiline
quoted module name captured (its NUL name resolves to no tracked
module). `test_multiline_guillemet_identifiers_are_not_coverage`
pins that.

Re-export coverage must also require the `public` visibility:
in Lean's module system a plain `import X` (and `meta import X`)
makes `X` available only to the importing file (or only in meta
context), not to downstream importers of the root. A tier root that
plain-imports a tracked module therefore builds that module as a
transitive dependency of the root, but does not re-export it -- a
downstream importer of the root never sees it. `root_reexport_names`
owns that definition (`public import` only, including the
`public import all` form); `root_import_names` still extracts every
import form so the resolve leg below fails a dangling name of any
visibility. `test_nonpublic_root_imports_are_not_reexport_coverage`
pins it, including that a wrapped public re-export (module name on
the next line) and a comment between `public` and `import` still
count, while `public meta import` (meta-only) does not.

STACKS-H17 (this lane): the bare `(\\S+)` name captures above cannot
express the quoted-root boundary -- `(\\S+)` swallows a trailing `»`
plus anything glued after it, and `_dequote_module_name` then masks
the difference, so this scan and the whole-tree scan in
`test_toolchain_pin` extracted different names for the same real
spelling (measured on the pinned v4.35.0 binary, whose header import
parser is `Lean/Elab/ParseImportsFast.lean` `moduleIdent`: a quoted
component `«...»` runs to the first `»`, a plain component stops at
a dot, whitespace or a guillemet, and only a `.` continues the name
after a `»` -- so `«StacksCore.Foo»X` names `StacksCore.Foo`, not
`StacksCore.FooX`, and `StacksCore.«Foo»Bar` names
`StacksCore.Foo`). The name grammar now lives in ONE shared helper,
`lean_module_names.py` in this directory, which both suites import;
the keyword boundary also admits the no-space spellings the old
`import\\s+` / `all\\s+` patterns made invisible to both scans
(`import«X»`, `import all«X»`, `public import«X»` -- verified CLEAN
against the pinned binary).
`test_quoted_module_name_boundary_extracts_lean_names` pins the
unified extraction here.

The resolve surface is component-structural, in the shared helper (the
H15 string-model residue): STACKS-H18 flags a name whose source quoted
a component containing dots -- `«StacksCore.Foo»` is ONE literal path
element and the pinned binary always fails it, so it is reported and
flagged rather than read as a resolving root import. STACKS-H19 closes
the direct sibling: a name holding whitespace (`import «Stacks
Core».Foo`, `import «StacksCore Foo».Bar`) is folded into the literal
element `Stacks Core` / `StacksCore Foo` the same way and exists in no
package's module tree, yet pre-H19 the dotted-prefix own match failed
on the space, so the resolve leg SKIPPED these as external imports --
visible nowhere and red in every build. Both classes are pinned in
`test_quoted_component_dots_never_resolve` and
`test_space_glued_own_root_names_never_resolve`, and the whole-tree
scan in `test_toolchain_pin` agrees by construction (shared helper,
pinned by `test_quoted_name_extraction_agrees_between_scans`).
STACKS-H20 closes the third sibling, the command-shape residue: the
plain run of the name grammar overcaptures non-identifier junk
(`import StacksCore,Foo` names the whole token `StacksCore,Foo`, which
matches no own root so the own filter skipped it, while the pinned
binary rejects the line: `import Init,Data` rc=1 "unexpected token
','; expected command"), and the mirror spelling hides the junk from
the extraction entirely (`import StacksCore"x"` blanks the string,
names the clean own root `StacksCore`, and passed as a resolving root
import although the same line is rc=1). The shared helper's
`name_contains_junk` and `command_shape_holds_junk` move the resolve
verdict for both classes -- reporting (the extracted names, and the
coverage set built from them) stays H15's -- and
`test_command_shape_junk_never_resolves` pins it here and in
`test_toolchain_pin`.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_module_names as _lmn

# Optional `all` after `import`: Lean's module-system `import all <Module>`
# form (1,657 own-module lines at the current pin, none yet in the roots).
# Without it, a module re-exported by a root via `import all` would be
# reported as not re-exported.
# Whitespace between tokens is `\s+`, not `[ \t]+`: the formatter wraps
# long module names onto the next line (`public import\n  StacksFrontier.…`,
# 1,822 such lines in tracked non-root files at the current pin, every one
# an own module), so the module name need not sit on the `import` line.
# STACKS-H17: both patterns below come from the shared `lean_module_names`
# grammar -- a quoted component's `»` closes the module name unless a `.`
# continues it, and the keyword boundary admits the no-space forms
# `import«X»` / `import all«X»` (real imports in the pinned v4.35.0 binary,
# `Lean/Elab/ParseImportsFast.lean` `moduleIdent`/`keywordCore`) that the
# pre-fix `import\s+` made invisible here and to the whole-tree scan in
# `test_toolchain_pin`.
IMPORT = _lmn.IMPORT_RE

# Re-export coverage is the subset of imports with `public` visibility:
# the module-system rule is that only `public import` (including
# `public import all`) propagates to downstream importers of the file.
# A plain `import`, a `meta import` (meta-context only), and
# `public meta import` (public but meta-only, so not a normal
# re-export) do not re-export. Whitespace between tokens is `\s+`
# (including newlines), mirroring `IMPORT`, so the wrapped form
# (`public import` then the module name on the next line) and a
# comment between `public` and `import` (blanked to spaces) still
# match. The pattern deliberately has no `meta` alternative:
# `public meta import` must not match as public coverage.
PUBLIC_IMPORT = _lmn.PUBLIC_IMPORT_RE


TIER_ROOTS = ("StacksCore.lean", "StacksFrontier.lean")
MAIN_ROOT = "Stacks.lean"


def tracked_lean_files():
    listing = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "--", "*.lean"],
        capture_output=True, text=True, check=True,
    ).stdout.splitlines()
    return [f for f in listing if f]


# STACKS-H17: the comment/string/char blanker, `_dequote_module_name`,
# the import patterns above, and `is_own_module` moved to
# `lean_module_names.py` -- the ONE shared grammar both suites import
# (the blanker and the de-quoter had been byte-identical copies here
# and in `test_toolchain_pin` since H15, and the name patterns had
# drifted into two different quoted-root boundaries; see the helper
# module docstring for the pinned-parser model and every lexer-state
# decision). Aliased so the legs below keep exercising the exact
# surface they always did.
_blackout = _lmn._blackout
_strip_lean_comments = _lmn.blank_lean_comments_and_strings
_dequote_module_name = _lmn.dequote_module_name


def root_import_names_from_text(text):
    return _lmn.import_names_from_blanked(_strip_lean_comments(text))


def root_import_entries_from_text(text):
    """Import names in `text` as `(name, resolvable)` pairs.

    STACKS-H18 component-structural resolve leg: the name is exactly
    what `root_import_names_from_text` reports (H15's de-quote
    decision kept for reporting), but a name whose SOURCE spelled a
    component as `«...»` containing dots is flagged not resolvable --
    the pinned v4.35.0 binary folds such a component into ONE literal
    path element and always fails it (`import «Init.Data.List»`
    reports "unknown module prefix 'Init.Data.List'" although
    `Init/Data/List` exists, rc=1 vs rc=0 unquoted). STACKS-H19 widens
    the flag to a name holding whitespace: `«Stacks Core»` is folded
    into the literal path element `Stacks Core` the same way, and no
    package's module tree contains a space (probed: `import
    «Init Data»` rc=1, `import Init.«Data List»` rc=1 "object file
    '.../Init/Data List.olean' ... does not exist"), so such a name can
    resolve nowhere either -- and `is_own_module` now brings it into
    the own set instead of letting the resolve leg skip it as an
    external import. STACKS-H20 widens it once more: a name holding a
    character no module name can (`StacksCore,Foo`) is own and
    flagged, and a clean own name followed by junk on its line
    (`import StacksCore"x"`, rc=1 against the pinned binary) is
    flagged by the shared `command_shape_holds_junk`, which reads the
    ORIGINAL text at the match end -- so `original=text` is threaded
    to the shared entries function here. The root resolve leg below
    fails a flagged name even when it matches a tracked module, so a
    root re-exported only through such a spelling can never pass green
    here and fail in a build."""
    return _lmn.import_name_entries_from_blanked(
        _strip_lean_comments(text), original=text
    )


def root_import_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return root_import_names_from_text(text)


def root_reexport_names_from_text(text):
    """Public re-exports in `text`: only `public import` (incl. `all`).

    This is the coverage set: a plain, private or meta import in a
    root does not propagate to downstream importers of the root, so
    it must not count as re-export coverage (see `PUBLIC_IMPORT`).
    STACKS-H22: the shared coverage grammar now also counts a
    `public import` sitting on a SAME-LINE RESTART -- behind the bare
    `module` header every root carries, `import A public import B`
    makes B a real re-export (probed rc=0), which the anchored
    pattern missed. The walk is header-gated, restart-token-anchored
    and multiplicity-preserving; see
    `lean_module_names.import_public_reexports_from_blanked`. The
    names/entries surfaces this function previously shared stay
    line-anchored (H15's reporting decision, H21's chain fences)."""
    return _lmn.import_public_reexports_from_blanked(
        _strip_lean_comments(text)
    )


def root_reexport_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return root_reexport_names_from_text(text)


# The own-module definition (bare `Stacks` root included; the dotted-
# prefix form keeps `StacksCoreFoo` external) moved to
# `lean_module_names.is_own_module` in STACKS-H17 so the whole-tree
# scan filters on exactly this predicate instead of a regex
# approximation of it; the rationale is documented there.
is_own_module = _lmn.is_own_module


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

    def test_string_and_char_literal_imports_are_not_coverage(self):
        """A re-export line inside a Lean string literal must not count
        as coverage, and a char literal must not flip the comment
        stripper into a string state that then counts a commented-out
        re-export as coverage. The pre-fix stripper kept string
        contents (so a multiline string containing
        `public import StacksCore.B` read as a real re-export) and had
        no char-literal handling at all, so a `'"'` char literal put
        it in STRING state for the rest of the file and a
        block-commented re-export after it counted as coverage --
        both false passes of exactly the commented-out class above.
        The stripper now blanks `--` line comments, nested `/- -/`
        block/doc comments, string contents, and char literals
        (mirroring the whole-tree scan in `test_toolchain_pin`), so an
        import line inside a string, and a commented import after a
        char literal, are not extracted, while a real import after a
        string holding a comment opener, after a char literal, or
        after an identifier prime (`foo'`, not a char opener) still
        is."""
        samples = {
            # Char literal holding a double quote, then a
            # block-commented re-export: must NOT be extracted.
            "def c := '\"'\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.A": ["StacksCore.A"],
            # Import line inside a multiline string literal: not
            # a real re-export, must NOT be extracted.
            'def s := "hello\npublic import StacksCore.B\n"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # Escaped-quote char literal, then a line-commented
            # re-export: must NOT be extracted.
            "def c := '\\''\n-- public import StacksCore.B\n"
            "public import StacksCore.A": ["StacksCore.A"],
            # Comment opener inside a string is not a comment, so
            # the real import after it still counts.
            'def s := "-- not a comment /- neither"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # A char literal alone does not hide a real import.
            "def c := '\"'\npublic import StacksCore.A": ["StacksCore.A"],
            # An identifier prime is not a char-literal opener.
            "def foo' := 1\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"root scan miscounted string/char import: {snippet!r}",
            )

    def test_char_literal_hex_and_unicode_escapes_are_not_coverage(self):
        """Char literals with multi-character escapes are blanked.

        Lean's char-literal grammar (`quotedCharCoreFn` in the pinned
        toolchain, `Lean/Parser/Basic.lean`) allows a single quotable
        escape, a hex escape `\\xHH` (exactly two hex digits), or a
        unicode escape `\\uHHHH` (exactly four hex digits). The pre-fix
        char pattern `'(?:\\\\.|[^'\\\\])'` only allowed a one-character
        escape, so `'\x41'`, `'\u0041'` and `'\u2665'` (all valid Lean,
        verified against the pinned `lean` binary) were not recognised
        as char literals: the stripper left their text in place and
        their quotes were treated as identifier primes, leaving
        trailing quote state for the rest of the file. The pattern now
        accepts the full escape grammar (with a single-character
        fallback for robustness), so such a char is blanked like any
        other and cannot flip the stripper into a string state that
        counts a commented-out re-export as coverage."""
        for char_lit in ("'\\x41'", "'\\u0041'", "'\\u2665'", "'\\x22'", "'\\x27'"):
            blanked = _strip_lean_comments(f"def c := {char_lit}\n")
            self.assertEqual(
                blanked,
                "def c := " + " " * len(char_lit) + "\n",
                f"char literal not blanked: {char_lit!r} -> {blanked!r}",
            )
        samples = {
            # A real import after a hex/unicode-escape char still counts.
            "def c := '\\x41'\npublic import StacksCore.A": ["StacksCore.A"],
            "def c := '\\u2665'\npublic import StacksCore.A": ["StacksCore.A"],
            # A block-commented import after such a char does not count.
            "def c := '\\x41'\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.A": ["StacksCore.A"],
            "def c := '\\u0041'\n-- public import StacksCore.B\n"
            "public import StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"root scan miscounted hex/unicode char import: {snippet!r}",
            )

    def test_guillemet_quoted_identifiers_are_not_coverage(self):
        """A quoted identifier `«...»` is one identifier token, not
        comment/string content, and passes through the stripper
        verbatim (mirroring the whole-tree scan in
        `test_toolchain_pin`).

        A guillemet identifier lexes as one token running to the
        first `»` in the pinned toolchain (verified against the
        pinned `lean` binary, including `«a"b»`, `«a/-b»` and a
        multiline identifier). The pre-fix stripper had no guillemet
        state, so a `"` inside `«a"b»` opened a string that paired
        with the next real string opener (counting a string-contained
        `public import StacksCore.B` as re-export coverage), and a
        `/-` inside `«a/-b»` opened a phantom block comment that
        blanked a real re-export on the next line (dropping it from
        coverage) -- one false pass and one false miss out of the
        same missing lexer state, both in the commented-out class
        above. The stripper now consumes `«...»` as one identifier
        token (to the first `»`, inclusive) and emits it verbatim,
        like any other code; an unterminated `«` (invalid Lean)
        falls back to a one-character advance, like an unterminated
        string."""
        passthrough = (
            'def «a"b» : Nat := 1\n',
            'def «a/-b» : Nat := 1\n',
            'def «a--b» : Nat := 1\n',
            "def «a'b» : Nat := 1\n",
            'def «a b» : Nat := 1\n',
            'def «» : Nat := 1\n',
            'def «a«b» : Nat := 1\n',
            'def foo«bar» : Nat := 1\n',
        )
        for snippet in passthrough:
            self.assertEqual(
                _strip_lean_comments(snippet), snippet,
                f"guillemet identifier not passed through verbatim: {snippet!r}",
            )
        # A multiline identifier is one token too -- its content is
        # glued onto one logical line (newlines -> NUL) so no
        # line-anchored pattern can fire inside it, per
        # `test_multiline_guillemet_identifiers_are_not_coverage`.
        self.assertEqual(
            _strip_lean_comments('def «a\nb» : Nat := 1\n'),
            'def «a\x00b» : Nat := 1\n',
            "multiline guillemet identifier not glued to one line",
        )
        samples = {
            # The `"` inside the identifier must not pair with the
            # next real string opener, so the string-contained
            # import B is not coverage.
            'def «a"b» : Nat := 1\ndef s := "\npublic import StacksCore.B\n"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # The `/-` inside the identifier must not open a block
            # comment, so the real re-export after it still counts.
            "def «a/-b» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"]
            ),
            # The `--` inside the identifier must not blank the rest
            # of its line (nor hide the re-export after it).
            "def «a--b» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"]
            ),
            # A multiline identifier does not hide the re-export
            # after it, and a real string after it is still blanked.
            'def «a\nb» : Nat := 1\ndef s := "public import StacksCore.B"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # A real block comment after a guillemet identifier is
            # still a comment.
            "def «a/-b» : Nat := 1\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.A": ["StacksCore.A"],
            # Unterminated guillemet (invalid Lean): one-char
            # fallback keeps the rest of the file scannable.
            "def «abc\npublic import StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"root scan miscounted guillemet identifier import: {snippet!r}",
            )
            reexports = root_reexport_names_from_text(snippet)
            self.assertEqual(
                reexports, expected,
                f"root scan miscounted guillemet identifier re-export: {snippet!r}",
            )

    def test_guillemet_quoted_module_names_are_own_and_resolve(self):
        """A module name spelled with guillemets in a root file names
        the module it quotes: it is own, it resolves, and (when
        `public`) it re-exports.

        `import «StacksCore.Foo»`, `import «StacksCore».Foo` and
        `import StacksCore.«Foo»` are all valid Lean (verified
        against the pinned `lean` binary). The pre-fix scan captured
        the raw token `«StacksCore.Foo»`, which `is_own_module`
        skipped as external, so a dangling guillemet-quoted name in
        a root passed the resolve leg green and failed only in a
        build -- and a public guillemet-quoted re-export never
        matched the tracked module name in the coverage leg. The
        extracted names are now de-quoted (a module name cannot
        contain a bare guillemet) before own/resolution/coverage
        checks."""
        resolve_samples = {
            "import «StacksCore.Foo»": ["StacksCore.Foo"],
            "import «StacksCore».Foo": ["StacksCore.Foo"],
            "import StacksCore.«Foo»": ["StacksCore.Foo"],
            "import all «Stacks.DoesNotExist»": ["Stacks.DoesNotExist"],
            "public import «StacksFrontier.Bar»": ["StacksFrontier.Bar"],
            "public import\n  «StacksCore.Wrapped»": ["StacksCore.Wrapped"],
            # A longer external name sharing the prefix, even
            # quoted, is not own.
            "import «StacksCoreFoo»": ["StacksCoreFoo"],
        }
        for snippet, expected in resolve_samples.items():
            self.assertEqual(
                root_import_names_from_text(snippet), expected, snippet
            )
        reexport_samples = {
            "public import «StacksCore.Foo»": ["StacksCore.Foo"],
            "public import «StacksCore».Foo": ["StacksCore.Foo"],
            "public import StacksCore.«Foo»": ["StacksCore.Foo"],
            "public import all «StacksFrontier.Bar»": ["StacksFrontier.Bar"],
        }
        for snippet, expected in reexport_samples.items():
            self.assertEqual(
                root_reexport_names_from_text(snippet), expected, snippet
            )
        for name in ("StacksCore.Foo", "StacksFrontier.Bar"):
            self.assertTrue(is_own_module(name), name)
        self.assertFalse(is_own_module("StacksCoreFoo"))

    def test_quoted_component_dots_never_resolve(self):
        """A dotted name quoted as ONE component is reported but never
        resolvable (STACKS-H18, closing the H15 string-model residue).

        Ground truth re-probed against the pinned v4.35.0 binary on
        this seat: `import Init.Data.List` rc=0 (dots join
        components), `import «Init.Data.List»` rc=1 "unknown module
        prefix 'Init.Data.List'" and `import Init.«Data.List»` rc=1
        ".../Init/Data.List.olean ... does not exist" -- a quoted
        component is ONE literal path element even when the dotted
        path exists. H15's de-quote decision is kept for reporting:
        `root_import_names_from_text` still names `StacksCore.Foo`
        for `import «StacksCore.Foo»` (the boundary leg above is
        unchanged); only the resolve flag moves, so the quoted
        spelling can no longer read as a resolving root import (or
        re-export) when a tracked `StacksCore/Foo.lean` happens to
        exist."""
        samples = {
            "import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            "public import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import StacksCore.«Foo»": [("StacksCore.Foo", True)],
            "import StacksCore.«Foo.Bar»": [("StacksCore.Foo.Bar", False)],
            "import «StacksCore.Foo».Bar": [("StacksCore.Foo.Bar", False)],
            "import «StacksCore».«Foo».Bar": [("StacksCore.Foo.Bar", True)],
            'import «StacksCore.Foo': [("StacksCore.Foo", False)],
            "import «StacksCore.\nFoo»": [("StacksCore.\x00Foo", False)],
            "public import StacksCore.Foo": [("StacksCore.Foo", True)],
            # STACKS-H19 moves this one: `Stacks Core` is a literal
            # path element no package can hold, so the name is own and
            # never resolvable -- see
            # `test_space_glued_own_root_names_never_resolve`.
            "import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
        }
        for snippet, expected in samples.items():
            entries = root_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"root scan misflagged quoted-component dots: {snippet!r}",
            )
        # Reporting keeps H15's de-quoted name; only resolvability moves.
        self.assertEqual(
            root_import_names_from_text("import «StacksCore.Foo»"),
            ["StacksCore.Foo"],
        )
        # Against the real tracked set: the quoted spelling of an
        # EXISTING module fails the resolve test the plain spelling
        # passes -- the exact false-green this closes.
        dotted = sorted(m for m in self.modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, resolvable in root_import_entries_from_text(snippet)
                if is_own_module(n) and (not resolvable or n not in self.modules)
            ]

        self.assertEqual(unresolved(f"import {name}"), [])
        self.assertEqual(unresolved(f"import «{name}»"), [name])
        self.assertEqual(unresolved(f"public import «{name}»"), [name])

    def test_space_glued_own_root_names_never_resolve(self):
        """A quoted component holding whitespace is reported, is own,
        and never resolves (STACKS-H19, the sibling of H18's dotted
        class).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (commit eb6cafb7290e, no builds): `import Init` rc=0;
        `import «Init Data»` rc=1 "unknown module prefix 'Init Data'"
        / "No directory 'Init Data' or file 'Init Data.olean' in the
        search path entries"; `import «Init Data».List` rc=1 the same
        (the `.List` continuation does not rescue the literal
        `Init Data` element); `import Init.«Data List»` rc=1 "object
        file '.../Init/Data List.olean' of module Init.«Data List»
        does not exist"; `import «Init».Data.List` rc=0. A legal module
        name contains no whitespace, so a name that holds any is
        looked up as a literal path element no search path has -- red
        in every build, whatever root it intended.

        Pre-fix this leg measured `is_own_module('Stacks Core.Foo') =
        False` (the dotted-prefix match fails on the space) and the
        resolve simulation returned `[]` for both `import «Stacks
        Core».Foo` and `import «StacksCore Foo».Bar` -- the scans
        SKIPPED them as external imports, so a root carrying one passed
        here and failed only in a build. Both names squash onto an own
        root once non-identifier characters are dropped (`Stacks Core`
        -> `StacksCore`, `StacksCore Foo` -> `StacksCoreFoo`, which
        begins with the own root `StacksCore`), and no package's module
        tree can hold a whitespace-holding component at all (measured
        at this pin: `git ls-files | grep -cE '[[:space:]]'` = 0), so
        ANY whitespace-containing extracted name now enters the own set
        and is flagged unresolved rather than skipped.

        Reporting is unchanged (H15's de-quoted name, space and all --
        the boundary leg above still pins the extracted
        `Stacks Core.Foo`), the whitespace-free prefix-sharing names
        stay external (`StacksCoreFoo`, pinned below and by
        `test_bare_stacks_root_imports_are_own_and_resolve`), and NUL
        is NOT whitespace, so H16's multiline-glue class keeps its own
        head-test route and its H18 dot flag."""
        samples = {
            "import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import «StacksCore Foo».Bar": [("StacksCore Foo.Bar", False)],
            "public import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import all «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            # whitespace anywhere in the name is the class, not only in
            # the component that squashes onto a root
            "import StacksCore.«Foo Bar»": [("StacksCore.Foo Bar", False)],
            "import «Stacks\tCore»": [("Stacks\tCore", False)],
            # an external-LOOKING whitespace name cannot name a
            # package module either -- it is flagged, not skipped
            "import «Init Data».List": [("Init Data.List", False)],
            # H16's NUL forms: not whitespace, so the flag they carry
            # is H18's dot rule, and the one without a dot stays
            # resolvable-flagged-False-by-path only
            "import «StacksCore.\nFoo»": [("StacksCore.\x00Foo", False)],
            "import StacksCore.«Foo\nBar»": [("StacksCore.Foo\x00Bar", True)],
            # unchanged spellings
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import StacksCore.Foo": [("StacksCore.Foo", True)],
            "import «StacksCoreFoo»": [("StacksCoreFoo", True)],
            # H18's dotted-external class is untouched by H19: no
            # whitespace, so it stays a legal external name shape
            "import «Mathlib.AlgebraicGeometry.Noetherian»": [
                ("Mathlib.AlgebraicGeometry.Noetherian", False)
            ],
        }
        for snippet, expected in samples.items():
            entries = root_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"root scan misflagged a space-glued name: {snippet!r}",
            )
        for name in ("Stacks Core.Foo", "StacksCore Foo.Bar",
                     "Init Data.List", "StacksCore.Foo Bar"):
            self.assertTrue(
                is_own_module(name),
                f"space-glued name skipped as external: {name!r}",
            )
        # the squash evidence, and the residue that must stay external
        self.assertEqual("Stacks Core".replace(" ", ""), "StacksCore")
        self.assertEqual("StacksCore Foo".replace(" ", ""), "StacksCoreFoo")
        self.assertFalse(is_own_module("StacksCoreFoo"))
        self.assertFalse(is_own_module("Mathlib.Data.List"))
        # Resolve simulation against the real tracked set, in the shape
        # `test_quoted_component_dots_never_resolve` pins: the
        # space-glued spelling of an EXISTING dotted module is caught
        # where the plain spelling is clean.
        dotted = sorted(m for m in self.modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, resolvable in root_import_entries_from_text(snippet)
                if is_own_module(n) and (not resolvable or n not in self.modules)
            ]

        self.assertEqual(unresolved(f"import {name}"), [])
        spaced = name.replace(".", " ", 1)
        self.assertEqual(
            unresolved(f"import «{spaced}»"), [spaced],
            f"space-glued spelling of tracked {name} passed green",
        )
        self.assertEqual(
            unresolved("import «Stacks Core».Foo"), ["Stacks Core.Foo"]
        )
        self.assertEqual(
            unresolved("public import «StacksCore Foo».Bar"),
            ["StacksCore Foo.Bar"],
        )
        # the whitespace-free tracked module set is unaffected: a plain
        # spelling of every tracked module still resolves
        self.assertEqual(unresolved(f"public import {name}"), [])

    def test_command_shape_junk_never_resolves(self):
        """A junk-overcaptured name and a clean own name followed by
        junk on its line are both reported, own, and never resolvable
        (STACKS-H20, the third sibling of H18's dotted and H19's
        space-glued classes).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (same instrument as H18/H19, no builds): `import Init,Data`
        rc=1 "unexpected token ','; expected command"; `import
        Init(Data)` rc=1; `import Init;` rc=1; `import Init-x` rc=1
        (comma, paren, semicolon, hyphen are not identifier characters
        -- the parser consumed only `Init`); `import Init"x"` rc=1
        "unexpected token; expected command"; `import Init 'x'` rc=1;
        `import Init«X»` rc=1 "unexpected identifier; expected
        command"; `import Init Data` rc=1; `import Init.` rc=1 and
        `import Init . Data.List` rc=1 (a name is not continued across
        whitespace or a dangling dot); while `import Init--c`,
        `import Init/-c-/`, `import Init /- c -/`, `import Init /--
        doc -/` and the same-line restart `import Init.Data.List
        import Init` are rc=0 -- after the name: end-of-line, a comment,
        or another `import` command, nothing else.

        Pre-fix this leg measured: `import StacksCore,Foo` extracted
        the whole overcapture `StacksCore,Foo` (the grammar's plain run
        swallows the comma), `is_own_module` said False on the junk
        character and the resolve leg SKIPPED it -- red in every
        build, visible nowhere; and `import StacksCore"x"` extracted
        the CLEAN own name `StacksCore` (the string blanked), which
        the resolve simulation counted as a resolving root import --
        the worst direction, a green here for a line the binary
        rejects. The cure: `name_contains_junk` (a name holding a
        character no legal module name can -- ASCII punctuation beyond
        `_`/`'`, or a component starting with `'`/a digit, probed by
        `import 'foo` and `import Init.2`; whitespace, NUL and
        non-ASCII keep their H19/H16/unicode-permissive routes) feeds
        `is_own_module` and the flag exactly as H19's whitespace rule
        does; `command_shape_holds_junk` scans the ORIGINAL text (the
        blanker preserves offsets) at the match end and is consumed by
        `root_import_entries_from_text`. Reporting keeps H15's
        decision -- the scan still NAMES `StacksCore,Foo` and still
        names `StacksCore` for the string form, and the coverage
        surfaces (names only, `public`-filtered) are unchanged; only
        the resolve verdict moves, as in H18 and H19."""
        samples = {
            # class 1: junk overcaptured INTO the name
            "import StacksCore,Foo": [("StacksCore,Foo", False)],
            "public import StacksCore,Foo": [("StacksCore,Foo", False)],
            "import StacksCore(Foo)": [("StacksCore(Foo)", False)],
            "import StacksCore.Foo(Bar)": [("StacksCore.Foo(Bar)", False)],
            "import StacksCore;": [("StacksCore;", False)],
            "import StacksCore-foo": [("StacksCore-foo", False)],
            "import StacksCore.'x": [("StacksCore.'x", False)],
            "import Init,Data": [("Init,Data", False)],
            "import «Stacks,Core»": [("Stacks,Core", False)],
            # class 2: clean own name, junk follows on the line
            'import StacksCore"x"': [("StacksCore", False)],
            'public import StacksCore"x"': [("StacksCore", False)],
            "import StacksCore«X»": [("StacksCore", False)],
            "import StacksCore Data": [("StacksCore", False)],
            "import StacksCore 'x'": [("StacksCore", False)],
            "import StacksCore.Foo.": [("StacksCore.Foo", False)],
            "import StacksCore . Foo": [("StacksCore", False)],
            # allowed followings (probed rc=0)
            "import StacksCore -- note": [("StacksCore", True)],
            "import StacksCore /- note -/": [("StacksCore", True)],
            "import StacksCore--glued": [("StacksCore", True)],
            "import StacksCore /-- doc -/": [("StacksCore", True)],
            "import StacksCore import StacksFrontier": [
                # STACKS-H21: the restart IS a second command (probed
                # rc=0), so its name now enters the entries surface
                # too -- see `test_same_line_import_restart_names`.
                ("StacksCore", True), ("StacksFrontier", True)
            ],
            "import\n  StacksCore": [("StacksCore", True)],
            # unchanged spellings across the earlier classes
            "import StacksCore.Foo": [("StacksCore.Foo", True)],
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            "import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import «StacksCore\nFoo»": [("StacksCore\x00Foo", True)],
            # no junk, no whitespace: legal external shape unchanged
            "import «StacksCoreFoo»": [("StacksCoreFoo", True)],
        }
        for snippet, expected in samples.items():
            entries = root_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"root scan misflagged command-shape junk: {snippet!r}",
            )
        # the name-level predicate, disjoint from H19's whitespace and
        # H16's NUL classes; the own set admits every junk name
        for name in ("StacksCore,Foo", "Stacks,Core", "Init,Data",
                     "StacksCore.'x", "StacksCore.2"):
            self.assertTrue(
                _lmn.name_contains_junk(name),
                f"junk-holding name not flagged: {name!r}",
            )
            self.assertTrue(
                is_own_module(name),
                f"junk name skipped as external: {name!r}",
            )
        for name in ("StacksCore.Foo", "Stacks Core.Foo",
                     "StacksCore\x00Foo", "StacksCore'",
                     "StacksCore.𝕜"):
            self.assertFalse(
                _lmn.name_contains_junk(name),
                f"legal name misflagged as junk: {name!r}",
            )
        self.assertFalse(is_own_module("StacksCoreFoo"))
        self.assertFalse(is_own_module("Mathlib.Data.List"))
        # the shape predicate is position-based over the original text
        self.assertTrue(
            _lmn.command_shape_holds_junk('import StacksCore"x"', 17)
        )
        self.assertFalse(
            _lmn.command_shape_holds_junk("import StacksCore -- c", 17)
        )
        # reporting unchanged (H15's decision): the overcapture keeps
        # its comma, the string form still names the clean root, and
        # public coverage still counts it by name
        self.assertEqual(
            root_import_names_from_text("import StacksCore,Foo"),
            ["StacksCore,Foo"],
        )
        self.assertEqual(
            root_reexport_names_from_text('public import StacksCore"x"'),
            ["StacksCore"],
        )
        # Resolve simulation over the tracked set, in the shape the
        # H18/H19 legs pin: a junk spelling of an EXISTING tracked
        # module is caught where the plain and comment-carrying
        # spellings stay clean -- pre-fix `import StacksCore"x"`
        # passed this simulation green.
        dotted = sorted(m for m in self.modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, resolvable in root_import_entries_from_text(snippet)
                if is_own_module(n) and (not resolvable or n not in self.modules)
            ]

        self.assertEqual(unresolved(f"import {name}"), [])
        self.assertEqual(unresolved(f"import {name} -- ok"), [])
        self.assertEqual(
            unresolved(f'import {name}"x"'), [name],
            f"junk-followed spelling of tracked {name} passed green",
        )
        self.assertEqual(
            unresolved("import StacksCore,Foo"), ["StacksCore,Foo"]
        )
        self.assertEqual(unresolved("import StacksCore«X»"), ["StacksCore"])
        self.assertEqual(
            unresolved('public import StacksCore"x"'), ["StacksCore"],
            "a root whose only re-export of StacksCore is a rejected "
            "line passed the resolve leg",
        )

    def test_same_line_import_restart_names(self):
        """``import A import B`` is TWO import commands; B's name and
        verdict enter the entries surface (STACKS-H21, the fourth
        sibling of H18's dotted, H19's space-glued and H20's junk
        classes, closing the line-anchor residue H20 documented).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (same instrument as H18/H19/H20, no builds): `import Init
        import Init.Prelude` rc=0 and the chained `import Init import
        Init.Prelude import Init.Data.AC` rc=0 -- the restarted command
        is a REAL import; `import Init import Init.Nope` rc=1 -- its
        dangling name fails the build; `import Init import` + newline +
        `Init.Prelude` rc=0 -- the restart's name wraps like a line-head
        name; `import Init import Init.Prelude;x` rc=1 -- junk after the
        restarted name is H20's shape class on the second command.
        Pre-H21 both scans were line-anchored and saw only A --
        measured: `import_name_entries_from_text('import StacksCore
        import Stacks.Nope') == [('StacksCore', True)]` -- so a root
        whose restarted name dangles or carries junk passed here green
        and failed only in a build.

        The cure lives in the shared helper: when H20's shape walk ends
        cleanly at a token-boundary bare `import` restart (the only
        restart the walk recognises -- `import Init public import
        Init.Prelude` probes rc=1 "cannot use `public import` without
        `module`" and stays H20's flagged junk), the entries loop
        rescans from that token with the same keyword-and-name grammar
        unanchored, so EVERY command's name enters the list, flagged
        exactly as an anchored name is (the restart's own trailing shape
        and its name-level class both apply, and restarts chain). A
        restart whose name slot holds a bare keyword token names nothing
        (probed `import Init import\npublic Init.Prelude` rc=1
        "unexpected token 'public'; expected identifier" for each of
        `import`/`public`/`private`/`module`) -- the chain then adds no
        entry and consumes nothing, so a line-started command after the
        broken restart keeps its pre-H21 anchored visibility. Reporting
        is H15's decision untouched: the names surface stays
        line-anchored, and only the resolve surface widened -- exactly
        the H18/H19/H20 direction (red, never invisible)."""
        samples = {
            # the measured leak: a dangling OWN name on the restarted
            # command is now visible-and-red
            "import StacksCore import Stacks.Nope": [
                ("StacksCore", True), ("Stacks.Nope", True)
            ],
            "import StacksCore import StacksFrontier": [
                ("StacksCore", True), ("StacksFrontier", True)
            ],
            # the restarted command carries its own verdicts, all three
            # pre-H21 classes plus the shape class at its own end
            "import StacksCore import StacksCore,Foo": [
                ("StacksCore", True), ("StacksCore,Foo", False)
            ],
            "import StacksCore import «StacksCore.Foo»": [
                ("StacksCore", True), ("StacksCore.Foo", False)
            ],
            "import StacksCore import «Stacks Core».Foo": [
                ("StacksCore", True), ("Stacks Core.Foo", False)
            ],
            'import StacksCore import StacksFrontier"x"': [
                ("StacksCore", True), ("StacksFrontier", False)
            ],
            # restarts chain, `all` and comment-interposed restarts
            # parse, and a wrapped restart name is captured
            "import StacksCore import StacksFrontier import Stacks.Nope": [
                ("StacksCore", True), ("StacksFrontier", True),
                ("Stacks.Nope", True),
            ],
            "import StacksCore import all Stacks.Nope": [
                ("StacksCore", True), ("Stacks.Nope", True)
            ],
            "import StacksCore /- note -/ import Stacks.Nope": [
                ("StacksCore", True), ("Stacks.Nope", True)
            ],
            "import StacksCore import\nStacks.Nope": [
                ("StacksCore", True), ("Stacks.Nope", True)
            ],
            # a name-level flag on the first command does not stop the
            # chain (the line is red for both names, not one)
            "import StacksCore,Foo import Stacks.Nope": [
                ("StacksCore,Foo", False), ("Stacks.Nope", True)
            ],
            # the broken-restart bails: a keyword token in the name slot
            # names nothing (probed rc=1) and no entry is fabricated; a
            # dangling restart keyword names nothing either; and a
            # `--` comment swallows the line, so its "restart" is
            # comment text the parser never sees
            "import StacksCore import import Stacks.Nope": [
                ("StacksCore", True)
            ],
            "import StacksCore import": [("StacksCore", True)],
            "import StacksCore -- note import Stacks.Nope": [
                ("StacksCore", True)
            ],
        }
        for snippet, expected in samples.items():
            entries = root_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"root scan mishandled a same-line import restart: {snippet!r}",
            )
        # reporting is H15's decision, untouched: the names surface
        # stays line-anchored (the agreement leg pins the corpus on it)
        self.assertEqual(
            root_import_names_from_text("import StacksCore import Stacks.Nope"),
            ["StacksCore"],
        )
        # H20's shape predicate itself is unchanged -- a bare-import
        # restart is still the allowed termination (this leg moved the
        # entries loop, not the walk)
        self.assertFalse(
            _lmn.command_shape_holds_junk(
                "import StacksCore import Stacks.Nope", 17
            )
        )
        # Resolve simulation over the real tracked set, in the shape the
        # H18/H19/H20 legs use: a restarted command's plain spelling of
        # an EXISTING module stays clean, its dangling own name is
        # caught -- pre-H21 it was invisible here, not merely green.
        dotted = sorted(m for m in self.modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, resolvable in root_import_entries_from_text(snippet)
                if is_own_module(n) and (not resolvable or n not in self.modules)
            ]

        self.assertEqual(unresolved(f"import StacksCore import {name}"), [])
        self.assertEqual(
            unresolved("import StacksCore import Stacks.Nope"), ["Stacks.Nope"],
            "the restarted command's dangling own name stayed invisible "
            "to the root resolve simulation",
        )

    def test_same_line_public_restart_is_coverage(self):
        """A `public import` on a same-line restart counts as
        coverage: behind the bare `module` header every root carries,
        `import A public import B` is TWO commands and the second is a
        real public re-export of B (STACKS-H22, closing H18
        recommendation 2 / H21 recommendation 1 -- the coverage
        surface's gap to the entries surface H21 widened).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (same instrument, no builds): behind a `module` header
        `import Init public import Init.Prelude` rc=0 (the restarted
        public command re-exports), the `public -> public` chain
        rc=0, `import Init meta import Init.Prelude public import
        Init.Data.AC` rc=0, the wrapped restart `public import` +
        newline + name rc=0 and `public` + newline + `import` rc=0;
        a `/- c -/` before the restart rc=0; WITHOUT the header the
        same spelling probes rc=1 "cannot use `public import` without
        `module`" -- which is why the chain is gated on a `module`
        command starting the file before the head command, and why
        H20's header-blind shape predicate keeps flagging the FIRST
        name junk there (that decision stands, fenced; the divergence
        is pinned below and proven inert by the toolchain suite's
        whole-tree agreement leg, 0 restart-bearing lines in the
        62,977 HEAD blobs at this pin, measured by this lane).
        `import A private import B` probes rc=1 (a `private` restart
        after a name is junk -- the walk stops there, it never
        counts), and `import A Init.Prelude` probes rc=1 (two names
        is not a restart). A bare or meta restart PASSED by the walk
        is a command but not a re-export, so it enters the traversal
        without entering the coverage list.

        The cure teaches the COVERAGE pattern its own chain --
        `import_public_reexports_from_blanked` in the shared grammar
        -- and leaves every other surface where H21 left it: the
        names API stays line-anchored (H15's reporting decision,
        asserted below), `public_only` entries still do not chain,
        and the bare-`import` chain of the resolve entries is
        untouched. A module whose only re-export sits on such a
        restart previously scored zero coverage while the build
        propagated it; the coverage leg could report a tracked tier
        "not re-exported" on exactly this spelling (and
        `test_no_duplicate_reexports` could miss a doubled one)."""
        samples = {
            # the measured gap: bare head, public restart -- the
            # restarted command IS a re-export
            "module\nimport StacksCore public import StacksFrontier": [
                "StacksFrontier"
            ],
            # public head chained by another public restart (duplicate
            # leg below needs both entries; the list keeps multiplicity)
            "module\npublic import StacksCore public import StacksFrontier": [
                "StacksCore", "StacksFrontier"
            ],
            # a bare restart after a public head is NOT coverage
            "module\npublic import StacksCore import StacksFrontier": [
                "StacksCore"
            ],
            # bare and meta restarts are traversed, not counted
            "module\nimport StacksCore import StacksCore.Foo "
            "public import StacksFrontier": ["StacksFrontier"],
            "module\nimport StacksCore meta import StacksCore.Foo "
            "public import StacksFrontier": ["StacksFrontier"],
            # `public meta import` is meta-only: not coverage (the
            # anchored head pattern already said so; the walk agrees)
            "module\nimport StacksCore public meta import StacksCore.Foo": [],
            # the restart's own name wraps (formatter style) and the
            # `public` token may sit at end of the previous line --
            # both probed rc=0
            "module\nimport StacksCore public import\n  StacksFrontier": [
                "StacksFrontier"
            ],
            "module\nimport StacksCore public\nimport StacksFrontier": [
                "StacksFrontier"
            ],
            # a blanked block comment between commands still separates
            # them on the SAME physical line (probed rc=0); a `--`
            # comment swallows the rest, so no restart is seen
            "module\nimport StacksCore /- note -/ public import "
            "StacksFrontier": ["StacksFrontier"],
            "module\nimport StacksCore -- note public import "
            "StacksFrontier": [],
            # no `module` header: `public import` mid-line is rc=1
            # "cannot use `public import` without `module`" -- the
            # gate keeps this invisible-to-the-build spelling exactly
            # as invisible as the anchored pattern had it
            "import StacksCore public import StacksFrontier": [],
            # `all` on the restart mirrors the anchored head arm (the
            # pinned head model counts `public import all` as
            # coverage; the binary rejects it in either position --
            # adjacent invalidity class, 0 occurrences, recorded in
            # this lane's envelope, NOT silently moved here)
            "module\nimport StacksCore public import all StacksFrontier": [
                "StacksFrontier"
            ],
            # glued keyword and `private` restarts stop the walk --
            # `publicimport` is one identifier token, `private
            # import` after a name probes rc=1 (neither parses as a
            # re-export even in principle)
            "module\nimport StacksCore publicimport StacksFrontier": [],
            "module\nimport StacksCore private import StacksFrontier": [],
            # restart chaining reaches a dangling second public name:
            # coverage counts what the command re-exports; the
            # resolve legs own the dangling verdict, red never invisible
            "module\nimport StacksCore public import StacksFrontier "
            "public import Stacks.Nope": ["StacksFrontier", "Stacks.Nope"],
            # the doubled re-export the duplicate leg must now see
            "module\npublic import StacksCore public import StacksCore": [
                "StacksCore", "StacksCore"
            ],
            # a multiline quoted identifier stays identifier content:
            # the blanker glues its newlines to NUL, no line-head
            # command fires inside it, and the walk cannot enter
            # (a guillemet stops it) -- H16's law, unchanged
            "module\ndef «x\npublic import StacksCore.B\n» : Nat := 1": [],
        }
        for snippet, expected in samples.items():
            reexports = root_reexport_names_from_text(snippet)
            self.assertEqual(
                reexports, expected,
                "coverage surface mishandled a same-line public "
                f"restart: {snippet!r}",
            )
        # H15's reporting decision, untouched: the NAMES surface
        # stays line-anchored -- a restarted public name is coverage,
        # but it is still not a reported import NAME, and the only
        # surface that moves is the coverage membership set. Measured
        # at this pin: [] on the gap sample while coverage counts it.
        self.assertEqual(
            _lmn.import_names_from_blanked(
                _strip_lean_comments(
                    "module\nimport StacksCore public import StacksFrontier"
                ),
                public_only=True,
            ),
            [],
        )
        # the entries fences stand (H21): `public_only` coverage
        # entries do not chain, and the resolve entries stay
        # header-blind -- H20's shape predicate flags the FIRST name
        # junk on a public restart (`import A public import B` is
        # rc=1 without a header, and the walk never follows a
        # `public` token), so it never sees the second name at all.
        # The surfaces now KNOWINGLY differ on this spelling: entries
        # say `StacksCore` is junk-shaped, coverage says
        # `StacksFrontier` is re-exported behind the roots' header.
        # That divergence is deliberate, pinned here, and proven
        # inert on real content by the toolchain suite's whole-tree
        # surfaces-agree leg.
        restart = "module\nimport StacksCore public import Stacks.Nope"
        self.assertEqual(
            root_import_entries_from_text(restart), [("StacksCore", False)],
        )
        self.assertTrue(_lmn.command_shape_holds_junk(restart, 24))
        self.assertEqual(
            _lmn.import_name_entries_from_blanked(
                _strip_lean_comments(
                    "module\npublic import StacksCore "
                    "public import StacksFrontier"
                ),
                public_only=True,
                original="module\npublic import StacksCore "
                "public import StacksFrontier",
            ),
            [("StacksCore", False)],
        )
        # Resolve-simulation honesty: coverage counting the restarted
        # name keeps it VISIBLE to the membership legs -- a module
        # re-exported only through a restart now counts (this is the
        # direction the gap was false in), and a dangling restarted
        # re-export stays caught by the entries leg above.
        self.assertEqual(
            root_reexport_names_from_text(
                "module\npublic import StacksCore import Stacks.Nope"
            ),
            ["StacksCore"],
            "a bare restart was counted as coverage (it is not a "
            "re-export: `import A` propagation requires `public`)",
        )

    def test_multiline_guillemet_identifiers_are_not_coverage(self):
        """A multiline quoted identifier's continuation lines are
        identifier content, not re-exports, and must not count as
        coverage.

        A quoted identifier may span lines in the pinned toolchain
        (verified against the pinned `lean` binary: `def «x\\npublic
        import StacksCore.B\\n» : Nat := 1` compiles clean), so
        verbatim passthrough let an import-like continuation line
        inside an identifier count as a root re-export -- a false
        pass of the coverage leg, the worst direction for this
        suite (it claims a module is re-exported that no import
        line names). Blanking the whole identifier instead would
        hide a multiline guillemet-quoted module name (valid Lean:
        `import «StacksCore.\\nFoo»` names a module, it does not
        fail to parse), weakening the resolve leg. The stripper
        therefore emits a multiline identifier with newlines
        replaced by NUL: the content stays on one logical line so
        no line anchor fires inside it, and a multiline module
        name remains one captured token whose de-quoted name
        contains NUL and matches no tracked module."""
        samples = {
            # Import-like continuation line inside a multiline
            # identifier: not coverage, not even an import.
            "def «x\npublic import StacksCore.B\n» : Nat := 1\n"
            "public import StacksCore.A": (["StacksCore.A"],
                                           ["StacksCore.A"]),
            # Indented continuation line: same.
            "def «x\n  public import StacksCore.B\n» : Nat := 1\n"
            "public import StacksCore.A": (["StacksCore.A"],
                                           ["StacksCore.A"]),
            # A multiline identifier does not hide the re-export
            # after it.
            "def «a\nb» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"], ["StacksCore.A"]),
            # A multiline module name stays one captured token
            # (NUL for the newline), resolving to no tracked
            # module -- red, never silently green.
            "import «StacksCore.\nFoo»": (["StacksCore.\x00Foo"], []),
        }
        for snippet, (expected, expected_public) in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"root scan miscounted multiline guillemet: {snippet!r}",
            )
            reexports = root_reexport_names_from_text(snippet)
            self.assertEqual(
                reexports, expected_public,
                f"root scan miscounted multiline guillemet re-export: {snippet!r}",
            )

    def test_quoted_module_name_boundary_extracts_lean_names(self):
        """A quoted component's `»` closes the module name unless a
        `.` continues it: the extraction names what the pinned
        toolchain's header parser (`Lean/Elab/ParseImportsFast.lean`,
        `moduleIdent`) consumes, and the no-space keyword forms are
        scanned.

        STACKS-H17. The pre-fix root patterns captured `(\\S+)` after
        `import`, swallowing a trailing `»` and anything glued after
        it, then `_dequote_module_name` removed the guillemets and
        masked the difference -- so `public import «StacksCore.Foo»X`
        extracted `StacksCore.FooX` and `import StacksCore.«Foo»Bar`
        extracted `StacksCore.FooBar`, names Lean never imports,
        while the whole-tree scan in `test_toolchain_pin` extracted
        `StacksCore.Foo` for both (measured DIFF, and against the
        pinned binary: a quoted identifier runs to the first `»`, a
        plain run stops at a guillemet, and only `.` continues after
        `»` -- `import Init.«Data»List` reports `unexpected
        identifier`, the name consumed is `Init.Data`). The keyword
        boundary had the opposite residue: `import\\s+` / `all\\s+`
        made `import«X»` and `import all«X»` invisible to both
        scans although the pinned binary accepts them (`import«Init»`
        and `import«Init».Data` compile CLEAN -- `keywordCore`
        matches the keyword then skips whitespace with no boundary
        check), and `importall X` / `importfoo` are single
        identifier tokens (unknown command) -- so the boundary class
        is pinned both ways here. Extraction now comes from the
        shared `lean_module_names` grammar both suites import."""
        samples = {
            # `»` closes the name; glued text after it is not part of
            # it (pinned-pre-fix DIFF: extracted FooX/FooBar).
            "public import «StacksCore.Foo»X": (
                ["StacksCore.Foo"], ["StacksCore.Foo"]),
            "import StacksCore.«Foo»Bar": (["StacksCore.Foo"], []),
            # A `.` after `»` continues the name (pinned-pre-fix the
            # toolchain scan under-captured; the root scan already
            # agreed -- both now agree on the full name).
            "public import «StacksCore.Foo».Bar": (
                ["StacksCore.Foo.Bar"], ["StacksCore.Foo.Bar"]),
            "import «StacksCore».«Foo».Bar": ["StacksCore.Foo.Bar"],
            # A plain component stops at a guillemet (identifier
            # token boundary), and a trailing dot is not a component
            # (isIdCont requires an identifier start after it).
            "import StacksCore«X»": ["StacksCore"],
            "import StacksCore.Foo.": ["StacksCore.Foo"],
            # No-space keyword forms are real imports (verified CLEAN
            # against the pinned binary) -- pre-fix invisible.
            "import«StacksCore.Missing»": ["StacksCore.Missing"],
            "public import«StacksCore.Foo»": (
                ["StacksCore.Foo"], ["StacksCore.Foo"]),
            "import all«StacksCore.Missing»": ["StacksCore.Missing"],
            # ... while a glued keyword is a single identifier token
            # (unknown command), so it must extract nothing.
            "importall StacksCore.Foo": [],
            "importfoo StacksCore.Foo": [],
            # A quoted component may hold spaces (content is raw to
            # the first `»`); the name keeps them. STACKS-H19: such a
            # name is now OWN and flagged never-resolvable (a literal
            # `Stacks Core` path element exists in no package), which
            # is a resolve-leg decision, not an extraction one -- the
            # extracted name reported here is unchanged from H15/H17.
            "import «Stacks Core».Foo": ["Stacks Core.Foo"],
            # The H16 NUL glue survives the new grammar: a multiline
            # quoted name stays one captured token.
            "import «StacksCore.\nFoo»": ["StacksCore.\x00Foo"],
        }
        for snippet, expected in samples.items():
            names = root_import_names_from_text(snippet)
            self.assertEqual(
                names,
                expected if isinstance(expected, list) else expected[0],
                f"root scan misnamed quoted module name: {snippet!r}",
            )
            reexports = root_reexport_names_from_text(snippet)
            self.assertEqual(
                reexports,
                expected[1] if isinstance(expected, tuple) else [],
                f"root scan miscounted quoted re-export: {snippet!r}",
            )

    def test_nonpublic_root_imports_are_not_reexport_coverage(self):
        """A plain, meta, or `public meta` root import is not a re-export.

        In Lean's module system only `public import` (including
        `public import all`) propagates to downstream importers of the
        file; a plain `import X` makes `X` available only to the
        importing file, and a (public) `meta import` only in meta
        context. The pre-fix root scan extracted every visibility as
        coverage via `root_import_names`, so a tier root that
        demoted a re-export `public import X` to `import X` (or
        `meta import X`) passed `test_every_tracked_tier_module_is_
        reexported` green while downstream importers of the root
        never saw `X` -- the same invisibility class as the
        commented-out re-exports above. `root_import_names` still
        extracts every form so the resolve leg fails a dangling
        non-public name, but coverage now uses
        `root_reexport_names` (public only). Wrapped public
        re-exports and a comment between `public` and `import`
        still count, as does `public import all`."""
        # Non-public visibilities: not re-export coverage.
        non_public = {
            "import StacksCore.A": [],
            "import all StacksCore.A": [],
            "meta import StacksCore.A": [],
            "public meta import StacksCore.A": [],
            "public meta import all StacksCore.A": [],
            # A `public` inside a comment does not make a plain
            # import public.
            "/- public -/ import StacksCore.A": [],
        }
        for snippet, expected in non_public.items():
            names = root_reexport_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"non-public import counted as coverage: {snippet!r}",
            )
            # ... but the resolve extraction still sees the name.
            resolved = root_import_names_from_text(snippet)
            self.assertIn("StacksCore.A", resolved, snippet)
        # Public visibilities: re-export coverage.
        public = {
            "public import StacksCore.A": ["StacksCore.A"],
            "public import all StacksCore.A": ["StacksCore.A"],
            "public import\n  StacksCore.A": ["StacksCore.A"],
            "public import all\n  StacksCore.A": ["StacksCore.A"],
            "public /- note -/ import StacksCore.A": ["StacksCore.A"],
            "public import /- note -/ StacksCore.A": ["StacksCore.A"],
            "public import -- note\n  StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in public.items():
            names = root_reexport_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"public re-export not counted as coverage: {snippet!r}",
            )

    def test_main_root_reexports_both_tiers(self):
        """`import Stacks` must pull in both tier roots; otherwise the
        consumer-facing entry module hides a whole tier."""
        names = set(root_reexport_names(MAIN_ROOT))
        for tier in ("StacksCore", "StacksFrontier"):
            self.assertIn(tier, names, f"{MAIN_ROOT} does not import the {tier} root")

    def test_own_module_root_imports_resolve(self):
        """Every own-module import in a tier root names a tracked file;
        a dangling name fails `lake build` of that root. STACKS-H18:
        the check is component-structural too -- a name quoted with
        dots inside a component (`public import «StacksCore.Foo»`)
        names no buildable module however the tracked paths are
        arranged, so it fails here instead of passing green and
        failing only in a full build. STACKS-H19 extends the same flag
        to a name holding whitespace (`import «Stacks Core».Foo`): the
        pinned parser folds it into a literal `Stacks Core` path
        element, which no search path has. STACKS-H20 extends the flag
        to the command-shape residue: a name that overcaptured junk
        past the identifier run (`import StacksCore,Foo`) and a clean
        own name whose line continues with anything the parser does
        not allow after a command (`import StacksCore"x"`) -- the
        pinned binary rejects both spellings outright."""
        for root_file in (MAIN_ROOT,) + TIER_ROOTS:
            text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
            for name, resolvable in root_import_entries_from_text(text):
                if not is_own_module(name):
                    continue  # external package (Mathlib, batteries, ...)
                if not resolvable:
                    self.fail(
                        f"{root_file} imports {name!r} spelled so that it "
                        "can never resolve -- dots inside a quoted "
                        "component (one literal path element, dot "
                        "included), whitespace in the name (a literal "
                        "element no package's module tree holds), junk "
                        "overcaptured into the name past the identifier "
                        "run, or junk following the name on its line "
                        "(the parser allows only end-of-line, a comment "
                        "or another import command there) -- the pinned "
                        "parser fails this spelling in every build"
                    )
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
            names = root_reexport_names(root_file)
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
        listed = {root_file: set(root_reexport_names(root_file)) for root_file in TIER_ROOTS}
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
