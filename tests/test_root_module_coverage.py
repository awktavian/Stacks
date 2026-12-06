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
PUBLIC_IMPORT = re.compile(
    r"^[ \t]*public\s+import\s+(?:all\s+)?(\S+)",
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


_STRING_RE = re.compile(r'"(?:\\.|[^"\\])*"', re.DOTALL)
# Lean char-literal escapes (`quotedCharCoreFn` in the pinned toolchain,
# `Lean/Parser/Basic.lean`): a single quotable escape, a hex escape
# `\xHH` (exactly two hex digits), or a unicode escape `\uHHHH` (exactly
# four). The alternation tries the multi-character forms first and keeps
# a single-character `\\.` fallback, so the pattern accepts every valid
# Lean char literal (e.g. `'\x41'`, `'A'`, `'♥'`).
_CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\])'")
_SPECIAL_RE = re.compile(r'"|/-|--|«|' + "'")
_NESTED_RE = re.compile(r"/-|-/")


def _blackout(segment):
    """Replace every char of `segment` with a space, preserving newlines."""
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def _strip_lean_comments(text):
    """Blank out Lean comments and string/char contents.

    Every character of a `--` line comment, a (nested) `/- -/` block
    comment (including `/--` doc comments), a double-quoted string,
    or a char literal is replaced with a space, preserving newlines
    and offsets, so the line-anchored import pattern sees the same
    line structure. This mirrors the whole-tree scan in
    `test_toolchain_pin`: an import line inside a string literal is
    not a re-export, and a comment opener inside a string must not
    start a comment. The previous per-character stripper kept string
    contents (so a string-contained `public import …` counted as
    coverage) and had no char-literal state, so a `'"'` char literal
    flipped it into STRING state for the rest of the file and a
    block-commented re-export after it counted as coverage. A `'`
    is only treated as a char-literal opener when the preceding
    character is not an identifier character, so an identifier prime
    (`foo'`) is not mistaken for one. A `«...»` quoted identifier
    is consumed as one verbatim token (to the first `»`), so
    specials inside it are identifier content; a MULTILINE one has
    its newlines replaced with NUL so identifier content cannot
    begin a new logical line (see `test_multiline_guillemet_
    identifiers_are_not_coverage`). Root files are pure
    import lists today; this exists so that commenting a re-export
    out, or quoting one inside a string, can never again read as
    coverage.
    """
    out = []
    i, n = 0, len(text)
    while i < n:
        match = _SPECIAL_RE.search(text, i)
        if match is None:
            out.append(text[i:])
            break
        out.append(text[i:match.start()])
        token = match.group(0)
        start = match.start()
        if token == '"':
            string = _STRING_RE.match(text, start)
            if string is None:
                out.append(" ")
                i = start + 1
            else:
                out.append(_blackout(string.group(0)))
                i = string.end()
        elif token == "'":
            prev = text[start - 1] if start > 0 else ""
            char = _CHAR_RE.match(text, start) if not (
                prev.isalnum() or prev in "_'"
            ) else None
            if char is None:
                out.append("'")
                i = start + 1
            else:
                out.append(_blackout(char.group(0)))
                i = char.end()
        elif token == "«":
            # A quoted identifier `«...»` is one identifier token
            # running to the first `»` (guillemets do not nest in
            # the pinned toolchain), so any `"`, `/-`, `--` or `'`
            # inside it is identifier content, not a
            # string/comment/char opener. A single-line identifier
            # is emitted verbatim (guillemet-quoted module names
            # depend on verbatim capture); a MULTILINE one has its
            # newlines replaced with NUL, gluing it onto one
            # logical line: verbatim passthrough let an
            # import-shaped continuation line inside a multiline
            # identifier count as a re-export (false coverage),
            # while blanking the content would hide a valid
            # multiline quoted module name (`import «StacksCore.\n
            # Foo»` is valid Lean naming a module). NUL keeps the
            # name captured by the `(\S+)` patterns above, and a
            # de-quoted name containing NUL names no tracked
            # module (`is_own_module` still sees the dotted root
            # prefix, so the resolve leg fails it) -- red, never
            # silently green. An unterminated `«` (invalid Lean,
            # so absent from tracked files) falls back to a
            # one-character advance, like an unterminated string.
            end = text.find("»", start + 1)
            if end == -1:
                out.append("«")
                i = start + 1
            else:
                out.append(text[start:end + 1].replace("\n", "\x00"))
                i = end + 1
        elif token == "--":
            end = text.find("\n", start)
            if end == -1:
                end = n
            out.append(_blackout(text[start:end]))
            i = end
        else:  # `/-` block comment, nesting depth tracked
            depth = 1
            j = start + 2
            while depth > 0:
                inner = _NESTED_RE.search(text, j)
                if inner is None:
                    j = n
                    break
                depth += 1 if inner.group(0) == "/-" else -1
                j = inner.end()
            out.append(_blackout(text[start:j]))
            i = j
    return "".join(out)


def _dequote_module_name(name):
    """Strip guillemet quoting from a module name.

    A module name is a dotted ident; each component may be spelled
    as a quoted identifier `«...»`, and the whole name may be one
    quoted identifier. A module name cannot contain a bare
    guillemet, so removing every `«`/`»` recovers the semantic
    name (`«StacksCore».Foo` and `StacksCore.«Foo»` both name
    `StacksCore.Foo`)."""
    return name.replace("«", "").replace("»", "")


def root_import_names_from_text(text):
    return [
        _dequote_module_name(name)
        for name in IMPORT.findall(_strip_lean_comments(text))
    ]


def root_import_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return root_import_names_from_text(text)


def root_reexport_names_from_text(text):
    """Public re-exports in `text`: only `public import` (incl. `all`).

    This is the coverage set: a plain, private or meta import in a
    root does not propagate to downstream importers of the root, so
    it must not count as re-export coverage (see `PUBLIC_IMPORT`).
    """
    return [
        _dequote_module_name(name)
        for name in PUBLIC_IMPORT.findall(_strip_lean_comments(text))
    ]


def root_reexport_names(root_file):
    text = (ROOT / root_file).read_text(encoding="utf-8", errors="replace")
    return root_reexport_names_from_text(text)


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
