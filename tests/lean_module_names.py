"""Shared Lean module-name grammar for the offline import scans.

Used by ``test_toolchain_pin.py`` (whole-tree own-import scan) and
``test_root_module_coverage.py`` (root re-export scan). STACKS-H17
consolidated here, from the two suites, the verbatim-duplicated
comment/string/char blanker, ``_dequote_module_name``, and the
name grammar -- the duplication is what let the two scans drift:
the root patterns captured a bare ``(\\S+)`` after ``import`` (which
swallowed a trailing ``»`` plus anything glued after it, and
de-quoting then masked the difference), while this grammar's
predecessor in ``test_toolchain_pin`` anchored on the own roots and
stopped the suffix at ``»`` (which truncated ``«StacksCore.Foo».Bar``
to ``StacksCore.Foo`` for the same spelling where the root scan
extracted the full name). The six measured cross-scan disagreements
are pinned agreed in both suites' H17 legs.

The name grammar models the pinned v4.35.0 header parser,
``Lean/Elab/ParseImportsFast.lean`` ``moduleIdent``, verified
against the pinned ``lean`` binary:

* a module name is a sequence of components joined by ``.``;
* a QUOTED component is ``«`` plus raw text up to the FIRST ``»``
  (guillemets do not nest; the content may hold dots, spaces,
  quotes, comment openers, newlines -- a NEWLINE inside a terminated
  quote means the blanker already glued it to NUL, see below);
* a PLAIN component is a maximal run of identifier characters and
  stops at a dot, whitespace, or a guillemet -- ``Init«Data»List``
  names ``Init`` with ``«Data»List`` left over (``unexpected
  identifier`` against the binary);
* only a ``.`` continues a name after a ``»`` -- ``«Init.Data»List``
  names the single literal component ``Init.Data`` (resolution
  reports ``unknown module prefix 'Init.Data'``), it does not glue
  ``List`` onto the name;
* the keywords ``module`` / ``public`` / ``meta`` / ``import`` /
  ``all`` match their literal text and the following name must
  begin at a TOKEN boundary: whitespace, or ``«`` (a quoted
  component), or end of line. ``keywordCore`` matches the keyword
  characters then skips whitespace -- it does not check what follows
  -- so ``import«X»`` and ``import all«X»`` are REAL imports
  (``import«Init»`` and ``import«Init».Data`` compile CLEAN against
  the binary), while ``importall X`` / ``importfoo`` lex as one
  identifier token (``unexpected identifier; expected command``)
  and import nothing.

The extracted NAME is the de-quoted capture: stripping ``«``/``»``
from the consumed source text yields exactly the dot-joined name the
parser built (a quoted component's content is taken verbatim, dots
inside included), so ``«StacksCore».Foo``, ``StacksCore.«Foo»`` and
``«StacksCore».«Foo».Bar`` all extract their semantic dotted name
(H15's model, kept). The one residue of that string model -- a
quoted component whose CONTENT holds dots, ``«StacksCore.Foo»``,
which the compiler treats as ONE literal path component and fails
(probed: ``import «Init.Data.List»`` reports ``unknown module prefix
'Init.Data.List'`` even though ``Init/Data/List`` exists) -- was
kept deliberately through H17 for reporting and is CLOSED on the
resolve side by STACKS-H18: `quoted_component_has_dot` flags such a
spelling never-resolvable, the suites' resolve legs consume
`import_name_entries_from_blanked` instead of raw names, and the
cross-scan agreement corpus compares the flags too. The de-quoted
name is still what the scans SAY an import names (a build is red on
this spelling, so it stays visible -- the red-never-invisible law is
served, not traded); only "does it resolve" moved to being
component-structural, exactly as the pinned parser resolves.

STACKS-H19 closes the direct sibling of that class, which was
INVISIBLE rather than merely mis-flagged: a quoted component whose
content holds WHITESPACE -- ``import «Stacks Core».Foo``, ``import
«StacksCore Foo».Bar`` -- de-quotes to a name containing a space, the
dotted-prefix match in `is_own_module` fails on that space, and both
suites' resolve legs therefore SKIPPED the name as an external package
import. It is red in every build all the same: the parser folds the
quoted component into ONE literal path element, space included (probed
on the pinned v4.35.0 binary: ``import «Init Data»`` rc=1 ``unknown
module prefix 'Init Data'`` / ``No directory 'Init Data' or file
'Init Data.olean' in the search path entries``; ``import
«Init Data».List`` rc=1 identically; ``import Init.«Data List»`` rc=1
``object file '.../Init/Data List.olean' of module Init.«Data List»
does not exist``; ``import «Init».Data.List`` rc=0), and no package's
module tree has a whitespace-holding component (measured: ``git
ls-files | grep -cE '[[:space:]]'`` = 0 in the repo at this pin). Such
a name can name no external package either -- and its own-root intent
shows through once non-identifier characters are dropped (``Stacks
Core`` -> ``StacksCore``, ``StacksCore Foo`` -> ``StacksCoreFoo``, an
own root as prefix) -- so `name_contains_whitespace` now feeds BOTH
resolve surfaces: `never_resolves_as_spelled` flags the name
unresolvable, and `is_own_module` admits ANY whitespace-containing
extracted name into the own set instead of letting the legs skip it.
Reporting and extraction stay untouched (the de-quoted name keeps the
space, still pinned by each suite's boundary leg); a whitespace-free
name sharing the own-root letters (``StacksCoreFoo``) is a legal
external name and stays out, and NUL -- H16's multiline glue,
deliberately not a whitespace character -- keeps its own head-test
route.

The blanker (comments, strings, chars, guillemet token-gluing) is
shared too -- both suites carried byte-identical copies since H15,
and the toolchain side's old claim that the root stripper "keeps
string contents" went stale when H14 landed string blanking in
both. A multiline ``«...»`` identifier is emitted with newlines
replaced by NUL (H16): content cannot then start a line for the
line-anchored patterns, while a multiline quoted module name stays
captured (its NUL-containing de-quoted name matches no tracked
module -- red, never invisible).
"""

import re

# ---------------------------------------------------------------------------
# Comment / string / char blanker (shared by both suites).
# ---------------------------------------------------------------------------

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


def blank_lean_comments_and_strings(text):
    """Blank out Lean comments and string/char contents.

    Every character of a `--` line comment, a (nested) `/- -/` block
    comment (including `/--` doc comments), a double-quoted string,
    or a char literal is replaced with a space, preserving newlines
    and offsets, so the line-anchored import patterns see the same
    line structure. An import line inside a string or comment is not
    an import and must not count, and a comment opener inside a
    string must not start a comment. The previous per-character
    stripper kept string contents (so a string-contained
    `public import …` counted as coverage) and had no char-literal
    state, so a `'"'` char literal flipped it into STRING state for
    the rest of the file and a block-commented re-export after it
    counted as coverage. A `'` is only treated as a char-literal
    opener when the preceding character is not an identifier
    character, so an identifier prime (`foo'`) is not mistaken for
    one. A `«...»` quoted identifier is consumed as one verbatim
    token (to the first `»`), so specials inside it are identifier
    content; a MULTILINE one has its newlines replaced with NUL so
    identifier content cannot begin a new logical line (see each
    suite's `test_multiline_guillemet_identifiers_are_not_*` leg --
    blanking the content would hide a valid multiline quoted module
    name, which is real Lean: `import «StacksCore.\nFoo»` parses).
    Root files are pure import lists today; this exists so that
    commenting a re-export out, or quoting one inside a string, can
    never again read as coverage.

    Token jumping (regex search for the next special, rather than a
    per-character loop) keeps the whole-tree scan affordable: at
    ~63k files / ~1 GB of Lean source a char loop would dominate the
    suite.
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
            # name captured by the patterns below, and a
            # de-quoted name containing NUL names no tracked
            # module (the own filter still sees the dotted root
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


def dequote_module_name(name):
    """Strip guillemet quoting from an extracted module-name token.

    A module name is a dotted ident; each component may be spelled
    as a quoted identifier `«...»`, and the whole name may be one
    quoted identifier. A module name cannot contain a bare
    guillemet, so removing every `«`/`»` recovers the semantic
    name (`«StacksCore».Foo` and `StacksCore.«Foo»` both name
    `StacksCore.Foo`)."""
    return name.replace("«", "").replace("»", "")


# ---------------------------------------------------------------------------
# The import line, with the pinned parser's name grammar.
# ---------------------------------------------------------------------------

# One name component, as `moduleIdent` consumes it (see module
# docstring): a terminated quoted identifier (raw content to the
# first `»`); else an UNTERMINATED quoted identifier to end of line
# (invalid Lean -- the blanker passes an unterminated `«` through as
# one char -- captured so the name stays visible and red rather than
# invisible); else a maximal plain run, stopping at a dot,
# whitespace or a guillemet. The overcapture of trailing
# non-identifier junk (a comma, a `(`) inside the plain run names a
# module no path can match -- red, never invisible, and the same
# choice the old `(\S+)` capture made.
_COMPONENT = r"«[^»]*»|«[^»\n]*|[^.\s»«]+"
# Components join with a single `.` and nothing else: a `»` ends the
# name unless a `.` continues it, and a trailing `.` (no component
# after it) is not part of the name.
MODULE_SOURCE = rf"(?:{_COMPONENT})(?:\.(?:{_COMPONENT}))*"
# A keyword is followed by whitespace, a quoted name (the only
# non-whitespace character that may begin a name without gluing
# into the keyword token), or end of line; anything else lexes the
# keyword into a single longer identifier (`importall`,
# `importfoo` -- one token, no import).
_KW_END = r"(?=[«\s]|$)"

_KEYWORDS = (
    r"^[ \t]*"
    r"(?:(?:public|private)\s+)?"
    r"(?:meta\s+)?"
    rf"import{_KW_END}\s*"
    rf"(?:all{_KW_END}\s*)?"
)

# Every import visibility: the resolve leg must see a dangling name
# of any form (`public`, `private`, `meta`, plain; wrapped; `all`).
IMPORT_RE = re.compile(_KEYWORDS + "(" + MODULE_SOURCE + ")", re.MULTILINE)
# Re-export coverage is the subset with `public` visibility: the
# module-system rule is that only `public import` (including
# `public import all`) propagates to downstream importers of the
# file. The pattern deliberately has no `meta` alternative:
# `public meta import` is meta-only and must not match as public
# coverage. Whitespace between tokens is `\s+` (including newlines),
# mirroring `IMPORT`, so the wrapped form and a comment between
# `public` and `import` (blanked to spaces) still match.
PUBLIC_IMPORT_RE = re.compile(
    r"^[ \t]*public\s+"
    rf"import{_KW_END}\s*"
    rf"(?:all{_KW_END}\s*)?"
    "(" + MODULE_SOURCE + ")",
    re.MULTILINE,
)

# Whitespace between tokens is `\s+`, not `[ \t]+`, in the modifier
# slots: the formatter wraps long module names onto the next line
# (`public import\n  StacksFrontier.…`; 1,822 such lines at the
# current pin, every one an own-module import). A same-line-only
# pattern silently skipped every one of them.


def import_names_from_blanked(blanked, public_only=False):
    """De-quoted import names in already-blanked text.

    The caller blanks comments/strings first (both suites read HEAD
    or on-disk text once and reuse the blanked form), so this is the
    pure extraction step: capture the source spelling of each module
    name, then recover the semantic dotted name with
    `dequote_module_name`. Resolve-leg callers that must also know
    whether a name CAN resolve use `import_name_entries_from_blanked`
    instead of filtering names here."""
    return [
        dequote_module_name(name)
        for name in import_name_sources_from_blanked(blanked, public_only)
    ]


def import_names_from_text(text, public_only=False):
    """Import names in `text`, comments/strings blanked first."""
    return import_names_from_blanked(
        blank_lean_comments_and_strings(text), public_only=public_only
    )


def import_name_sources_from_blanked(blanked, public_only=False):
    """Raw source spellings of the import names in blanked text.

    The capture is what the parser consumed, guillemets and all --
    the de-quoted name alone cannot say whether a dot joined two
    components or sat INSIDE one quoted component, and the resolve
    flag depends on that difference."""
    pattern = PUBLIC_IMPORT_RE if public_only else IMPORT_RE
    return pattern.findall(blanked)


def quoted_component_has_dot(source):
    """Whether a QUOTED component of the source spelling contains a dot.

    STACKS-H18, the component-structural resolve predicate. The
    pinned binary resolves a module reference component-by-component
    into a path; a quoted component's content is verbatim, so
    ``«Init.Data.List»`` is ONE component named ``Init.Data.List``
    and is looked up as the literal path element
    ``Init.Data.List.olean`` -- it fails even though ``Init/Data/List``
    exists (probed on the pinned v4.35.0 binary: ``import
    Init.Data.List`` rc=0; ``import «Init.Data.List»`` rc=1 ``unknown
    module prefix 'Init.Data.List'`` / ``No directory 'Init.Data.List'
    or file 'Init.Data.List.olean' in the search path entries``;
    ``import Init.«Data.List»`` rc=1 ``...Init/Data.List.olean ...
    does not exist``). The de-quoted NAME is therefore not enough to
    decide resolvability: ``StacksCore.Foo`` resolves spelled plain
    and never resolves spelled ``«StacksCore.Foo»``. Dots that join
    components (outside any ``«»``) are not flagged, so H15's
    de-quote decision survives: ``«StacksCore».«Foo».Bar`` stays
    resolvable. An unterminated ``«`` (invalid Lean, red in any
    build) is treated as quoted to end of capture -- flagged, so it
    is visible-and-red here rather than resolving-then-failing in a
    build; a NUL (H16 multiline glue) inside the quotes is flagged
    through the same dot check, and already matched no module.

    Reporting is NOT this predicate's job: the suites' extracted
    names stay the de-quoted dotted names (each suite's boundary leg
    pins them); only the resolve legs consume this flag, so the
    never-resolvable spelling can never read as a resolving own
    import (root resolve leg) or as a resolved own-module reference
    (whole-tree leg) when a matching path happens to exist."""
    i = source.find("«")
    while i != -1:
        end = source.find("»", i + 1)
        content = source[i + 1:end] if end != -1 else source[i + 1:]
        if "." in content:
            return True
        if end == -1:
            break
        i = source.find("«", end + 1)
    return False


# The whitespace class a module name cannot hold. Deliberately the
# SAME class the name grammar's plain run excludes (``_COMPONENT``'s
# ``[^.\s»«]+``), so the two readings coincide: whitespace enters a
# captured name only from inside a ``«…»`` component. NUL is NOT
# matched -- ``\s`` excludes it and H16's multiline glue is a separate
# class with its own route through `is_own_module`.
_WHITESPACE_RE = re.compile(r"\s")


def name_contains_whitespace(name):
    """Whether a de-quoted extracted name contains whitespace.

    STACKS-H19, the sibling of `quoted_component_has_dot`. A legal
    module name contains no whitespace: the pinned binary resolves a
    reference component-by-component into a path and takes a quoted
    component's content verbatim, so ``«Init Data»`` is ONE component
    looked up as the literal path element ``Init Data`` and fails
    whatever follows it (probed on the pinned v4.35.0 binary: ``import
    Init`` rc=0; ``import «Init Data»`` rc=1 ``unknown module prefix
    'Init Data'`` / ``No directory 'Init Data' or file 'Init Data.olean'
    in the search path entries``; ``import «Init Data».List`` rc=1 the
    same -- the ``.List`` continuation does not rescue the literal
    ``Init Data`` element; ``import Init.«Data List»`` rc=1 ``object
    file '.../Init/Data List.olean' of module Init.«Data List» does not
    exist``; ``import «Init».Data.List`` rc=0). No package can name a
    module with a space in a component -- this repo tracks none: ``git
    ls-files | grep -cE '[[:space:]]'`` = 0 at this pin -- so the
    predicate is a NAME-level fact (it needs no source spelling, and
    the own filter below only ever sees the name), while remaining
    equivalent to "some quoted component of the source held
    whitespace" because a plain run stops at whitespace and
    `dequote_module_name` removes only guillemets.

    Two consequences, both pinned in each suite's
    ``test_space_glued_own_root_names_never_resolve``: `is_own_module`
    admits such a name (``«Stacks Core»`` / ``«StacksCore Foo»`` squash
    onto the own roots ``StacksCore`` / ``StacksCore*`` once
    non-identifier characters are dropped, and no external package
    could carry the name either), and `never_resolves_as_spelled`
    flags it -- so a space-glued name is visible-and-red in the resolve
    legs instead of skipped as an external import. ``StacksCoreFoo``
    (no whitespace, a legal external name) stays external."""
    return _WHITESPACE_RE.search(name) is not None


def never_resolves_as_spelled(name, source):
    """Whether this spelling can resolve to nothing, own or external.

    The conjunction the resolve legs consume: dots inside a quoted
    component (STACKS-H18, `quoted_component_has_dot`) and whitespace
    anywhere in the de-quoted name (STACKS-H19,
    `name_contains_whitespace`) each fold a piece of the name into a
    literal path element -- ``Init.Data.List``, ``Init Data`` -- that
    exists in no search path. ``import_name_entries_from_blanked``
    reports the negation as ``resolvable``; the suites still fail the
    name against the tracked set too, so a plain dangling name stays
    caught by the path test alone."""
    return quoted_component_has_dot(source) or name_contains_whitespace(name)


def import_name_entries_from_blanked(blanked, public_only=False):
    """``(name, resolvable)`` pairs for already-blanked text.

    ``name`` is exactly what `import_names_from_blanked` reports
    (the de-quoted dotted name); ``resolvable`` is False when the
    spelling can name no module at all -- dots inside a quoted
    component (STACKS-H18) or whitespace in the name (STACKS-H19) --
    see `never_resolves_as_spelled`. This is the resolve-side surface
    of STACKS-H18/H19; the name surface is unchanged."""
    entries = []
    for source in import_name_sources_from_blanked(blanked, public_only):
        name = dequote_module_name(source)
        entries.append((name, not never_resolves_as_spelled(name, source)))
    return entries


def import_name_entries_from_text(text, public_only=False):
    """``(name, resolvable)`` pairs in `text`, blanking first."""
    return import_name_entries_from_blanked(
        blank_lean_comments_and_strings(text), public_only=public_only
    )


def is_own_module(name):
    """Whether an imported module name belongs to this repo.

    The three own roots are `Stacks` (the main root,
    `Stacks.lean`), `StacksCore` and `StacksFrontier`, plus any
    module under them (`Stacks.*`, `StacksCore.*`,
    `StacksFrontier.*`). The bare `Stacks` root was missing from the
    root suite's own-module filter before, so a root importing
    `Stacks` (or a dangling `Stacks.DoesNotExist`) was skipped as if
    external and passed green; the whole-tree scan previously baked
    the same root set into its regex alternation instead, which is
    what let the two definitions drift. The dotted-prefix form (not
    a bare string prefix) keeps an external name sharing the prefix
    letters (`StacksCoreFoo`) out of the own set.

    STACKS-H16 glue: a multiline quoted identifier is blanked with
    its newlines replaced by NUL so its content cannot start a line,
    and `import «StacksCore\n.Foo»` must stay captured-and-red (the
    H16 law: red, never invisible) -- its de-quoted name
    `StacksCore\x00.Foo` shares no dotted prefix with the root, so
    ownness is decided by the head before the first NUL as well. A
    NUL-containing name matches no tracked module either way, so the
    resolve leg fails it; an external NUL name (`Init\x00.Foo`)
    stays out of the own set.

    STACKS-H19 (space-glued names): a name containing whitespace
    CANNOT name an external package either, so it is admitted to the
    own set instead of being skipped. The measured class is the direct
    sibling of H18's dotted one: `import «Stacks Core».Foo` de-quotes
    to `Stacks Core.Foo` and `import «StacksCore Foo».Bar` to
    `StacksCore Foo.Bar` -- the dotted-prefix match below fails on the
    space, so pre-H19 both were filtered out as external and the
    whole-tree resolve leg never saw them, although both are red in
    every build (`«Stacks Core»` names a literal `Stacks Core` path
    element the repo has no directory for, and no package's module tree
    has one: `git ls-files | grep -cE '[[:space:]]'` = 0 here; probed --
    `import «Init Data»` rc=1, `import Init.«Data List»` rc=1, `import
    «Init».Data.List` rc=0). Drop the non-identifier characters and
    both first components spell an own root or its extension
    (`Stacks Core` -> `StacksCore`, `StacksCore Foo` -> `StacksCoreFoo`),
    which is the intent the spelling betrays; and since a legal module
    name contains no whitespace at all, the rule is applied to ANY
    whitespace-containing extracted name -- own-and-flagged, never
    skipped. This does not widen the prefix-sharing residue H15/H17
    pinned: a name WITHOUT whitespace keeps the dotted-prefix test, so
    `StacksCoreFoo` and `Mathlib.…` stay external, and a name with
    whitespace matches no tracked path (`test_all_own_imports_resolve`
    is green over all 62,977 HEAD `.lean` blobs at this pin, i.e. no
    real file carries one)."""
    if name_contains_whitespace(name):
        return True
    if (
        name in ("Stacks", "StacksCore", "StacksFrontier")
        or name.startswith(("Stacks.", "StacksCore.", "StacksFrontier."))
    ):
        return True
    if "\x00" not in name:
        return False
    head = name.split("\x00", 1)[0]
    return (
        head in ("Stacks", "StacksCore", "StacksFrontier")
        or head.startswith(("Stacks.", "StacksCore.", "StacksFrontier."))
    )
