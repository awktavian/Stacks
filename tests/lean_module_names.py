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

STACKS-H20 closes the third sibling of that chain, the COMMAND-SHAPE
residue H18's dotted and H19's space-glued classes left open, in two
distinct leaks. (1) OVERCAPTURE: the name grammar's plain run swallows
trailing non-identifier characters, so ``import StacksCore,Foo`` and
``import StacksCore(Foo)`` extract ``StacksCore,Foo``/``StacksCore(Foo)``
as the name -- `is_own_module` rejects it (the comma breaks the
dotted-prefix match) and `never_resolves_as_spelled` does not flag it,
so both resolve legs SKIP the line as external while the pinned binary
rejects it in every build (probed: ``import Init,Data`` rc=1
``unexpected token ','; expected command``; ``import Init(Data)`` rc=1
unexpected token ``'('``; the capture itself was measured -- entries
``[('StacksCore,Foo', True)]``, ``is_own_module`` False). (2) JUNK
FOLLOWING A CLEAN NAME: ``import StacksCore"x"`` extracts the clean own
name ``StacksCore`` after string blanking, which the resolve
simulation counted as a resolving root import -- but the line is rc=1
``unexpected token; expected command``, the worst direction: green
here, red in every build. The cure mirrors H19's plumbing exactly:
`name_contains_junk` (a name holding a character no legal module name
can -- ASCII punctuation beyond ``_``/``'``, or a component starting
with ``'``/a digit, probed by ``import 'foo`` and ``import Init.2``,
both rc=1 ``expected identifier``; whitespace, NUL and non-ASCII keep
their H19/H16/unicode-permissive routes) feeds BOTH `is_own_module`
and `never_resolves_as_spelled`, and `command_shape_holds_junk`
scans the ORIGINAL text at each match end (the blanker preserves
offsets) -- after a name the parser allows end-of-line, a comment, or
another ``import`` command and nothing else (probed rc=0: ``import
Init--c``, ``import Init/-c-/``, ``import Init /-- doc -/``, same-line
restart ``import Init.Data.List import Init``; probed rc=1: ``import
Init"x"``, ``import Init 'x'``, ``import Init«X»``, ``import Init
Data``, ``import Init.``, ``import Init;``, ``import Init-x``).
Reporting stays H15's decision -- the scan still NAMES
``StacksCore,Foo`` and still names ``StacksCore`` for the string form
(red, never invisible) -- and only the resolve/validity verdict moves,
as in H18 and H19.

STACKS-H21 closes the fourth sibling the H20 walk explicitly left
open: the SAME-LINE RESTART residue. ``import A import B`` is TWO
valid commands (probed on the pinned v4.35.0 binary: ``import Init
import Init.Prelude`` rc=0, the chained ``import Init import
Init.Prelude import Init.Data.AC`` rc=0, and the wrapped ``import
Init import`` + newline + ``Init.Prelude`` rc=0), but every pattern
above is line-anchored, so a dangling or junk-bearing OWN name on the
restarted command was invisible to both scans -- measured pre-fix:
``import_name_entries_from_text('import StacksCore import
Stacks.Nope') == [('StacksCore', True)]``, while the same file fails
every build the moment B dangles (probed ``import Init import
Init.Nope`` rc=1). The cure widens the ENTRIES surface only:
``import_name_entries_from_blanked`` now chains from the restart token
`_command_shape_scan` already recognises, parsing each following
command with `_RESTART_RE` (the same keyword-and-name grammar,
unanchored; a bare ``import`` token stays the only restart the walk
allows -- ``import Init public import Init.Prelude`` probes rc=1
"cannot use `public import` without `module`") so EVERY command's
name enters with its own `never_resolves_as_spelled` flag and its own
trailing-shape verdict. Malformed restarts name nothing and are not
fabricated into entries: a bare keyword in the name slot probes rc=1
("unexpected token 'public'; expected identifier", likewise for
``import``/``private``/``module``), and the chain bails there without
consuming the position, so a line-started command after a wrapped
broken restart keeps its line-head reading. The default path (no
``original``) keeps the pinned pre-H20 behaviour verbatim -- the
restart position comes from the shape walk, so no walk, no chain. The
names surfaces (`import_names_from_blanked`,
`import_name_sources_from_blanked`) and every coverage decision stay
line-anchored -- H15's reporting, and H18/H19/H20's rule that only the
resolve verdict moves. Both suites' H17 agreement corpus carries the
restart spellings; the two scans now agree on them by BOTH flagging,
not by both keeping the second name invisible.

STACKS-H22 closes the coverage side of that residue, the class H21's
chain key deliberately left standing: behind the bare `module` header
every root carries, `import A public import B` is TWO commands and
the second is a REAL public re-export (probed on the pinned v4.35.0
binary: with the header `import Init public import Init.Prelude` rc=0;
without it rc=1 "cannot use `public import` without `module`" -- which
is why H21 fenced its chain to the bare `import` token and why the
header-blind shape predicate keeps flagging the FIRST name junk
there; both fences stand). `test_every_tracked_tier_module_is_reexported`
and `test_no_duplicate_reexports` membership-checked the line-anchored
PUBLIC pattern, so a module whose ONLY re-export sat on such a restart
scored zero coverage while every build propagated it, and a doubled
one escaped the duplicate leg. The cure gives the PUBLIC pattern its
own chain: `import_public_reexports_from_blanked` walks a line
remainder from any line-head import command under a `module` gate
(the header must START a line before the head command), counting
`public import` restarts and traversing bare/meta/`public meta`
restarts without counting them (probed rc=0: the `public -> public`
chain, `meta` interposed before a public restart, a wrapped restart
name; rc=1 so never an arm: a `private` restart after a name, a
glued keyword token); the first restart token must begin on the same
physical line, and a keyword name-slot bails without consuming --
H21's malformed-restart rule, applied to coverage. Reporting stays
H15's decision: the names API and every entries decision are
untouched, and the coverage-vs-names surfaces now knowingly differ
on this one synthetic spelling -- the toolchain suite's whole-tree
`test_reexport_surfaces_agree_on_tracked_tree` pins the divergence
inert on tracked content (0 lines carrying two import tokens over
all 62,977 HEAD blobs at this pin, measured by this lane in one
`git cat-file --batch` pass).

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
# choice the old `(\S+)` capture made. STACKS-H20 keeps the capture
# (reporting is H15's decision: the scan still says the line names
# `StacksCore,Foo`) and moves only the verdict: `name_contains_junk`
# flags such a name never-resolvable and own, and
# `command_shape_holds_junk` rejects junk that follows an otherwise
# clean name on its line (the string, char, guillemet and bare-word
# forms the blanker hides). See the module docstring for the
# pinned-binary probes.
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


def name_contains_junk(name):
    """Whether a de-quoted extracted name holds a character no legal
    module name can.

    STACKS-H20, the name-level sibling of H18's `quoted_component_has_dot`
    and H19's `name_contains_whitespace`, consuming the grammar's
    overcapture. The pinned v4.35.0 header parser builds a name from
    plain components (maximal runs of identifier characters: letters,
    digits, ``_``, ``'``, with ``'`` and digits excluded at a component
    START) joined by ``.``, or quoted components taken verbatim; and the
    resolution machinery then looks each component up as a path element.
    A DE-QUOTED name that holds any ASCII punctuation beyond ``_``/``'``
    -- a comma, a paren, a semicolon, a hyphen -- therefore came from
    either an overcaptured plain run (``import StacksCore,Foo`` names
    ``StacksCore,Foo``; the binary reports ``unexpected token ',';
    expected command``, rc=1, probed with ``import Init,Data`` and
    ``import Init(Data)``) or a quoted component holding it (``import
    «Init,Data»`` -- same class as H18's dotted and H19's
    whitespace-carrying literal path elements, which no search path
    contains). Likewise a component starting with ``'`` or a digit is
    no identifier (probed: ``import 'foo`` and ``import Init.2`` both
    rc=1 ``expected identifier``). Such a name is red in every build,
    can name no external package, and betrays its intent once
    non-identifier characters are dropped (``StacksCore,Foo`` ->
    ``StacksCoreFoo``) -- so, exactly as H19's rule, it feeds BOTH
    resolve surfaces: `never_resolves_as_spelled` flags it and
    `is_own_module` admits it, turning the measured
    ``[('StacksCore,Foo', True)]`` / skipped-as-external into
    visible-and-red.

    Deliberately NOT junk, each with its own pinned route: whitespace
    (H19's rule, checked first), NUL (H16's multiline glue -- pinned
    resolvable-True entry forms like ``StacksCore\\x00Foo`` must not
    change meaning), non-ASCII (the parser's identifier class is
    unicode-permissive; ``𝕜`` is a legal component character), and a
    mid-component ``'`` (prime: ``import Init'`` legally names
    ``Init'``, pinned by the H17 corpus boundary leg)."""
    at_start = True
    for ch in name:
        if ch == ".":
            at_start = True
            continue
        if at_start and (ch == "'" or "0" <= ch <= "9"):
            return True
        at_start = False
        if ch == "\x00" or ch.isspace() or ord(ch) >= 128:
            continue
        if ch.isalnum() or ch in "_'":
            continue
        return True
    return False


def _command_shape_scan(text, end):
    """``(holds_junk, restart_at)`` for the text following a captured
    import name -- the walker behind `command_shape_holds_junk`, split
    out for STACKS-H21 because the entries loop needs the restart
    POSITION, not just the clean/junk verdict. The walk is structurally
    H20's loop with two changes only: the return shape (a clean
    end-of-line/EOF after skipping spaces and comments returns
    ``(False, None)``, a token-boundary bare ``import`` restart returns
    ``(False, <index of the token>)``, every junk stop returns
    ``(True, None)``, and the junk-ness fed to the resolve verdict is
    unchanged), and the explicit EOF arm on the restart boundary
    documented below.
    """
    i, n = end, len(text)
    while i < n:
        ch = text[i]
        if ch == "\n":
            return False, None
        if ch.isspace():
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                return False, None
            i = j
            continue
        if text.startswith("/-", i):
            depth = 1
            j = i + 2
            while depth > 0:
                k = _NESTED_RE.search(text, j)
                if k is None:
                    return True, None
                depth += 1 if k.group(0) == "/-" else -1
                j = k.end()
            i = j
            continue
        if text.startswith("import", i):
            nxt = text[i + 6] if i + 6 < n else ""
            # `nxt == ""` (EOF right after the keyword) is a token
            # boundary exactly as a newline is -- the pinned binary
            # fails `import Init import` and `import Init import\n`
            # identically ("unexpected end of input; expected
            # identifier"), so the FIRST command terminates cleanly
            # either way. The bare `in "_'"` test alone would say
            # otherwise by accident: `"" in "_'"` is True for the
            # empty string (substring semantics), which H20 never
            # exercised because its loop only reported a bool -- H21
            # consumes the restart position, so the EOF case needs the
            # explicit arm.
            if nxt == "" or not (
                nxt.isalnum() or nxt in "_'" or ord(nxt) >= 128
            ):
                return False, i
        return True, None
    return False, None


def command_shape_holds_junk(text, end):
    """Whether the ORIGINAL text after a captured import name breaks
    the command shape the pinned parser allows.

    STACKS-H20, the position-level leg the resolve surface needs for
    junk the blanker HIDES inside the name: ``import StacksCore"x"``
    de-quotes to the CLEAN own name ``StacksCore`` (the string is
    blanked away before the grammar runs), yet the binary rejects the
    line outright (probed ``import Init"x"`` rc=1 ``unexpected token;
    expected command``). After the module name, the header parser's
    import command terminates on end-of-line only after allowing
    comments, and anything else on that line starts a new command in a
    position where no command keyword is (probed rc=0: ``import
    Init--c``, ``import Init/-c-/``, ``import Init /-- doc -/``, and
    the same-line restart ``import Init.Data.List import Init`` -- two
    valid commands, so a following ``import`` token ENDS the shape
    check cleanly; probed rc=1: ``import Init"x"``, ``import Init
    'x'``, ``import Init«X»``, ``import Init Data`` -- a bare word is
    ``unexpected identifier; expected command``, and a leading-``i``
    word like ``imported`` lexes as one identifier token, not a keyword
    restart, so the token-boundary check below is required, ``import
    Init.`` and ``import Init . Data.List`` -- a name is not continued
    across whitespace or a dangling dot -- ``import Init;`` and
    ``import Init-x``).

    ``text`` is the UNBLANKED source (the blanker preserves offsets, so
    ``end`` -- the match end in blanked coordinates -- indexes the same
    character here) and ``end`` is where the captured name stopped. A
    newline or EOF is the legal termination; spaces/tabs are skipped;
    a ``--`` line comment runs to end-of-line; a ``/- -/`` block
    comment (nesting tracked, the same algorithm as the blanker's,
    ``/--`` doc comments included) is skipped and the scan continues
    -- an UNTERMINATED one returns True, red, never invisible: the
    file does not compile. Any other character before the line ends is
    junk: this name's own-line command shape cannot hold, so the entry
    is flagged unresolvable even though its de-quoted name is clean.
    A second name on the restarted command WAS out of scope here
    through H20 -- the patterns were line-anchored and that was the
    pre-existing line-anchor residue. STACKS-H21 closed that residue
    WITHOUT changing this predicate: `_command_shape_scan` reports the
    restart token this walk already allows, and
    `import_name_entries_from_blanked` chains the line remainder from
    there, so the restarted command's name enters the entries surface
    with its own shape verdict (its own trailing junk flags IT, not
    the first name -- which stays clean at its end, exactly as this
    walk has always returned)."""
    return _command_shape_scan(text, end)[0]


def never_resolves_as_spelled(name, source):
    """Whether this spelling can resolve to nothing, own or external.

    The conjunction the resolve legs consume: dots inside a quoted
    component (STACKS-H18, `quoted_component_has_dot`), whitespace
    anywhere in the de-quoted name (STACKS-H19,
    `name_contains_whitespace`) and ASCII junk the grammar
    overcaptured into the name (STACKS-H20, `name_contains_junk`) each
    fold a piece of the name into a literal path element --
    ``Init.Data.List``, ``Init Data``, ``Init,Data`` -- that exists in
    no search path. ``import_name_entries_from_blanked`` reports the
    negation as ``resolvable`` (and, given the original text, ANDs in
    the command-shape leg, `command_shape_holds_junk`); the suites
    still fail the name against the tracked set too, so a plain
    dangling name stays caught by the path test alone."""
    return (
        quoted_component_has_dot(source)
        or name_contains_whitespace(name)
        or name_contains_junk(name)
    )


# STACKS-H21: the SAME keyword-and-name grammar, UNANCHORED, for the
# command that follows a shape-allowed same-line `import` restart
# (`import A import B` -- probed rc=0 against the pinned v4.35.0
# binary: `import Init import Init.Prelude`; the restarted command is
# real, and H20's shape walk already recognises its opening token).
# No `^[ \t]*` and no visibility prefix: the restart the shape walk
# allows is the bare `import` token (`import A public import B` probes
# rc=1 "cannot use `public import` without `module`", so a `public`
# stop stays H20's junk and never reaches this pattern). The keyword's
# own token-boundary lookahead and the `\s*` into the name are kept
# verbatim so a wrapped restart name is captured exactly like a
# wrapped line-head name (`import Init import` + newline +
# `Init.Prelude` probes rc=0).
_RESTART_RE = re.compile(
    rf"import{_KW_END}\s*(?:all{_KW_END}\s*)?({MODULE_SOURCE})"
)

# A restart whose name slot holds one of these as its first PLAIN
# component names no module: the parser reports "unexpected token
# 'public'; expected identifier" for each (probed `import Init import
# public/module/private Init.Prelude` rc=1; `import` itself as a name
# token, probed by `import Init import` + newline + `import
# Init.Prelude` rc=1). The chain then adds nothing -- a quoted `«import»`
# first component is an identifier token, not the keyword, so only a
# BARE keyword component bails.
_RESTART_KEYWORD_COMPONENTS = frozenset(
    ("import", "public", "private", "meta", "module", "all")
)


def _restart_names_keyword(source):
    """Whether a restart capture begins with a bare keyword component
    (see `_RESTART_KEYWORD_COMPONENTS`) -- the malformed-restart bail."""
    if source.startswith("«"):
        return False
    return source.split(".", 1)[0] in _RESTART_KEYWORD_COMPONENTS


# STACKS-H22 -- the COVERAGE chain, the PUBLIC pattern's own restart
# walk. The pinned header parser gates `public import` on a `module`
# system command: `import Init public import Init.Prelude` probes
# rc=1 "cannot use `public import` without `module`", while the same
# text with `module` on the first line probes rc=0 -- the restarted
# public command is then a REAL re-export (this repo's three roots
# all carry that header). H21 fenced its restart chain to the bare
# `import` token the header-blind shape walk allows; that fence
# stands on the resolve surfaces, and coverage -- which only ever
# reads header-carrying roots -- gets its own walk here.
#
# The gate below is a `module` keyword starting a line BEFORE the
# head command's start (probed `import Init` + newline + `module`:
# rc=1 -- order decides, so `match.start()` is compared, not mere
# existence; `module` inside a comment or string cannot fire the
# search because the caller passes BLANKED text, where those regions
# are spaces).
_MODULE_HEAD_RE = re.compile(r"^[ \t]*module(?=[«\s]|$)", re.MULTILINE)
# One import command at a line head, ANY visibility, with the
# visibility and `meta` slots captured so the caller can tell a
# re-export (bare `public import`, no `meta`) from a command that
# merely starts the traversal (plain/private/meta/`public meta`).
# Mirrors `_KEYWORDS` + `PUBLIC_IMPORT_RE`'s whitespace choices
# exactly: `\s+` between modifier tokens (a wrapped `public` +
# newline + `import` is the same command -- probed rc=0), `\s*` into
# the name, the `all` arm kept verbatim (the anchored head model has
# always counted `public import all` as coverage; the binary rejects
# it in either position -- adjacent invalidity class, 0 occurrences
# at this pin, recorded rather than silently moved).
_COVERAGE_HEAD_RE = re.compile(
    r"^[ \t]*"
    r"(?:(public|private)\s+)?"
    r"(meta\s+)?"
    rf"import{_KW_END}\s*"
    rf"(?:all{_KW_END}\s*)?"
    "(" + MODULE_SOURCE + ")",
    re.MULTILINE,
)
# Same-line restarts recognised by the coverage walk. A restart's
# FIRST token must begin on the same physical line as the previous
# command's name (the walk stops at any newline before it -- a new
# line-head command is read by the outer loop, never chained twice),
# but the restart's own name may wrap (`public import` + newline +
# name and `public` + newline + `import` + name both probe rc=0),
# which is what the `\s+`/`\s*` give.
_PUBLIC_RESTART_RE = re.compile(
    rf"public{_KW_END}\s+import{_KW_END}\s*"
    rf"(?:all{_KW_END}\s*)?({MODULE_SOURCE})"
)
_META_RESTART_RE = re.compile(
    rf"(?:public{_KW_END}\s+)?meta{_KW_END}\s+import{_KW_END}\s*"
    rf"(?:all{_KW_END}\s*)?({MODULE_SOURCE})"
)


def _append_import_entry(entries, source, end, original):
    """Append ``(name, resolvable)`` for one captured import command and
    return the index of a shape-allowed same-line ``import`` restart
    following it, or None.

    Shared by the line-anchored match and every STACKS-H21 restart in
    the chain: the name-level flags are `never_resolves_as_spelled`
    (H18/H19/H20), and when ``original`` is given the command-shape leg
    runs at THIS command's end -- a clean name followed by junk here
    flags this entry, and a clean bare-``import`` restart hands back
    its token position, which is where the chain continues."""
    name = dequote_module_name(source)
    resolvable = not never_resolves_as_spelled(name, source)
    restart = None
    if original is not None:
        junk, restart = _command_shape_scan(original, end)
        if junk:
            resolvable = False
            restart = None
    entries.append((name, resolvable))
    return restart


def import_name_entries_from_blanked(blanked, public_only=False, original=None):
    """``(name, resolvable)`` pairs for already-blanked text.

    ``name`` is exactly what `import_names_from_blanked` reports
    (the de-quoted dotted name); ``resolvable`` is False when the
    spelling can name no module at all -- dots inside a quoted
    component (STACKS-H18) or whitespace in the name (STACKS-H19) --
    see `never_resolves_as_spelled`. STACKS-H20 adds the command-shape
    leg: when ``original`` (the UNBLANKED text the blanker was built
    from) is given, a match whose line continues after the name with
    anything but end-of-line, a comment or another ``import`` command
    is flagged too -- ``original`` may be omitted only where no
    original text exists at hand, and then the behaviour is exactly
    the pre-H20 one; callers holding the source should pass it, and
    the guard is that the blanker preserves offsets
    (``len(original) == len(blanked)``), which both suites' wrappers
    satisfy by construction. STACKS-H21 widens the same surface along
    the restart the shape leg already allows: after a match whose walk
    ended at a bare ``import`` token, the line remainder is scanned
    with `_RESTART_RE` and EVERY restarted command's name enters the
    entries list with its own name-level and shape verdicts (chained --
    `import A import B import C` yields A, B and C; probed rc=0), so a
    dangling or junk-bearing OWN name on a restarted command can no
    longer hide in the line-anchor residue (`import StacksCore import
    Stacks.Nope` previously yielded only ``[('StacksCore', True)]``).
    A malformed restart -- keyword in the name slot, dangling, or no
    matchable name -- ends the chain WITHOUT fabricating an entry and
    without consuming the scan position, so a line-started command
    after a wrapped broken restart keeps its line-head reading. The
    chain only runs when ``original`` is given (the restart position
    comes from the shape walk), so the default path stays exactly the
    pre-H20 behaviour. Reporting is H15's decision, untouched: the
    names surfaces (`import_names_from_blanked`,
    `import_name_sources_from_blanked`) stay line-anchored, and only
    the resolve-side entries widened -- the H18/H19/H20 direction.
    ``public_only`` coverage entries do not chain: a bare (non-``public``)
    restart is not a re-export. STACKS-H22 moved the coverage surfaces
    off the names API onto `import_public_reexports_from_blanked`, but
    this decision stands as pinned by H21's legs: ``public_only``
    entries never chain, on any surface."""
    pattern = PUBLIC_IMPORT_RE if public_only else IMPORT_RE
    check_shape = original is not None and len(original) == len(blanked)
    entries = []
    pos = 0
    while True:
        match = pattern.search(blanked, pos)
        if match is None:
            break
        pos = match.end()
        restart = _append_import_entry(
            entries, match.group(1), pos, original if check_shape else None
        )
        if public_only:
            continue
        while restart is not None:
            restart_match = _RESTART_RE.match(blanked, restart)
            if (
                restart_match is None
                or _restart_names_keyword(restart_match.group(1))
            ):
                break
            restart = _append_import_entry(
                entries,
                restart_match.group(1),
                restart_match.end(),
                original,
            )
            pos = max(pos, restart_match.end())
    return entries


def import_name_entries_from_text(text, public_only=False):
    """``(name, resolvable)`` pairs in `text`, blanking first.

    Passes the original text through, so the STACKS-H20 command-shape
    leg is active: a clean own name followed by junk on its line
    (``import StacksCore"x"``) reads unresolvable here."""
    return import_name_entries_from_blanked(
        blank_lean_comments_and_strings(text),
        public_only=public_only,
        original=text,
    )


def _coverage_walk(blanked, i, names):
    """Follow the same-line restart chain from index ``i`` (the end of
    a line-head import command's name in BLANKED text), appending every
    re-exported name to ``names``, and return the final consumed index.

    The arms are exactly the restarts the pinned parser accepts behind
    a `module` header (probed rc=0: ``import Init public import
    Init.Prelude``, ``public -> public`` chained, ``import Init meta
    import Init.Prelude`` -- and through a meta restart onward to a
    public one -- ``import Init public meta import Init.Prelude``;
    probed rc=1 so NOT an arm: a ``private`` restart after a name, a
    second bare word, a glued ``publicimport``/``metax``/``imported``
    token -- those fall through to the stop, as does a guillemet:
    ``«`` can only be the start of an identifier or a quoted name,
    never a command keyword, so a multiline glued identifier (H16's
    NUL) cannot be entered and its import-looking content stays
    invisible to coverage). A counted or traversed restart whose name
    slot holds a bare keyword bails WITHOUT consuming the position --
    the malformed-restart rule H21 pinned for the entries chain: the
    outer loop then re-reads the remainder from the stop point, so a
    line-started command after a broken wrapped restart keeps its
    line-head reading and no name is fabricated.

    Returning the consumed index is what keeps the outer loop honest:
    ``pos = max(head_end, walk_end)`` cannot re-anchor a name the walk
    already counted (the walk only ever counts restarts, which never
    start a physical line), and it cannot skip a line-head command
    either -- the walk stops at the first newline that is not inside a
    consumed restart command, and a wrapped restart's name is never
    itself a line-head ``import`` command."""
    n = len(blanked)
    while True:
        while i < n:
            ch = blanked[i]
            if ch == "\n":
                return i
            if not ch.isspace():
                break
            i += 1
        else:
            return i
        if blanked.startswith("public", i):
            match = _PUBLIC_RESTART_RE.match(blanked, i)
            if match is not None and not _restart_names_keyword(
                match.group(1)
            ):
                names.append(dequote_module_name(match.group(1)))
                i = match.end()
                continue
            match = _META_RESTART_RE.match(blanked, i)
            # `public meta import`: a command, meta-only -- traversed,
            # never counted (the anchored head model never counted it
            # either: PUBLIC_IMPORT_RE requires `import` right after
            # `public`).
            if match is not None and not _restart_names_keyword(
                match.group(1)
            ):
                i = match.end()
                continue
            return i
        if blanked.startswith("meta", i):
            match = _META_RESTART_RE.match(blanked, i)
            if match is not None and not _restart_names_keyword(
                match.group(1)
            ):
                i = match.end()
                continue
            return i
        if blanked.startswith("import", i):
            # A bare restart is a command but NOT a re-export --
            # propagation needs the `public` keyword -- so it is
            # traversed without entering `names` (measured: this is
            # where coverage and the H21 entries chain agree on the
            # bare token and differ only in what they record).
            match = _RESTART_RE.match(blanked, i)
            if match is not None and not _restart_names_keyword(
                match.group(1)
            ):
                i = match.end()
                continue
            return i
        return i


def import_public_reexports_from_blanked(blanked):
    """Public re-export names in already-blanked text, counting
    same-line ``public import`` RESTARTS behind a ``module`` header.

    STACKS-H22, the coverage surface. The names API
    (``import_names_from_blanked`` with ``public_only``) and the
    entries surfaces stay exactly where H15/H21 pinned them --
    line-anchored, header-blind -- and this function is what the
    root suites' coverage legs consume instead: a module re-exported
    ONLY through ``import A public import B`` (behind the bare
    ``module`` header every root carries, where that spelling probes
    rc=0 and B genuinely propagates) is coverage here although the
    anchored pattern never saw it.

    The result is a LIST, multiplicity kept, so
    ``test_no_duplicate_reexports`` sees a doubled re-export through
    a restart as doubled (pre-fix it was single -- the same invisible
    direction). Order: head-anchored names in file order, each
    followed immediately by the restart names of its own line -- on
    every tracked spelling (one command per line) the list is exactly
    what ``import_names_from_blanked(blanked, public_only=True)``
    returns, which is what the whole-tree agreement legs pin.
    Restarts counted are only PUBLIC ones from a command reachable
    from a line head under the ``module`` gate; ``all`` arms mirror
    the anchored head model (``public import all`` stays counted --
    pinned; its invalidity at the binary is the recorded adjacent
    class, not this function's decision to move)."""
    module_match = _MODULE_HEAD_RE.search(blanked)
    module_pos = -1 if module_match is None else module_match.start()
    names = []
    pos = 0
    while True:
        match = _COVERAGE_HEAD_RE.search(blanked, pos)
        if match is None:
            break
        head_end = match.end()
        visibility, meta_mod, source = (
            match.group(1),
            match.group(2),
            match.group(3),
        )
        if visibility == "public" and meta_mod is None:
            names.append(dequote_module_name(source))
        walk_end = head_end
        # A head capture naming a bare keyword (``public import`` +
        # newline + ``public ...``: the name slot reads the next
        # command's keyword) is a dead command -- the walk would be
        # starting past a parse error the anchored findall never
        # crossed, so it is suppressed and exact findall parity is
        # kept on that pathology (H21's keyword-slot bail, applied at
        # the head).
        if (
            module_pos >= 0
            and module_pos < match.start()
            and not _restart_names_keyword(source)
        ):
            walk_end = _coverage_walk(blanked, head_end, names)
        pos = max(head_end, walk_end)
    return names


def import_public_reexports_from_text(text):
    """Public re-export names in `text`, comments/strings blanked first."""
    return import_public_reexports_from_blanked(
        blank_lean_comments_and_strings(text)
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
    real file carries one).

    STACKS-H20 (junk-holding names): the same admission covers a name
    holding ASCII junk -- `name_contains_junk` names the character
    class no legal module name (own OR external) can hold, so
    `StacksCore,Foo` and `Stacks,Core` enter the own set instead of
    being skipped as external the way they were pre-fix, and each
    suite's resolve leg now fails them visibly (the measured defect was
    the whole-tree scan reading ``('StacksCore,Foo', True)`` and the
    own filter rejecting the comma, i.e. skipped). A whitespace-free,
    junk-free name sharing the own-root letters (`StacksCoreFoo`) is a
    legal external name and stays out."""
    if name_contains_whitespace(name) or name_contains_junk(name):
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
