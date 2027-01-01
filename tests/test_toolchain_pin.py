"""Offline toolchain-pin and own-import regression checks.

Run: python3 -m unittest discover -s tests -p "test_toolchain_pin.py" -v
No Lake build, no compiler, no dependency download: three root files
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), optionally the
fetched Mathlib checkout under `.lake/packages/mathlib` (gitignored and
regenerable, so its crosscheck legs run only when present), and one
whole-file scan of tracked `.lean` contents read from HEAD git objects.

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
against the tracked module set. Measured tens of seconds
(`git cat-file --batch` over HEAD blobs of ~63k files);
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
pattern accepts whitespace (including newlines) between tokens.

The same holds for comments and strings: the former `git grep`
fragment scan could not strip Lean comments before extracting
imports, because grep fragments carry no comment/string context --
a block-commented or string-contained `import StacksCore.…` line
counted as a real own import (inflating the count and false-redding
on a commented-out dangling name), while a real import with a
comment between its tokens was invisible to the anchored grep
pattern. The scan now reads whole files and blanks `--` line
comments, nested `/- -/` block/doc comments, string contents, and
char literals (preserving newlines) before extracting.
`test_commented_and_string_own_imports_are_not_scanned` pins that.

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

Why this exists, part 4 (lakefile shadowing): the legs above pin
`lakefile.toml`'s *contents*, but Lake does not always read that file.
In the pinned toolchain's Lake source, `resolveConfigFile`
(`Lake/Load/Package.lean`) resolves an extensionless package config by
trying `lakefile.lean` *first* and only falling back to
`lakefile.toml`; when both are present it merely `logInfo`s
("both present; using lakefile.lean") and uses the `.lean` file.
Adding a single tracked `lakefile.lean` therefore shadows the entire
pinned TOML -- `defaultTargets`, the `[[lean_lib]]` roots, the
`leanOptions` gates, and the direct Mathlib `require` all come from
the shadowing file -- while every leg above still passes green,
because they all read `lakefile.toml` by name. The root-coverage
suite is equally blind: it hardcodes the root *filenames*, so a
shadow lakefile that drops a tier from the build is invisible to it
too. This is the same invisibility class as the out-of-tier orphan
modules: a tracked file that decides what gets built while no guard
reads it. `test_no_shadowing_lakefile_lean` pins the absence of any
root `lakefile.lean` (tracked or on disk, case-insensitively, since
a case-insensitive checkout would resolve `Lakefile.lean` at the
same path Lake probes), so an intentional switch to a Lean lakefile
must update this leg in the same commit, like every other pin here.

The char-literal pattern must also follow Lean's full escape grammar
(`quotedCharCoreFn` in the pinned toolchain): a single quotable escape,
a hex escape (`\\xHH`, exactly two hex digits), or a unicode escape
(`\\uHHHH`, exactly four). The earlier pattern only allowed a
one-character escape, so `'\x41'` and `'A'` were not recognised as
char literals at all and their quotes were treated as identifier
primes, leaving trailing quote state for the rest of the file.
`test_char_literal_hex_and_unicode_escapes_are_blanked` pins the full
grammar in both blankers (here and in `test_root_module_coverage`).

A quoted identifier `«...»` is one identifier token running to the
first `»` (guillemets do not nest; `«` starts an identifier wherever
it appears, verified against the pinned lean binary for `«a"b»`,
`«a/-b»`, a multiline identifier and `«»`). The blanker had no
guillemet state, so a `"` inside `«a"b»` paired with the next real
string opener (counting a string-contained import as real) and a
`/-` inside `«a/-b»` opened a phantom block comment (hiding a real
import). `test_guillemet_quoted_identifiers_are_one_token` pins the
identifier as one verbatim token in both blankers (here and in
`test_root_module_coverage`). A module name may itself be spelled
with guillemets -- `«StacksCore.Foo»`, `«StacksCore».Foo` or
`StacksCore.«Foo»`, all valid Lean naming `StacksCore.Foo` -- and
the pre-fix line pattern required the root letters right after
`import`, so such a name was invisible to the scan;
`test_guillemet_quoted_module_names_are_scanned` pins the
de-quoted extraction in both scans. A multiline `«...»` identifier
is still one token, so its continuation lines are content, not
code: verbatim passthrough let a column-0 `public import
StacksCore.X` line inside one count as a real own import (valid
Lean: a `def «x` / `public import StacksCore.B` / `» : Nat := 1`
triple compiles). Blanking the content instead would hide
multiline quoted module names (also valid Lean), so a multiline
identifier is emitted with newlines replaced by NUL -- content
cannot start a line, the name is still captured, and a NUL name
resolves against no tracked module.
`test_multiline_guillemet_identifiers_are_not_imports` pins that.

STACKS-H17 (this lane): this scan's `OWN_IMPORT_LINE` captured a
root-anchored token whose suffix class excluded `»`, while the root
scan in `test_root_module_coverage` captured a bare `(\\S+)` that
swallowed a trailing `»` plus glued text -- de-quoting then masked
the difference, so the two scans extracted different names for the
same real spelling (measured: `import «StacksCore.Foo».Bar` gave
`StacksCore.Foo` here vs `StacksCore.Foo.Bar` there; `import
StacksCore.«Foo»Bar` and `import «StacksCore».«Foo».Bar` likewise),
and both scans were blind to the no-space keyword forms `import«X»`
and `import all«X»` that the pinned binary accepts. The name
grammar, the comment/string blanker and `_dequote_module_name` --
previously duplicated verbatim between the two suites -- now live
in ONE shared helper, `lean_module_names.py` in this directory,
which both suites import; the own-module decision is the shared
`is_own_module` predicate applied to the extracted (de-quoted)
name, no longer baked into the regex's root alternation.
`test_quoted_module_name_boundary_extracts_lean_names` pins the
unified extraction here, and
`test_quoted_name_extraction_agrees_between_scans` pins that both
suites extract the same own-module names from every spelling in the
H15/H16/H17 corpus -- the invariant whose absence H16 named as the
next target.

STACKS-H19 (this lane): the resolve surface widened once more, in the
same shared helper. STACKS-H18 flagged a name whose source quoted a
component containing dots -- one literal path element, dot included,
`«StacksCore.Foo»` -- as never-resolvable. Its direct sibling was
still invisible: `import «Stacks Core».Foo` and `import «StacksCore
Foo».Bar` de-quote to names holding a space, the dotted-prefix own
match fails on that space, and the whole-tree resolve leg therefore
SKIPPED them as external package imports -- although they are red in
every build, because the pinned parser folds the quoted component into
the literal path element `Stacks Core` / `StacksCore Foo`, which exists
in no package (probed: `import «Init Data»` rc=1 "unknown module prefix
'Init Data'"; `import Init.«Data List»` rc=1 "object file
'.../Init/Data List.olean' ... does not exist"; `import «Init».Data.List`
rc=0). A whitespace-holding component cannot name an external package
either -- `git ls-files | grep -cE '[[:space:]]'` = 0 at this pin -- so
ANY whitespace-containing extracted name now enters the own set and
carries the not-resolvable flag; `test_space_glued_own_root_names_never_resolve`
pins it here and in the root suite, and the agreement corpus now
compares these names where it previously compared nothing. Extraction
and reporting are unchanged; NUL (H16's multiline glue) is not
whitespace and keeps its own head-test route.

STACKS-H20 (this lane): the third sibling closed in the same helper --
the COMMAND-SHAPE residue. The name grammar's plain run overcaptures
non-identifier junk (`import StacksCore,Foo` captures the WHOLE token
`StacksCore,Foo`), and such a name matches neither `Stacks.`/`StacksCore.`
nor `StacksFrontier.` prefixes, so `is_own_module` said False and the
resolve leg SKIPPED it -- while the pinned binary rejects the line at
the junk token (probed: `import Init,Data` rc=1 "unexpected token ',';
expected command", `import Init(Data)` rc=1, `import Init;` rc=1,
`import Init-x` rc=1 -- the parser consumed only `Init` each time; the
comma/paren/semicolon/hyphen is not an identifier char). The mirror
spelling hides the junk entirely: `import StacksCore"x"` blanks the
string and extracts the CLEAN own name `StacksCore`, which the resolve
leg counted as a resolved own import -- but the same line is rc=1
("unexpected token; expected command"), as are `import Init Data` /
`import Init«X»` / `import Init 'x'` (a name must be followed by
end-of-line, a comment, or the start of a new `import` command --
`import Init.Data.List import Init` rc=0). So `name_contains_junk`
(now feeding `is_own_module` and `never_resolves_as_spelled`, the H19
plumbing for a name that can name no module in any package) flags the
overcaptured spellings, and `command_shape_holds_junk` (consumed by
`import_name_entries_from_blanked` when the caller supplies the
original text) flags a clean own name followed by junk on its line.
Reporting keeps H15's decision (the overcapture and the de-quoted name
are what the scan says the import names); only the resolve verdict
moved, and the agreement corpus carries the junk spellings so the two
scans cannot again agree by both skipping them.
`test_command_shape_junk_never_resolves` pins all of it here and in the
root suite.
"""

import json
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_module_names as _lmn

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
    "Cli": "c09cb1e4f1e6e1c231a1175a12b681b075054a1b",
    "LeanSearchClient": "c61286b7b63cbfd563b28e11e81d0a18233a044a",
    "Qq": "b0256621cb88178e9ad932a53633077b3029e621",
    "aesop": "7d11bfa88558f8d3d90afdf6bd877ed70001498d",
    "batteries": "6d971e7e6b3f7d0a501c5418815aa9022edd3499",
    "importGraph": "b8cc5dd0a36233b88a6ed5a7dbf1207d09338c60",
    "mathlib": "1b1ccf4b088b32fa3f23f2de1127433254a81e1e",
    "plausible": "129d1ba9a16bc0660f46c79e9fb041ef5d5d80de",
    "proofwidgets": "16259c0d07d61ee37d999d05b5cf96338b8daa11",
}
# The toolchain, pinned absolutely (not just relative to the manifest
# `Cli` inputRev): a coordinated bump of `lean-toolchain` and that
# inputRev passed every always-run leg before this. An intentional
# toolchain bump updates this line in the same commit.
PINNED_TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2"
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
        "inputRev": "v4.36.0-rc2",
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
        "inputRev": "1b1ccf4b088b32fa3f23f2de1127433254a81e1e",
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
            "rev": "1b1ccf4b088b32fa3f23f2de1127433254a81e1e",
        }
    ],
    "lean_lib": [
        {"name": "StacksCore", "roots": ["StacksCore"]},
        # f40db90f8 (#24/#25) added the two Finite leaf modules as extra
        # lean_lib roots so the default build elaborates them.
        {
            "name": "StacksFrontier",
            "roots": [
                "StacksFrontier",
                "StacksFrontier.Finite.VertexLinkWinding",
                "StacksFrontier.Finite.CharacterAverage",
            ],
        },
        {"name": "Stacks", "roots": ["Stacks"]},
    ],
}
# Whitespace between tokens is `\s+`, not `[ \t]+`, in the modifier
# slots: the formatter wraps long module names onto the next line
# (`public import\n  StacksFrontier.…`; 1,822 such lines at the
# current pin, every one an own-module import). A same-line-only
# pattern silently skipped every one of them.
# STACKS-H17: the name grammar moved to the shared
# `lean_module_names.IMPORT_RE` -- the same pattern
# `test_root_module_coverage.IMPORT` now uses, which is the point of
# the consolidation (H16 measured the two scans naming different
# modules for one spelling). Consequences pinned by the legs below:
# the bare `Stacks` root and the two tier roots remain the own set,
# but the decision moved from the regex's root alternation to the
# shared `is_own_module` predicate applied to the de-quoted capture,
# so `import StacksCoreFoo` is extracted whole and filtered out
# (it was previously dropped by a `(?!\w)` name boundary), and
# `import«X»` / `import all«X»` -- real imports in the pinned
# v4.35.0 binary that the old `import\s+` made invisible to this
# scan -- are now captured. The quoted-component rules (`»` closes
# the name unless `.` continues it; a plain run stops at a
# guillemet) are what this pattern's old `»`-excluding suffix
# approximated, now exactly and in one copy.
OWN_IMPORT_LINE = _lmn.IMPORT_RE
# Generous cap: the whole-file scan over ~63k tracked files is measured
# in tens of seconds; this only bounds a hung git.
SCAN_TIMEOUT_S = 600
GREP_TIMEOUT_S = SCAN_TIMEOUT_S  # historical name; the scan no longer greps

# STACKS-H17: the blanker, the de-quoter and the name grammar moved to
# the shared `lean_module_names` module -- both suites imported here, so
# the whole-tree scan and the root-coverage scan cannot again name
# different modules for one spelling (H16 measured four such spellings;
# see the helper module docstring for the pinned-parser model and each
# lexer-state decision). Aliased so the legs below keep exercising the
# exact surface they always did; `test_char_literal_hex_and_unicode_
# escapes_are_blanked` and the guillemet legs assert on this shared
# blanker directly.
_blackout = _lmn._blackout
_blank_lean_comments_and_strings = _lmn.blank_lean_comments_and_strings
_dequote_module_name = _lmn.dequote_module_name


def own_import_names_from_text(text):
    """Own-module import names in `text`, comments/strings blanked.

    STACKS-H17: the own-module decision is the shared `is_own_module`
    predicate applied to the de-quoted capture, not a root alternation
    baked into the regex -- the exact filter `test_root_module_coverage`
    applies to its own extraction, which is what makes the two scans
    provably agree (pinned by
    `test_quoted_name_extraction_agrees_between_scans`)."""
    return [
        name
        for name in _lmn.import_names_from_blanked(
            _blank_lean_comments_and_strings(text)
        )
        if _lmn.is_own_module(name)
    ]


def own_import_entries_from_text(text):
    """Own-module imports in `text` as `(name, resolvable)` pairs.

    STACKS-H18 component-structural resolve leg: the de-quoted NAME
    is exactly what `own_import_names_from_text` reports (H15's
    de-quote decision is kept), but a name whose SOURCE spelled a
    component as `«...»` with dots inside it is flagged not
    resolvable -- the pinned binary treats that quoted component as
    ONE literal path element, so `import «Init.Data.List»` fails
    "unknown module prefix 'Init.Data.List'" even though
    `Init/Data/List` exists (measured: rc=0 unquoted, rc=1 quoted).
    STACKS-H19 widens both sides of that surface: a name holding
    whitespace is flagged not resolvable for the same literal-path
    reason (`import «Init Data»` rc=1, `import Init.«Data List»` rc=1
    "object file '.../Init/Data List.olean' ... does not exist"), and
    it now counts as OWN, because a whitespace-holding component names
    no package's module either -- pre-H19 the own filter dropped
    `Stacks Core.Foo` on the space and the whole-tree resolve leg
    skipped a spelling that is red in every build.
    The whole-tree resolve leg below counts a flagged name as
    unresolved whether or not a matching tracked path exists.
    STACKS-H20 widens the flag once more and hands the resolve
    surface the ORIGINAL text: a junk-holding name (`StacksCore,Foo`)
    is flagged by the shared `name_contains_junk`, and a clean own
    name followed by junk on its line (`import StacksCore"x"`) is
    flagged by the shared `command_shape_holds_junk` -- the pinned
    binary rejects every such line, so the scan must not count it as
    a resolving own import. Reporting (the extracted names, and the
    coverage surfaces built from them) is unchanged."""
    return [
        (name, resolvable)
        for name, resolvable in _lmn.import_name_entries_from_blanked(
            _blank_lean_comments_and_strings(text), original=text
        )
        if _lmn.is_own_module(name)
    ]


# STACKS-H20 (perf memo, per STACKS-H19's RESULT recommendation): the
# whole-tree resolve leg and the three resolution legs used to each
# run their own `git ls-tree -r -z HEAD` and re-parse its 63k entries
# -- measured at this pin, 42 legs in 112.9s dominated by the git
# work. One scan per HEAD sha, keyed on `git rev-parse HEAD` (already
# the value every leg reads: all four read `HEAD` in the same
# interpreter run, so the key pins the memo to exactly the commit the
# legs simulate against); the correctness legs stay byte-identical,
# only the git work is shared.
_HEAD_SCAN = {}


def _head_blob_scan():
    """`{"modules": set, "blobs": [(sha, path), ...]}` from ONE
    `git ls-tree -r -z HEAD`, memoized per HEAD sha.

    Entries are `<mode> blob <sha>\\t<path>`; keep the `.lean` blobs
    (`git ls-tree` takes no `*.lean` pathspec that matches nested
    paths, so filter here). `modules` is the same set
    `tracked_modules_from_head` has always returned — every `.lean`
    blob path minus its extension, plus the three root modules — and
    `blobs` is exactly the list `test_all_own_imports_resolve` builds
    for its `git cat-file --batch` pass. Consumed by both (and the
    H18/H19/H20 resolve-simulation legs through the helper below), so
    the class reads the tree once."""
    rev = subprocess.run(
        ["git", "-C", str(ROOT), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=True, timeout=SCAN_TIMEOUT_S,
    ).stdout.strip()
    scan = _HEAD_SCAN.get(rev)
    if scan is not None:
        return scan
    listing = subprocess.run(
        ["git", "-C", str(ROOT), "ls-tree", "-r", "-z", "HEAD"],
        capture_output=True, text=True, check=True,
        timeout=SCAN_TIMEOUT_S,
    ).stdout
    blobs = []
    modules = set()
    for entry in listing.split("\0"):
        if not entry:
            continue
        meta, _, path = entry.partition("\t")
        if not path.endswith(".lean"):
            continue
        blobs.append((meta.split()[-1], path))
        modules.add(path[:-5].replace("/", "."))
    modules.update(("Stacks", "StacksCore", "StacksFrontier"))
    scan = {"modules": modules, "blobs": blobs}
    _HEAD_SCAN[rev] = scan
    return scan


def tracked_modules_from_head():
    """The set of module names this repo's HEAD tracks (every `.lean`
    blob path minus its extension, plus the three root modules).

    Shared by the three resolution legs in `OwnImportResolutionTest`
    (STACKS-H18's dotted-component leg, STACKS-H19's space-glued leg
    and STACKS-H20's command-shape leg) so all three simulate
    resolution against exactly the set
    `test_all_own_imports_resolve` builds over the whole tree — and,
    since STACKS-H20's memo, against literally the same object the
    whole-tree leg got from the one shared `ls-tree` pass."""
    return _head_blob_scan()["modules"]


# STACKS-H23 (per STACKS-H22 recommendation 3, merge option): the
# resolve leg `test_all_own_imports_resolve` and the agreement leg
# `test_reexport_surfaces_agree_on_tracked_tree` each read EVERY
# tracked `.lean` blob through their own `git cat-file --batch`
# process -- H22's second full pass grew the toolchain suite to 25/25
# in 197.3s at load ~48 (this lane measured the two passes at
# 213.8s + 194.0s = 407.8s combined over 62,977 blobs at load ~80).
# All their work is pure scans over the same blob bytes, so they now
# share ONE merged blob loop computing all three surfaces per blob;
# the table is memoized per HEAD sha on the same key and with the same
# discipline as `_HEAD_SCAN`. The merge changes no verdict: the
# per-blob computations are verbatim the two old loops (this lane
# pinned the old two-pass table and the merged one-pass table
# BYTE-IDENTICAL at 6f81a926f: sha256 ce5cba2118511bbac7d356919b9cd
# 09b66df56e709984833a8bafd6a7f9b32f4, unresolved [] / triple-quote
# [] / coverage_diffs [] / entries_diffs [] / checked == blob_count
# == 62,977), and `test_merged_scan_flags_planted_restarts_in_scratch
# _tree` pins the merged loop RED on a planted restart so the merge
# cannot silently lose the detection either old leg had.
_HEAD_BLOB_RESULTS = {}


def _surface_scan(repo, blobs, modules):
    """ONE `git cat-file --batch` pass over `blobs` of `repo`,
    computing every import surface both whole-tree legs need.

    Per blob (binary reads, the pattern STACKS-H21 established after
    its text-mode pipe deadlock): decode once, blank once, run the
    H21 entries chain once and the H22 coverage walk once, and derive
    BOTH legs' tables from that single visit:

    * `unresolved_own` -- own-module names that never resolve as
      spelled (H18 dotted, H19 whitespace, H20 junk/shape) or name no
      tracked module, the resolve leg's red set, computed with the
      leg's own filter order (`is_own_module` first, then the
      resolvability/trackness test);
    * `triple_quote_files` -- the H20 `\"\"\"` drift census in blob
      order;
    * `coverage_diffs` / `entries_diffs` -- the agreement leg's
      divergences (coverage chain vs anchored `public_only` names,
      entries chain vs anchored names), recorded with the same
      first-three-names slices so failure messages stay identical to
      the old legs';
    * `checked` / `blob_count` -- the pass refuses to no-op: the
      agreement leg asserts they are equal and the blob set is real.

    Repo-parameterized so the scratch fixture leg can run the merged
    loop over a planted tree without touching HEAD; the HEAD call site
    is `_head_blob_results` below."""
    unresolved_own = set()
    triple_quote_files = []
    coverage_diffs = []
    entries_diffs = []
    checked = 0
    proc = subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    )
    try:
        for sha, path in blobs:
            assert proc.stdin is not None and proc.stdout is not None
            proc.stdin.write((sha + "\n").encode())
            proc.stdin.flush()
            header = proc.stdout.readline().decode().split()
            if len(header) < 3:
                raise AssertionError(
                    f"git cat-file --batch gave no blob for {sha}: {header}"
                )
            size = int(header[2])
            data = proc.stdout.read(size)
            proc.stdout.read(1)  # trailing LF after the blob
            text = data.decode("utf-8", errors="replace")
            if '"""' in text:
                triple_quote_files.append(path)
            blank = _lmn.blank_lean_comments_and_strings(text)
            entries = _lmn.import_name_entries_from_blanked(
                blank, original=text
            )
            # STACKS-H18: a never-resolvable spelling (dots inside a
            # quoted component) counts as unresolved even when the
            # de-quoted name matches a tracked path -- the build would
            # fail on it anyway.
            # STACKS-H19: so does a spelling whose name holds
            # whitespace (`import «Stacks Core».Foo` -> `Stacks
            # Core.Foo`), and such a name now enters the own set
            # instead of being skipped as an external package import --
            # a literal path element with a space exists in no
            # package's module tree.
            # STACKS-H20: and so does an overcaptured junk name
            # (`import StacksCore,Foo` -- the binary rejects the line
            # at the comma) and a clean own name whose line carries
            # junk after it (`import StacksCore"x"` -- the string
            # blanked, the line still rc=1). The whole-tree scan reads
            # every HEAD blob through this entries surface, so both
            # classes fail wherever they are present (0 at this pin --
            # measured over 393,000 import matches; re-pinned green by
            # `test_all_own_imports_resolve` below and RED-proven by
            # `test_merged_scan_flags_planted_restarts_in_scratch_tree`).
            for name, resolvable in entries:
                if _lmn.is_own_module(name) and (
                    not resolvable or name not in modules
                ):
                    unresolved_own.add(name)
            coverage_new = _lmn.import_public_reexports_from_blanked(blank)
            coverage_anchored = _lmn.import_names_from_blanked(
                blank, public_only=True
            )
            if coverage_new != coverage_anchored:
                coverage_diffs.append(
                    (path, coverage_anchored[:3], coverage_new[:3])
                )
            entries_names = [name for name, _ in entries]
            anchored_names = _lmn.import_names_from_blanked(blank)
            if entries_names != anchored_names:
                entries_diffs.append(
                    (path, anchored_names[:3], entries_names[:3])
                )
            checked += 1
    finally:
        if proc.stdin is not None:
            proc.stdin.close()
        if proc.stdout is not None:
            proc.stdout.close()
        proc.wait(timeout=SCAN_TIMEOUT_S)
    return {
        "unresolved_own": unresolved_own,
        "triple_quote_files": triple_quote_files,
        "coverage_diffs": coverage_diffs,
        "entries_diffs": entries_diffs,
        "checked": checked,
        "blob_count": len(blobs),
    }


def _head_blob_results():
    """The merged whole-tree scan table for HEAD, memoized per HEAD
    sha -- same key (`git rev-parse HEAD`, the value every leg reads)
    and same discipline as `_HEAD_SCAN`, so the merged pass runs once
    per interpreter run and both whole-tree legs (and this leg) share
    it."""
    rev = subprocess.run(
        ["git", "-C", str(ROOT), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=True, timeout=SCAN_TIMEOUT_S,
    ).stdout.strip()
    hit = _HEAD_BLOB_RESULTS.get(rev)
    if hit is not None:
        return hit
    scan = _head_blob_scan()
    results = _surface_scan(ROOT, scan["blobs"], scan["modules"])
    _HEAD_BLOB_RESULTS[rev] = results
    return results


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

    def test_no_shadowing_lakefile_lean(self):
        """No root `lakefile.lean` may exist, tracked or on disk.

        Lake's `resolveConfigFile` (`Lake/Load/Package.lean` in the
        pinned toolchain) resolves an extensionless package config by
        trying `lakefile.lean` first and only falling back to
        `lakefile.toml`; when both are present it only `logInfo`s
        "both present; using lakefile.lean" and uses the `.lean`
        file. A single added `lakefile.lean` therefore shadows the
        whole pinned TOML -- `defaultTargets`, the `[[lean_lib]]`
        roots, the `leanOptions` gates, and the direct Mathlib
        `require` all come from the shadowing file -- while
        `test_lakefile_structure_is_pinned_literally` and
        `test_lakefile_mathlib_rev_matches_manifest` still pass,
        because they read `lakefile.toml` by name, and the
        root-coverage suite still passes, because it hardcodes the
        root filenames rather than the file that builds them. The
        match is case-insensitive: on a case-insensitive checkout
        `Lakefile.lean` resolves at the same path Lake probes, and
        `git ls-files` pathspecs are case-sensitive, so a
        case-only variant would dodge an exact-name check. An
        intentional switch to a Lean lakefile updates this leg in
        the same commit, like every other pin in this file."""
        tracked = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "-z"],
            capture_output=True, text=True, check=True,
        ).stdout.split("\0")
        shadow_tracked = [
            path for path in tracked
            if "/" not in path and path.lower() == "lakefile.lean"
        ]
        self.assertEqual(
            shadow_tracked, [],
            "tracked root lakefile.lean shadows the pinned "
            f"lakefile.toml in Lake's config resolution: {shadow_tracked}",
        )
        on_disk = [
            entry.name for entry in ROOT.iterdir()
            if entry.name.lower() == "lakefile.lean"
        ]
        self.assertEqual(
            on_disk, [],
            "on-disk root lakefile.lean shadows the pinned "
            f"lakefile.toml in Lake's config resolution: {on_disk}",
        )
        self.assertTrue(
            (ROOT / "lakefile.toml").is_file(),
            "the pinned lakefile.toml is missing; Lake would fall "
            "back to searching for a supported config extension",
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
    def test_a_merged_scan_legs_share_one_blob_pass(self):
        """STACKS-H23 (STACKS-H22 REC 3, merge option): the whole-tree
        resolve leg and the surfaces-agreement leg read EVERY tracked
        `.lean` blob, and H22 left them as TWO full `git cat-file
        --batch` passes -- the toolchain suite grew 24/24 -> 25/25 and
        197.3s at load ~48 for the second one. All the legs involved
        are pure scans over the same blob bytes, so the sound merge is
        ONE blob loop computing all three surfaces per blob (entries /
        coverage / names); merging changes no verdict -- the lane
        pinned the old-vs-new result tables byte-identical at
        6f81a926f, and
        `test_merged_scan_flags_planted_restarts_in_scratch_tree`
        shows the merged loop still goes red on a planted restart.

        This leg pins the merge as a PROCESS fact: the two whole-tree
        scan legs must spawn AT MOST ONE `cat-file --batch` between
        them (one memoized merged scan serving both), never two.
        Pre-cure this leg is RED at 6f81a926f: the two legs spawned
        TWO passes and it fails `2 not less than or equal to 1`.

        REC 3's alternative -- moving the agreement leg behind a cheap
        restart-line census gate -- was REJECTED from evidence at this
        pin, not from taste: the gate's own grep `^[[:space:]]*import.*
        import` matches 17 tracked lines (all English prose inside
        comments, re-measured at 6f81a926f; the unanchored superset
        matches 90), so the blob pass would run anyway -- and no
        raw-line grep is SOUND as the gate: `import A public` + newline
        + `import B` diverges the coverage surfaces through the wrapped
        restart the walk chains (`_PUBLIC_RESTART_RE` in
        `lean_module_names.py`), a command hidden behind a line-leading
        block comment (`/- c -/ import A import B`) is invisible to any
        line-anchored pattern yet real to the blanked scan, and both
        forms carry NO physical line with two `import` tokens that the
        anchored grep catches. Proving inertness without reading blobs
        would require blanking them -- the expensive half of the pass
        the gate was meant to skip. The merged pass keeps the pin
        unconditional at one pass's cost."""
        passes = []
        real_popen = subprocess.Popen

        def spy(*args, **kwargs):
            cmd = args[0] if args else kwargs.get("argv")
            if isinstance(cmd, (list, tuple)) and "cat-file" in cmd:
                passes.append(list(cmd))
            return real_popen(*args, **kwargs)

        try:
            subprocess.Popen = spy
            self.test_all_own_imports_resolve()
            self.test_reexport_surfaces_agree_on_tracked_tree()
        finally:
            subprocess.Popen = real_popen
        self.assertLessEqual(
            len(passes), 1,
            f"the two whole-tree scan legs spawned {len(passes)} "
            "cat-file --batch passes; the merged scan must serve both "
            "from a single blob loop (H22 REC 3 merge)",
        )
        merged = _head_blob_results()
        self.assertEqual(
            merged["blob_count"], len(_head_blob_scan()["blobs"]),
            "the merged scan table does not cover the HEAD blob set "
            "the legs claim to share",
        )
        self.assertEqual(
            sorted(merged),
            [
                "blob_count",
                "checked",
                "coverage_diffs",
                "entries_diffs",
                "triple_quote_files",
                "unresolved_own",
            ],
            "the merged scan table lost one of the three surfaces",
        )
        self.assertGreater(
            merged["blob_count"], 1000,
            "blob scan degenerated -- the merged pass would be a "
            "silent no-op over an empty tree",
        )

    def test_all_own_imports_resolve(self):
        """Every own-module import in every tracked `.lean` file names
        a tracked module; a dangling name fails only in a full build
        without this scan. Whole files are read from HEAD blob objects
        (sparse-safe, like the former `git grep HEAD` leg) and
        comments/strings are blanked before extraction, so neither a
        commented-out nor a string-contained dangling name is counted,
        and a real import separated from its module name by a comment
        is not skipped. The former grep-fragment scan could do
        neither: its fragments carry no comment/string context, so
        stripping them was unsound, and its anchored pattern missed
        comment-between-token forms entirely."""
        # STACKS-H20 memo (per STACKS-H19's recommendation): one
        # shared `git ls-tree -r -z HEAD` per HEAD sha yields both the
        # blob list this leg pipes into `git cat-file --batch` and the
        # module set it resolves against -- same parse, same `.lean`
        # filter, same three root modules added (see `_head_blob_scan`);
        # the resolve legs consume the same object via
        # `tracked_modules_from_head`. Only the git work is shared, the
        # correctness behaviour is byte-identical.
        # STACKS-H23 (per STACKS-H22 recommendation 3, merge option):
        # the blob PASS itself is now shared too -- this leg and
        # `test_reexport_surfaces_agree_on_tracked_tree` consume one
        # merged cat-file scan (`_head_blob_results`, memoized per HEAD
        # like `_HEAD_SCAN`), so the whole module pays for ONE full-tree
        # blob pass instead of H22's two. The table values are verbatim
        # the old loop's (pinned byte-identical at 6f81a926f; see
        # `_surface_scan`), and `test_a_merged_scan_legs_share_one_blob_pass`
        # keeps the pass-count pinned in-suite.
        results = _head_blob_results()
        unresolved = results["unresolved_own"]
        triple_quote_files = results["triple_quote_files"]
        self.assertEqual(
            unresolved, set(),
            f"own-module imports with no tracked file: {sorted(unresolved)[:20]}"
            + (f" (+{len(unresolved) - 20} more)" if len(unresolved) > 20 else ""),
        )
        # Drift leg: `"""` is not a string form in the pinned
        # toolchain -- measured 2026-12-06 against the pinned `lean`
        # binary: `def s := """hello"""` fails with "unexpected
        # token; expected command", so three adjacent quotes are
        # empty-string + string + empty-string pairs, which the
        # blanker's quote-pair scan already consumes with no state
        # leak onto later lines. The blanker therefore needs no
        # `"""` lexer state. If a future toolchain introduces
        # triple-quoted strings (or a vendored file uses them), a
        # lone quote inside one would let the pair-scan leak
        # identifier content onto import-anchored lines, so this
        # leg fails and forces the lexer decision in the same
        # commit -- the pin is the friction.
        self.assertEqual(
            triple_quote_files, [],
            "tracked .lean files contain `\"\"\"`; the pinned toolchain "
            "rejects triple-quoted strings, so verify the blanker's "
            f"quote-pair state before allowing these: {triple_quote_files[:10]}",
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
            # STACKS-H17: asserted through `own_import_names_from_text`
            # -- the capture is now the generic shared grammar, so the
            # own-module filter is part of the extraction, and an
            # external wrapped name (Mathlib) must vanish exactly as
            # the old root-anchored pattern dropped it.
            names = own_import_names_from_text("\n" + snippet + "\n")
            if expected is None:
                self.assertNotIn(
                    "Mathlib.AlgebraicGeometry.Noetherian", names, snippet
                )
                continue
            self.assertIn(
                expected, names, f"scan pattern missed wrapped import: {snippet!r}"
            )

    def test_commented_and_string_own_imports_are_not_scanned(self):
        """A dangling own-module name inside a Lean comment or a string
        literal must not count as an import, and a real import must
        still count when its tokens are separated by a comment or its
        line carries a trailing comment. Before the comment-stripping
        scan, the `git grep` fragment scan counted a block-commented
        (or string-contained) `import StacksCore.DoesNotExist` line as
        a real own import -- a false red that trains authors to ignore
        this leg, and a count inflated by imports Lean never parses --
        while a real import with a comment between `import` and its
        module name (or a trailing `--` comment on a wrapped import)
        was invisible to the grep fragment pattern entirely, so a
        dangling name there passed green and failed only in a build.
        The scan therefore reads whole files (via `git cat-file`) and
        blanks comments and string/char contents before extracting."""
        samples = {
            # Block-commented dangling import: must NOT be extracted.
            "public import StacksCore.A\n/-\npublic import StacksCore.B\n-/\n"
            "public import StacksCore.C": ["StacksCore.A", "StacksCore.C"],
            # Nested block comment (Lean block comments nest).
            "/- outer /- inner -/ public import StacksCore.B -/\n"
            "public import StacksCore.C": ["StacksCore.C"],
            # Doc comment is a block comment.
            "/-- public import StacksCore.B -/\npublic import StacksCore.C": (
                ["StacksCore.C"]
            ),
            # Line-commented dangling import: must NOT be extracted.
            "-- public import StacksCore.B\npublic import StacksCore.C": (
                ["StacksCore.C"]
            ),
            # Import line inside a (multiline) string literal: not real.
            'def s := "hello\npublic import StacksCore.B\n"\n'
            "public import StacksCore.C": ["StacksCore.C"],
            # A real import carrying trailing comments still counts.
            "public import StacksCore.A -- see note\n"
            "public import StacksCore.C /- note -/": (
                ["StacksCore.A", "StacksCore.C"]
            ),
            # A comment between tokens does not hide a real import.
            "public /- note -/ import StacksCore.A": ["StacksCore.A"],
            "public import /- note -/ StacksCore.A": ["StacksCore.A"],
            "public import -- note\n  StacksCore.A": ["StacksCore.A"],
            # A comment opener inside a string is not a comment, so
            # the real import after it still counts.
            'def s := "-- not a comment /- neither"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # A quote inside a comment does not open a string.
            '/- a " quote -/\npublic import StacksCore.A': ["StacksCore.A"],
            # A char literal containing a quote does not open a string.
            "def c := '\"'\npublic import StacksCore.A": ["StacksCore.A"],
        }
        for snippet, expected in samples.items():
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan miscounted commented/string import: {snippet!r}",
            )

    def test_char_literal_hex_and_unicode_escapes_are_blanked(self):
        """Char literals with multi-character escapes are blanked.

        Lean's char-literal grammar (`quotedCharCoreFn` in the pinned
        toolchain, `Lean/Parser/Basic.lean`) allows a single quotable
        escape (`\\\\`, `\\"`, `\\'`, `\\r`, `\\n`, `\\t`), a hex escape
        `\\xHH` (exactly two hex digits), or a unicode escape
        `\\uHHHH` (exactly four hex digits). The pre-fix char pattern
        `'(?:\\\\.|[^'\\\\])'` only allowed a one-character escape, so
        `'\x41'`, `'\u0041'` and `'\u2665'` (all valid Lean, verified
        against the pinned `lean` binary) were not recognised as char
        literals at all: the blanker left their text in place and their
        quotes were treated as identifier primes. That violates the
        blanker's contract (every char literal blanked) and leaves
        trailing quote state for the rest of the file, so a later quote
        can be misread. The pattern now accepts the full escape grammar
        (with a single-character fallback for robustness), and a
        multi-character-escape char is blanked like any other."""
        for char_lit in ("'\\x41'", "'\\u0041'", "'\\u2665'", "'\\x22'", "'\\x27'"):
            blanked = _blank_lean_comments_and_strings(
                f"def c := {char_lit}\n"
            )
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
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan miscounted hex/unicode char import: {snippet!r}",
            )

    def test_guillemet_quoted_identifiers_are_one_token(self):
        """A quoted identifier `«...»` is one identifier token, not
        comment/string content, and passes through the blanker
        verbatim.

        In the pinned toolchain a guillemet identifier lexes as one
        token running to the first `»` (verified against the pinned
        `lean` binary: `«a"b»`, `«a/-b»`, `«a--b»`, `«a'b»`, `«a b»`,
        a multiline `«a\\nb»` and even `«»` all compile; guillemets
        do not nest, so `«a«b»` is one identifier, and `foo«bar»`
        lexes as `foo` followed by `«bar»` -- `«` starts an identifier
        wherever it appears). The pre-fix blanker had no guillemet
        state, so a `"` inside `«a"b»` opened a string that paired
        with the next real string opener (counting a string-contained
        `public import StacksCore.B` as a real own import), and a
        `/-` inside `«a/-b»` opened a phantom block comment that
        blanked a real `public import StacksCore.A` on the next line
        (counting nothing) -- one false positive and one false
        negative out of the same missing lexer state. The blanker
        now consumes `«...»` as one identifier token (to the first
        `»`, inclusive) and emits it verbatim, like any other code;
        an unterminated `«` (invalid Lean, so absent from tracked
        files) falls back to a one-character advance, like an
        unterminated string."""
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
                _blank_lean_comments_and_strings(snippet), snippet,
                f"guillemet identifier not passed through verbatim: {snippet!r}",
            )
        # A multiline identifier is one token too -- its content is
        # glued onto one logical line (newlines -> NUL) so no
        # line-anchored pattern can fire inside it, per
        # `test_multiline_guillemet_identifiers_are_not_imports`.
        self.assertEqual(
            _blank_lean_comments_and_strings('def «a\nb» : Nat := 1\n'),
            'def «a\x00b» : Nat := 1\n',
            "multiline guillemet identifier not glued to one line",
        )
        samples = {
            # The `"` inside the identifier must not pair with the
            # next real string opener, so the string-contained
            # import B stays inside the string and is not counted.
            'def «a"b» : Nat := 1\ndef s := "\npublic import StacksCore.B\n"\n'
            "public import StacksCore.A": ["StacksCore.A"],
            # The `/-` inside the identifier must not open a block
            # comment, so the real import after it still counts.
            "def «a/-b» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"]
            ),
            # The `--` inside the identifier must not blank the rest
            # of its line (nor hide the import after it).
            "def «a--b» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"]
            ),
            # A multiline identifier does not hide the import after
            # it, and a real string after it is still blanked.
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
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan miscounted guillemet identifier import: {snippet!r}",
            )

    def test_guillemet_quoted_module_names_are_scanned(self):
        """A module name spelled with guillemets is still an own
        import of the module it names.

        `import «StacksCore.Foo»`, `import «StacksCore».Foo` and
        `import StacksCore.«Foo»` are all valid Lean naming the
        module `StacksCore.Foo` (verified against the pinned `lean`
        binary: each reports `unknown module prefix 'StacksCore.
        Foo'` / `'StacksCore'`, not a parse error). The pre-fix
        line pattern required the root letters immediately after
        `import`, so every one of these was invisible to the scan
        -- a dangling `import «StacksCore.DoesNotExist»` passed
        green and failed only in a full build, the same
        invisibility class as the `import all`, wrapped and bare-
        `Stacks` forms above. STACKS-H17: the scan is now the shared
        grammar in `lean_module_names` (one module-name pattern both
        suites import, modelling the pinned parser's `moduleIdent`:
        a quoted component runs to the first `»`, only a `.` may
        continue a name after `»`, and the capture is de-quoted to
        recover the semantic dotted name). The old H15 shape -- root
        letters with an optional `«` before and `»` after -- is
        replaced, not kept alongside, so the boundary spellings the
        two scans used to disagree on (`«StacksCore.Foo»X`,
        `StacksCore.«Foo»Bar`) extract identically here and in the
        root suite."""
        samples = {
            "import «StacksCore.Foo»": ["StacksCore.Foo"],
            "import «StacksCore».Foo": ["StacksCore.Foo"],
            "import StacksCore.«Foo»": ["StacksCore.Foo"],
            "public import «StacksFrontier.Bar»": ["StacksFrontier.Bar"],
            "import all «Stacks.DoesNotExist»": ["Stacks.DoesNotExist"],
            "public import all «StacksFrontier.Bar»": ["StacksFrontier.Bar"],
            "import\n  «StacksCore.Wrapped»": ["StacksCore.Wrapped"],
            # A longer external name sharing the prefix, even
            # quoted, is not an own module.
            "import «StacksCoreFoo»": [],
            "import «Mathlib.AlgebraicGeometry.Noetherian»": [],
        }
        for snippet, expected in samples.items():
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan miscounted guillemet module name: {snippet!r}",
            )

    def test_multiline_guillemet_identifiers_are_not_imports(self):
        """A multiline quoted identifier's continuation lines are
        identifier content, not imports, and must not be extracted.

        In the pinned toolchain a quoted identifier may span lines
        (verified against the pinned `lean` binary: `def «x\\npublic
        import StacksCore.B\\n» : Nat := 1` compiles clean -- one
        identifier whose content happens to read like an import).
        The pre-fix blanker emitted the identifier verbatim, so the
        continuation line `public import StacksCore.B` (at column 0,
        or indented -- the pattern allows leading whitespace) matched
        the line-anchored import pattern and counted as a real own
        import, inflating the count and false-redding on a name Lean
        never imports. Blanking the whole identifier is not an
        option either: guillemet-quoted module names
        (`import «StacksCore.Foo»`, pinned above) depend on verbatim
        capture, and a module name may itself span lines in valid
        Lean (`import «StacksCore.\\nFoo»` reports `unknown module
        prefix 'StacksCore.\\nFoo'`, not a parse error) -- blanking
        would make such a name invisible and weaken the gate. The
        blanker therefore emits a multiline identifier with its
        newlines replaced by NUL (a non-whitespace, non-word char),
        so the content stays on one logical line (no line anchor
        can fire inside it) while a multiline module name is still
        captured as one token whose de-quoted name contains NUL and
        therefore resolves against no tracked module -- red, as
        before, never green."""
        samples = {
            # The import-like continuation line at column 0 inside
            # a multiline identifier: must NOT be extracted.
            "def «x\npublic import StacksCore.B\n» : Nat := 1\n"
            "public import StacksCore.A": ["StacksCore.A"],
            # An indented continuation line counts for the same
            # reason (the pattern allows leading whitespace).
            "def «x\n  public import StacksCore.B\n» : Nat := 1\n"
            "public import StacksCore.A": ["StacksCore.A"],
            # A multiline identifier does not hide the import
            # after it.
            "def «a\nb» : Nat := 1\npublic import StacksCore.A": (
                ["StacksCore.A"]
            ),
            # A multiline module name is still captured (as one
            # token with a NUL where the newline was), so it stays
            # red against the tracked module set instead of going
            # invisible.
            "import «StacksCore.\nFoo»": ["StacksCore.\x00Foo"],
            "import «StacksCore\n.Foo»": ["StacksCore\x00.Foo"],
            "import StacksCore.«Foo\nBar»": ["StacksCore.Foo\x00Bar"],
        }
        for snippet, expected in samples.items():
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan miscounted multiline guillemet: {snippet!r}",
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
        all. STACKS-H17: the capture is the whole shared-grammar
        name and the own decision is the shared `is_own_module`
        predicate (dotted-prefix form), replacing the old regex's
        root alternation plus name boundary -- same verdict for
        every sample here, one grammar for both suites."""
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
            names = own_import_names_from_text("\n" + snippet + "\n")
            self.assertIn(
                expected, names,
                f"scan pattern missed bare Stacks import: {snippet!r}",
            )
            self.assertNotIn(
                "Stacks", names if expected != "Stacks" else [],
                f"scan pattern truncated a tier name to `Stacks`: {snippet!r}",
            )
        for snippet in (
            "import StacksCoreFoo",
            "import StacksFrontierFoo.Bar",
            "import StacksFoo.Bar",
            "import Mathlib.AlgebraicGeometry.Noetherian",
        ):
            names = own_import_names_from_text("\n" + snippet + "\n")
            self.assertEqual(
                names, [],
                f"scan pattern captured a non-own import as own: {snippet!r}",
            )

    # Measured against the pinned v4.35.0 binary (Lean/Elab/
    # ParseImportsFast.lean `moduleIdent`): a quoted component runs
    # to the first `»`, a plain component stops at a dot, whitespace
    # or a guillemet, and only a `.` continues the name after `»`;
    # `import«X»` / `import all«X»` parse (keywordCore matches the
    # keyword text then skips whitespace -- no boundary check), while
    # `importall` / `importfoo` are single identifier tokens.
    H17_CORPUS = (
        "public import «StacksCore.Foo»X",
        "import «StacksCore.Foo».Bar",
        "import StacksCore.«Foo»Bar",
        "public import «StacksCore».«Foo».Bar",
        "import «StacksCore».FooBar",
        "import «StacksCore.Foo»",
        "import StacksCore.«Foo»",
        "import StacksCore.«Foo.Bar»",
        'import «StacksCore.Foo',
        "import «StacksCore».Foo",
        "public import «StacksCore.Foo»",
        "import all «Stacks.DoesNotExist»",
        "import «StacksCoreFoo»",
        "import «Mathlib.AlgebraicGeometry.Noetherian»",
        "import«StacksCore.Missing»",
        "public import«StacksCore.Foo»",
        "import all«StacksCore.Missing»",
        "importall StacksCore.Foo",
        "import StacksCore«X»",
        "import StacksCore.Foo.",
        "import «Stacks Core».Foo",
        # STACKS-H19: the space-glued class, both measured spellings,
        # now visible-and-flagged in both scans (pre-H19 `import
        # «Stacks Core».Foo` agreed only by BOTH skipping it).
        "import «StacksCore Foo».Bar",
        "import StacksCore.«Foo Bar»",
        "import «StacksCore.\nFoo»",
        "import «StacksCore\n.Foo»",
        "import StacksCore.«Foo\nBar»",
        "def «x\npublic import StacksCore.B\n» : Nat := 1\n"
        "public import StacksCore.A",
        "public import StacksCore.A -- see note\n"
        "public import StacksCore.C /- note -/",
        "import\n  «StacksCore.Wrapped»",
        "/-\npublic import StacksCore.B\n-/\n"
        "public import «StacksCore.C»X",
        # STACKS-H20: the command-shape residue, both classes. Pre-
        # H20 the junk-NAMED spellings agreed only by BOTH skipping
        # them (is_own_module False), and 'StacksCore"x"' agreed on a
        # CLEAN own import the pinned binary rejects -- agreement by
        # invisibility again, so the corpus carries the junk
        # spellings and the flags must match.
        "import StacksCore,Foo",
        "import StacksCore(Foo)",
        'import StacksCore"x"',
        "import StacksCore Data",
        "import «Stacks,Core»",
        "import StacksCore -- note",
        "import StacksCore /- note -/ import StacksFrontier",
        # STACKS-H21: the same-line restart residue, now closed -- the
        # restarted command's name enters BOTH scans' entries surface,
        # so the agreement below holds on the FLAGGED names (pre-H21
        # these agreed only by both keeping B line-invisible).
        "import StacksCore import Stacks.Nope",
        "import StacksCore import StacksCore,Foo",
        'import StacksCore import StacksFrontier"x"',
        "import StacksCore import «StacksCore.Foo»",
        "import StacksCore import\nStacks.Nope",
        "import StacksCore import import Stacks.Nope",
        "import StacksCore import StacksFrontier import Stacks.Nope",
        # STACKS-H22: the coverage chain moved ONLY the coverage
        # surface -- on these public-restart spellings the NAMES and
        # ENTRIES surfaces stay exactly as H21 left them (anchored,
        # header-blind), which the agreement below pins; the coverage
        # difference on the same spellings is pinned in the root
        # suite, and inertness on tracked content by the whole-tree
        # leg.
        "module\nimport StacksCore public import Stacks.Nope",
        "import StacksCore public import Stacks.Nope",
        "module\npublic import StacksCore public import Stacks.Nope",
        "module\nimport StacksCore meta import StacksCore "
        "public import Stacks.Nope",
    )

    def test_quoted_module_name_boundary_extracts_lean_names(self):
        """The scan extracts the name the parser consumed: `»` closes
        a quoted component unless `.` continues it, a plain component
        stops at a guillemet, and the no-space keyword forms count.

        STACKS-H17. Pre-fix this pattern's root-anchored capture
        stopped its suffix at `»`, so `import «StacksCore.Foo».Bar`
        and `import «StacksCore».«Foo».Bar` extracted the truncated
        `StacksCore.Foo` -- a dangling full name passed this scan
        green when the truncated prefix was tracked, the same
        invisibility class the wrapped and `all` legs above closed.
        The `(\\S+)` residue on the other side (`StacksCore.FooX`) and
        the keyword-boundary forms are pinned against the shared
        grammar in `lean_module_names.py`; `importall StacksCore.Foo`
        (one identifier token, unknown command -- verified against
        the pinned binary) must extract nothing."""
        samples = {
            "public import «StacksCore.Foo»X": ["StacksCore.Foo"],
            "import «StacksCore.Foo».Bar": ["StacksCore.Foo.Bar"],
            "import StacksCore.«Foo»Bar": ["StacksCore.Foo"],
            "import «StacksCore».«Foo».Bar": ["StacksCore.Foo.Bar"],
            "public import «StacksCore.Foo».Bar": ["StacksCore.Foo.Bar"],
            "import«StacksCore.Missing»": ["StacksCore.Missing"],
            "public import«StacksCore.Foo»": ["StacksCore.Foo"],
            "import all«StacksCore.Missing»": ["StacksCore.Missing"],
            "importall StacksCore.Foo": [],
            "import StacksCore«X»": ["StacksCore"],
            "import StacksCore.Foo.": ["StacksCore.Foo"],
            # STACKS-H19 reverses this sample. A quoted component may
            # hold spaces (content is raw to the first `»`) and the
            # name keeps them, but such a name is NOT a legal name of
            # an external package: the pinned parser folds `«Stacks
            # Core»` into ONE literal path element `Stacks Core`, which
            # exists in no package's module tree (probed: `import
            # «Init Data»` rc=1, `import Init.«Data List»` rc=1 "object
            # file '.../Init/Data List.olean' ... does not exist"), and
            # the name squashes onto an own root. It is therefore own,
            # visible and flagged -- unlike `import StacksCoreFoo`, a
            # legal external name the scan still skips. See
            # `test_space_glued_own_root_names_never_resolve`.
            "import «Stacks Core».Foo": ["Stacks Core.Foo"],
            "import «StacksCore Foo».Bar": ["StacksCore Foo.Bar"],
            # no whitespace, legal external shape: still skipped
            "import «StacksCoreFoo»": [],
        }
        for snippet, expected in samples.items():
            names = own_import_names_from_text(snippet)
            self.assertEqual(
                names, expected,
                f"own-import scan misnamed quoted module name: {snippet!r}",
            )

    def test_quoted_component_dots_never_resolve(self):
        """H15's string-model residue closed (STACKS-H18): a dotted
        name whose SOURCE quoted the component is reported identically
        but flagged never-resolvable, and the whole-tree resolve leg
        counts it as unresolved even when the de-quoted name matches a
        tracked file.

        Ground truth, re-probed against the pinned v4.35.0 binary on
        this seat: `import Init.Data.List` compiles CLEAN (rc=0 -- the
        dots are name joiners), `import «Init.Data.List»` fails with
        "unknown module prefix 'Init.Data.List'" (rc=1 -- ONE literal
        path element, although `Init/Data/List` exists), and
        `import Init.«Data.List»` fails with
        ".../Init/Data.List.olean ... does not exist" (rc=1 -- the
        component `Data.List` is looked up literally, dot included).
        Reporting keeps H15's de-quote decision: the scan still NAMES
        `StacksCore.Foo` for `import «StacksCore.Foo»` (see the
        boundary leg above, unchanged); only the resolve flag moves."""
        samples = {
            "import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import StacksCore.«Foo»": [("StacksCore.Foo", True)],
            "import StacksCore.«Foo.Bar»": [("StacksCore.Foo.Bar", False)],
            "import «StacksCore.Foo».Bar": [("StacksCore.Foo.Bar", False)],
            "import «StacksCore».«Foo».Bar": [("StacksCore.Foo.Bar", True)],
            "public import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            # The H16 NUL forms already matched no tracked module;
            # the dots inside the quote now additionally mark them
            # never-resolvable (both are red, neither invisible).
            "import «StacksCore.\nFoo»": [("StacksCore.\x00Foo", False)],
            # Unterminated quoted component (invalid Lean, red in any
            # build): captured so it stays visible, flagged so it is
            # never counted as resolvable.
            'import «StacksCore.Foo': [("StacksCore.Foo", False)],
            # Reporting is unchanged -- the name is still what the
            # import names, only resolution moves.
            "import StacksCore.Foo": [("StacksCore.Foo", True)],
            # External names are filtered out before resolution.
            "import «Mathlib.AlgebraicGeometry.Noetherian»": [],
            "import Mathlib.Data.List": [],
        }
        for snippet, expected in samples.items():
            entries = own_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"own-import scan misflagged quoted-component dots: {snippet!r}",
            )
        # Against the real tracked set: a quoted spelling of an
        # EXISTING module passes the old path test and must now be
        # caught -- this is the exact false-green the residue left.
        modules = tracked_modules_from_head()
        dotted = sorted(m for m in modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]
        self.assertIn(name, modules)
        plain = [n for n, r in own_import_entries_from_text(f"import {name}")
                 if not r or n not in modules]
        quoted = [n for n, r in own_import_entries_from_text(f"import «{name}»")
                  if not r or n not in modules]
        self.assertEqual(plain, [], f"plain spelling of tracked {name} flagged unresolved")
        self.assertEqual(quoted, [name], f"quoted spelling of tracked {name} passed resolvable")

    def test_space_glued_own_root_names_never_resolve(self):
        """A quoted component holding whitespace names a literal path
        element no package has: it is own, reported, and never
        resolvable (STACKS-H19, the direct sibling of H18's dotted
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
        name contains no whitespace, so `import «Stacks Core».Foo` and
        `import «StacksCore Foo».Bar` are red in EVERY build -- yet
        pre-H19 `is_own_module` answered False for their de-quoted
        names (the dotted-prefix match fails on the space), so this
        scan's own filter dropped them and the whole-tree resolve leg
        SKIPPED them as external package imports. Measured on the
        helper at HEAD before this change:
        `is_own_module('Stacks Core.Foo') = False`, and the pre-fix
        boundary leg pinned the invisibility outright
        (`own_import_names_from_text('import «Stacks Core».Foo') == []`).

        The cure is the one the shared helper already had machinery
        for: such a name cannot name an external package either -- no
        package's module tree holds a whitespace-holding component
        (measured at this pin: `git ls-files | grep -cE
        '[[:space:]]'` = 0) -- and the repo's own roots show through
        once non-identifier characters are dropped (`Stacks Core` ->
        `StacksCore`, `StacksCore Foo` -> `StacksCoreFoo`, an own root
        as prefix). So ANY whitespace-containing extracted name enters
        the own set and carries the not-resolvable flag, which the
        whole-tree resolve leg above already counts. Extraction and
        reporting are unchanged (H15's de-quoted name, space and all);
        the whitespace-free prefix-sharing names stay external, H18's
        dotted-external class stays skipped, and NUL (H16's glue) is
        not whitespace, so that class keeps its own route."""
        samples = {
            "import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import «StacksCore Foo».Bar": [("StacksCore Foo.Bar", False)],
            "public import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "private import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import all «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            # whitespace anywhere in the name is the class
            "import StacksCore.«Foo Bar»": [("StacksCore.Foo Bar", False)],
            "import «Stacks\tCore»": [("Stacks\tCore", False)],
            # an external-LOOKING whitespace name is flagged too: it
            # resolves nowhere, so it is never silently skipped
            "import «Init Data».List": [("Init Data.List", False)],
            "import «Mathlib Data Structures»": [
                ("Mathlib Data Structures", False)
            ],
            # H18's dotted-external class is untouched -- no
            # whitespace, so the own filter still drops it
            "import «Mathlib.AlgebraicGeometry.Noetherian»": [],
            "import Mathlib.Data.List": [],
            # whitespace-free prefix sharers stay external
            "import StacksCoreFoo": [],
            "import «StacksCoreFoo»": [],
            # unchanged spellings
            "import StacksCore.Foo": [("StacksCore.Foo", True)],
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            # H16's NUL forms: NUL is not whitespace, so the flag the
            # dotted one carries is H18's dot rule
            "import «StacksCore.\nFoo»": [("StacksCore.\x00Foo", False)],
            "import «StacksCore\nFoo»": [("StacksCore\x00Foo", True)],
        }
        for snippet, expected in samples.items():
            entries = own_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"own-import scan misflagged a space-glued name: {snippet!r}",
            )
        for name in ("Stacks Core.Foo", "StacksCore Foo.Bar",
                     "Init Data.List", "Mathlib Data Structures",
                     "StacksCore.Foo Bar"):
            self.assertTrue(
                _lmn.is_own_module(name),
                f"space-glued name skipped as external: {name!r}",
            )
        self.assertFalse(_lmn.is_own_module("StacksCoreFoo"))
        self.assertFalse(_lmn.is_own_module("Mathlib.Data.List"))
        # the squash evidence the class is named for
        self.assertEqual("Stacks Core".replace(" ", ""), "StacksCore")
        self.assertEqual("StacksCore Foo".replace(" ", ""), "StacksCoreFoo")
        # the name-level predicate the helper now exposes
        self.assertTrue(_lmn.name_contains_whitespace("Stacks Core.Foo"))
        self.assertFalse(_lmn.name_contains_whitespace("Stacks\x00Core"))
        self.assertFalse(_lmn.name_contains_whitespace("StacksCore.Foo"))
        # Resolve simulation over the real HEAD tracked set, in the
        # shape `test_quoted_component_dots_never_resolve` uses: the
        # space-glued spelling of an EXISTING dotted module counts
        # unresolved where the plain spelling is clean, and the two
        # measured root-intent spellings are caught at all.
        modules = tracked_modules_from_head()
        dotted = sorted(m for m in modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, r in own_import_entries_from_text(snippet)
                if not r or n not in modules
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
            unresolved("import «StacksCore Foo».Bar"), ["StacksCore Foo.Bar"]
        )
        # No separate whole-tree census is needed for this class: the
        # leg above (`test_all_own_imports_resolve`) now reads every
        # HEAD blob through `own_import_entries_from_text`, so a
        # space-glued name in any tracked file -- own and flagged from
        # H19 on -- fails that leg, and it is green at this pin.

    def test_command_shape_junk_never_resolves(self):
        """The name grammar overcaptures trailing junk, and a clean
        own name followed by junk on its line reads as resolved: both
        are own, reported, and never resolvable (STACKS-H20, the
        third sibling of H18's dotted and H19's space-glued classes).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (same instrument as H18/H19, no builds): `import Init`
        rc=0; `import Init,Data` rc=1 "unexpected token ','; expected
        command"; `import Init(Data)` rc=1 the same for '(';
        `import Init;` rc=1 and `import Init-x` rc=1 (the comma,
        paren, semicolon and hyphen are not identifier characters --
        the parser consumed only `Init` and rejected the rest of the
        line); `import Init"x"` rc=1 "unexpected token; expected
        command" (the string is a token, not a comment); `import Init
        'x'` rc=1; `import Init«X»` rc=1 "unexpected identifier;
        expected command"; `import Init Data` rc=1 the same; while
        `import Init--c`, `import Init/-c-/`, `import Init /-- doc -/`
        and the same-line restart `import Init.Data.List import Init`
        are all rc=0 -- a name may be followed by end-of-line, a
        (nested) comment, or the start of another `import` command,
        and by nothing else. Pre-fix the helper's plain run
        (`[^.\\s»«]+`) swallowed the junk into the NAME
        (`import StacksCore,Foo` -> `StacksCore,Foo`), the dotted-
        prefix own match failed on the junk character, so both scans
        SKIPPED the spelling -- measured pre-fix:
        `import_name_entries_from_blanked` gave ('StacksCore,Foo',
        True) with `is_own_module` False. The mirror spelling is
        worse: `import StacksCore"x"` blanks the string, extracts the
        CLEAN own name `StacksCore`, and the resolve leg counted a
        line the binary rejects as a resolved own import.

        The cure keeps H15's reporting decision (the extracted name is
        what the scan says an import names -- the overcapture keeps
        its comma, the string form still names `StacksCore`) and moves
        only the verdict: `name_contains_junk` (a name holding a
        character no legal module name can -- ASCII punctuation
        outside `_`/`'`, or a component starting with `'`/a digit,
        probed rc=1 by `import 'foo` and `import Init.2` -- while
        whitespace, NUL and non-ASCII keep their H19/H16/unicode-
        permissive routes) feeds the own set and the flag exactly as
        H19's whitespace rule does; `command_shape_holds_junk` scans
        the ORIGINAL text at the match end (the blanker preserves
        offsets) for the follow-junk class. A trailing dot
        (`import StacksCore.Foo.`) is follow-junk too: probed
        `import Init.` rc=1. The same-line `import` restart is allowed
        but its second name is the pre-existing line-anchor residue
        (`^[ \\t]*import` cannot match it) -- documented, and outside
        this leg (STACKS-H21 closed that residue on the entries
        surface; see `test_same_line_import_restart_names`). Reporting
        legs (names, re-export coverage)
        are untouched; the resolve simulation below shows the string-
        junk spelling of an EXISTING tracked module failing here where
        pre-fix it passed."""
        samples = {
            # class 1: the plain run overcaptured the junk into the
            # name -- now own-and-flagged, never skipped
            "import StacksCore,Foo": [("StacksCore,Foo", False)],
            "import StacksCore(Foo)": [("StacksCore(Foo)", False)],
            "import StacksCore.Foo(Bar)": [("StacksCore.Foo(Bar)", False)],
            "import StacksCore;": [("StacksCore;", False)],
            "import StacksCore-foo": [("StacksCore-foo", False)],
            "import StacksCore.'x": [("StacksCore.'x", False)],
            # an external-LOOKING junk name cannot name a package
            # module either (no path component outside the identifier
            # set) -- flagged, not skipped, as with H19's spaces
            "import Init,Data": [("Init,Data", False)],
            "import «Stacks,Core»": [("Stacks,Core", False)],
            # class 2: clean own name, junk follows on the line
            'import StacksCore"x"': [("StacksCore", False)],
            'public import StacksCore"x"': [("StacksCore", False)],
            "import StacksCore«X»": [("StacksCore", False)],
            "import StacksCore Data": [("StacksCore", False)],
            "import StacksCore 'x'": [("StacksCore", False)],
            "import StacksCore.Foo.": [("StacksCore.Foo", False)],
            # allowed followings (probed rc=0)
            "import StacksCore -- note": [("StacksCore", True)],
            "import StacksCore /- note -/": [("StacksCore", True)],
            "import StacksCore--glued": [("StacksCore", True)],
            "import StacksCore /-- doc -/": [("StacksCore", True)],
            "import StacksCore /- outer /- inner -/ still ok -/": [
                ("StacksCore", True)
            ],
            # the same-line `import` restart parses as a new command
            # (rc=0 above); pre-H21 its second name was the line-anchor
            # residue this leg documented -- STACKS-H21 closed it, so
            # the restarted name enters here too (see
            # `test_same_line_import_restart_names`)
            "import StacksCore import StacksFrontier": [
                ("StacksCore", True), ("StacksFrontier", True)
            ],
            # unchanged clean spellings (H18/H19 flags untouched)
            "import StacksCore.Foo": [("StacksCore.Foo", True)],
            "import «StacksCore».Foo": [("StacksCore.Foo", True)],
            "import «StacksCore.Foo»": [("StacksCore.Foo", False)],
            "import «Stacks Core».Foo": [("Stacks Core.Foo", False)],
            "import «StacksCore\nFoo»": [("StacksCore\x00Foo", True)],
            # no junk, no whitespace, no quote: the prefix-sharing
            # external shape stays external
            "import StacksCoreFoo": [],
            "import «StacksCoreFoo»": [],
        }
        for snippet, expected in samples.items():
            entries = own_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"own-import scan misflagged command-shape junk: {snippet!r}",
            )
        # the name-level junk predicate, disjoint from H19's
        # whitespace and H16's NUL classes
        for name in ("StacksCore,Foo", "StacksCore(Foo)", "Stacks,Core",
                     "Init,Data", "StacksCore.'x", "StacksCore.2"):
            self.assertTrue(
                _lmn.name_contains_junk(name),
                f"junk-holding name not flagged: {name!r}",
            )
            self.assertTrue(
                _lmn.is_own_module(name),
                f"junk name skipped as external: {name!r}",
            )
        for name in ("StacksCore.Foo", "Stacks Core.Foo",
                     "StacksCore\x00Foo", "StacksCore'", "StacksCore.𝕜",
                     "StacksCoreFoo"):
            self.assertFalse(
                _lmn.name_contains_junk(name),
                f"legal name misflagged as junk: {name!r}",
            )
        self.assertFalse(_lmn.is_own_module("StacksCoreFoo"))
        self.assertFalse(_lmn.is_own_module("Mathlib.Data.List"))
        # the shape predicate is position-based (it needs the original
        # text), and the entries surface keeps the pre-H20 behaviour
        # when the caller supplies only blanked text
        self.assertTrue(
            _lmn.command_shape_holds_junk('import StacksCore"x"', 17)
        )
        self.assertFalse(
            _lmn.command_shape_holds_junk("import StacksCore -- c", 17)
        )
        self.assertEqual(
            _lmn.import_name_entries_from_blanked(
                _blank_lean_comments_and_strings('import StacksCore"x"')
            ),
            [("StacksCore", True)],
        )
        # reporting is unchanged: the scan still NAMES the overcapture
        # and the de-quoted clean name (H15's decision)
        self.assertEqual(
            own_import_names_from_text("import StacksCore,Foo"),
            ["StacksCore,Foo"],
        )
        self.assertEqual(
            own_import_names_from_text('import StacksCore"x"'), ["StacksCore"]
        )
        # Resolve simulation over the real HEAD tracked set, in the
        # shape the H18/H19 legs use: the junk spellings of an
        # EXISTING tracked module are caught where the plain and the
        # comment-carrying spellings stay clean -- `import
        # StacksCore"x"` counted as a resolved own import pre-fix.
        modules = tracked_modules_from_head()
        dotted = sorted(m for m in modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, r in own_import_entries_from_text(snippet)
                if not r or n not in modules
            ]

        self.assertEqual(unresolved(f"import {name}"), [])
        self.assertEqual(unresolved(f"import {name} -- ok"), [])
        self.assertEqual(unresolved(f"import {name} /- ok -/"), [])
        self.assertEqual(
            unresolved(f'import {name}"x"'), [name],
            f"junk-followed spelling of tracked {name} passed green",
        )
        self.assertEqual(unresolved(f"import {name},Foo"), [f"{name},Foo"])
        self.assertEqual(unresolved(f"import {name}«X»"), [name])
        # and the whole-tree leg already reads every blob through
        # `own_import_entries_from_text`, so both classes fail
        # `test_all_own_imports_resolve` wherever they occur (0 hits
        # measured over the 62,977 tracked .lean blobs at this pin --
        # the new flags keep it green)

    def test_same_line_import_restart_names(self):
        """`import A import B` is TWO commands: the restarted name
        enters the entries surface with its own verdicts (STACKS-H21,
        the fourth sibling of H18's dotted, H19's space-glued and H20's
        junk classes).

        Ground truth, probed against the pinned v4.35.0 binary on this
        seat (same instrument, no builds): `import Init import
        Init.Prelude` rc=0; the chained `import Init import Init.Prelude
        import Init.Data.AC` rc=0; the wrapped `import Init import` +
        newline + `Init.Prelude` rc=0 (the restart's name wraps like a
        line-head name); `import Init import Init.Nope` rc=1 -- the
        restarted command is a REAL import whose dangling name fails
        every build; `import Init import Init.Prelude;x` rc=1 (H20's
        shape class applies at the restarted name's end too); while the
        keyword forms `import Init import public/module/Init.Prelude`
        all probe rc=1 "unexpected token '<kw>'; expected identifier"
        -- a bare keyword token names no module, and `import Init
        public import Init.Prelude` probes rc=1 "cannot use `public
        import` without `module`", so the bare-`import`-token restart
        stays the only restart H20's shape walk allows (unchanged here;
        H21 moved only the entries loop). Pre-H21 both scans'
        line anchor extracted only A -- measured `import
        import_name_entries_from_text('import StacksCore import
        Stacks.Nope') == [('StacksCore', True)]` -- so the dangling OWN
        name was invisible to the whole-tree resolve leg: green here,
        red in every build.

        The cure: after a shape-leg-allowed `import` restart, the
        entries loop rescans the line remainder with the keyword-and-
        name grammar UNANCHORED (`_RESTART_RE`), so every command's
        name enters, each flagged by the same `never_resolves_as_spelled`
        and its own trailing-shape walk, chaining over further restarts.
        A keyword first component, a dangling `import`, or a name the
        grammar cannot match ends the chain without fabricating an
        entry -- and WITHOUT consuming the position, so a line-started
        command after a broken wrapped restart keeps its pre-H21 anchored
        reading. The default path (no `original`) is unchanged pre-H20
        behaviour: no shape walk exists to locate a restart, so no
        chain. Reporting (names surface, coverage sets) keeps H15's
        decision; the whole-tree leg reads every blob through this
        surface, so a restarted dangling name in any tracked file fails
        `test_all_own_imports_resolve` -- 0 such names measured over the
        62,977 HEAD blobs before landing."""
        samples = {
            # the measured leak: own dangling name on the restart
            "import StacksCore import Stacks.Nope": [
                ("StacksCore", True), ("Stacks.Nope", True)
            ],
            "import StacksCore import StacksFrontier": [
                ("StacksCore", True), ("StacksFrontier", True)
            ],
            # the external first command drops out of the own surface,
            # the restarted own name still enters
            "import Init import Stacks.Nope": [("Stacks.Nope", True)],
            # verdicts at the restarted name: all pre-H21 classes plus
            # the shape class at its own end
            "import StacksCore import StacksCore,Foo": [
                ("StacksCore", True), ("StacksCore,Foo", False)
            ],
            "import StacksCore import «StacksCore.Foo»": [
                ("StacksCore", True), ("StacksCore.Foo", False)
            ],
            'import StacksCore import StacksFrontier"x"': [
                ("StacksCore", True), ("StacksFrontier", False)
            ],
            "import StacksCore import StacksCore Data": [
                ("StacksCore", True), ("StacksCore", False)
            ],
            # chaining, `all`, interposed comment, wrapped name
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
            # keyword/name-slot collisions and dangling restarts fabricate
            # nothing; comment text is never a command; external restarts
            # drop from the own surface
            "import StacksCore import import Stacks.Nope": [
                ("StacksCore", True)
            ],
            "import StacksCore import": [("StacksCore", True)],
            "import StacksCore -- note import Stacks.Nope": [
                ("StacksCore", True)
            ],
            "import StacksCore import StacksCoreFoo": [("StacksCore", True)],
            "import StacksCore import «StacksCoreFoo»": [("StacksCore", True)],
        }
        for snippet, expected in samples.items():
            entries = own_import_entries_from_text(snippet)
            self.assertEqual(
                entries, expected,
                f"own-import scan mishandled a same-line import restart: {snippet!r}",
            )
        # H20's shape predicate is untouched: the restart termination it
        # allowed is what H21 chained on, and the walk's answers stand.
        self.assertFalse(
            _lmn.command_shape_holds_junk(
                "import StacksCore import Stacks.Nope", 17
            )
        )
        self.assertTrue(
            _lmn.command_shape_holds_junk(
                "import StacksCore public import Stacks.Nope", 17
            )
        )
        # the default path (blanked only) keeps the pre-H20 behaviour
        # verbatim -- no shape walk, no restart chain
        self.assertEqual(
            _lmn.import_name_entries_from_blanked(
                _blank_lean_comments_and_strings(
                    "import StacksCore import Stacks.Nope"
                )
            ),
            [("StacksCore", True)],
        )
        # reporting is untouched: the names surface stays line-anchored
        self.assertEqual(
            own_import_names_from_text("import StacksCore import Stacks.Nope"),
            ["StacksCore"],
        )
        # Resolve simulation over the real HEAD tracked set, in the
        # shape the H18/H19/H20 legs use: a restarted plain spelling of
        # an EXISTING module stays clean; the dangling restarted name is
        # caught here, where pre-H21 it was invisible.
        modules = tracked_modules_from_head()
        dotted = sorted(m for m in modules if "." in m)
        self.assertTrue(dotted, "no dotted tracked module to probe")
        name = dotted[0]

        def unresolved(snippet):
            return [
                n
                for n, r in own_import_entries_from_text(snippet)
                if not r or n not in modules
            ]

        self.assertEqual(unresolved(f"import StacksCore import {name}"), [])
        self.assertEqual(
            unresolved("import StacksCore import Stacks.Nope"), ["Stacks.Nope"],
            "the restarted command's dangling own name stayed invisible "
            "to the whole-tree resolve simulation",
        )
        self.assertEqual(
            unresolved("import StacksCore import «StacksCore.Foo»"),
            ["StacksCore.Foo"],
        )

    def test_reexport_surfaces_agree_on_tracked_tree(self):
        """The three import surfaces agree on EVERY tracked `.lean`
        blob -- STACKS-H22's pin of the relationship the cures leave
        between them (H21's chain-key fences and H22's coverage walk
        are inert on real content; they differ only on the synthetic
        restart spellings the root suite pins sample-by-sample).

        Per blob, in ONE `git cat-file --batch` pass (binary reads,
        the pattern H21 established after its text-mode pipe
        deadlock): (a) the H22 coverage function
        `import_public_reexports_from_blanked` equals the anchored
        names surface with `public_only` -- the restart walk changes
        nothing on tracked text; (b) the resolve ENTRIES names (with
        the shape walk and its H21 restart chain, `original` given)
        equal the anchored names -- the H21 chain changes nothing on
        tracked text either. This is the whole-tree form of the two
        suites' H17 agreement corpus: the corpus pins the
        divergences' SHAPE on synthetic spellings, this leg pins
        their INERTNESS on the estate. The measured basis, re-run by
        this lane at 25b90143 before landing the cure: 0 lines
        carrying two import tokens in any of the 62,977 HEAD blobs
        (`git grep` + this pass), so no real file reaches either
        chain -- and if one ever does, the surfaces must not
        silently disagree, they must fail HERE and force the same
        commit's decision (red, never invisible).

        STACKS-H23 (per STACKS-H22 recommendation 3, merge option):
        this leg and `test_all_own_imports_resolve` now consume ONE
        merged blob scan (`_head_blob_results`) instead of each
        running a full `git cat-file --batch` pass; the per-blob
        computations below are verbatim what the merged loop runs, and
        the assertions are unchanged (pinned byte-identical at
        6f81a926f, red-first proven on a planted scratch tree by
        `test_merged_scan_flags_planted_restarts_in_scratch_tree`)."""
        scan = _head_blob_scan()
        results = _head_blob_results()
        self.assertGreater(
            len(scan["blobs"]), 1000,
            "blob scan degenerated -- the agreement pass would be a "
            "silent no-op over an empty tree",
        )
        self.assertEqual(
            results["checked"], results["blob_count"],
            "the agreement pass did not read every blob it claimed",
        )
        self.assertEqual(
            results["coverage_diffs"], [],
            "H22 coverage chain fired on real content (first three): "
            f"{results['coverage_diffs'][:3]}",
        )
        self.assertEqual(
            results["entries_diffs"], [],
            "H21 restart chain fired on real content (first three): "
            f"{results['entries_diffs'][:3]}",
        )

    def test_merged_scan_flags_planted_restarts_in_scratch_tree(self):
        """STACKS-H23: H21/H22's red-first method applied to the MERGE
        itself -- the single blob loop must not silently lose the
        detection either old pass had.

        Scratch tree, `git archive`d from HEAD and committed in a unique
        h23st-* temp dir (never tracked here, removed in the end): the
        real root `Stacks.lean` bytes plus two planted restart commands
        -- a doubled PUBLIC restart (`import StacksFrontier public
        import Stacks.H23planted`: H22's coverage chain counts the
        restarted name, the anchored public pattern never sees it) and
        a bare same-line restart with a dangling own name (`import
        StacksCore import StacksFrontier.H23ghost`: H21's entries chain
        admits the ghost, the resolve leg fails it). The OLD two-leg
        loops measured RED on
        exactly these bytes pre-merge (this lane, /tmp/h23st-perturb-
        old.py: unresolved_own ['StacksFrontier',
        'StacksFrontier.H23ghost'], one coverage diff whose new-list
        slice ends with 'Stacks.H23planted', one entries diff, checked
        1); the merged loop must report the SAME three surfaces red, so
        a future whole-tree restart fails the suite on the merged pass
        exactly as it did on the two passes."""
        scratch = Path(tempfile.mkdtemp(prefix="h23st-scratch-"))
        try:
            repo = scratch / "tree"
            repo.mkdir()
            ident = [
                "-c", "user.name=stacks-h23-fixture",
                "-c", "user.email=stacks-h23-fixture@invalid",
            ]
            subprocess.run(
                ["git", "init", "-q", str(repo)],
                capture_output=True, check=True, timeout=SCAN_TIMEOUT_S,
            )
            archive = subprocess.run(
                ["git", "-C", str(ROOT), "archive", "HEAD", "Stacks.lean"],
                capture_output=True, check=True, timeout=SCAN_TIMEOUT_S,
            )
            subprocess.run(
                ["tar", "-x", "-C", str(repo)],
                input=archive.stdout, check=True, timeout=SCAN_TIMEOUT_S,
            )
            with (repo / "Stacks.lean").open("a") as fh:
                fh.write(
                    "\nimport StacksFrontier public import Stacks.H23planted\n"
                    "import StacksCore import StacksFrontier.H23ghost\n"
                )
            subprocess.run(
                ["git", "-C", str(repo), *ident, "add", "-A"],
                capture_output=True, check=True, timeout=SCAN_TIMEOUT_S,
            )
            subprocess.run(
                ["git", "-C", str(repo), *ident, "commit", "-q", "-m",
                 "STACKS-H23 planted restarts (scratch tree only)"],
                capture_output=True, check=True, timeout=SCAN_TIMEOUT_S,
            )
            listing = subprocess.run(
                ["git", "-C", str(repo), "ls-tree", "-r", "-z", "HEAD"],
                capture_output=True, text=True, check=True,
                timeout=SCAN_TIMEOUT_S,
            ).stdout
            blobs = []
            modules = set()
            for entry in listing.split("\0"):
                if not entry:
                    continue
                meta, _, path = entry.partition("\t")
                if not path.endswith(".lean"):
                    continue
                blobs.append((meta.split()[-1], path))
                modules.add(path[:-5].replace("/", "."))
            modules.update(("Stacks", "StacksCore", "StacksFrontier"))
            self.assertEqual(
                [p for _, p in blobs], ["Stacks.lean"],
                "scratch archive did not carry exactly the planted root",
            )
            results = _surface_scan(repo, blobs, modules)
            self.assertEqual(
                (results["checked"], results["blob_count"]), (1, 1),
                "the merged scratch pass did not read the planted blob",
            )
            self.assertTrue(
                results["coverage_diffs"],
                "the merged scan missed the planted doubled public restart",
            )
            self.assertIn(
                "Stacks.H23planted", results["coverage_diffs"][0][2],
                "the merged coverage walk did not count the restarted "
                "public name (H22 chain lost in the merge)",
            )
            self.assertTrue(
                results["entries_diffs"],
                "the merged scan missed the planted bare same-line restart",
            )
            self.assertEqual(
                results["unresolved_own"],
                {"StacksFrontier", "StacksFrontier.H23ghost"},
                "the merged resolve side lost a planted restart verdict "
                "(first: public-restart junk flag on the own head; "
                "second: dangling restarted own name)",
            )
        finally:
            shutil.rmtree(scratch, ignore_errors=True)

    def test_quoted_name_extraction_agrees_between_scans(self):
        """The two suites extract the SAME own-module names from every
        spelling in the corpus -- H16's named next target.

        The root scan and this scan previously carried their own
        copies of the blanker, `_dequote_module_name` and a
        differently-shaped name pattern, and each divergence was a
        silent disagreement about which modules an import line names
        (measured pre-fix on this seat: `«StacksCore.Foo»X`,
        `«StacksCore.Foo».Bar`, `StacksCore.«Foo»Bar`,
        `«StacksCore».«Foo».Bar` extracted differently between the
        scans). Both suites now import the grammar from
        `lean_module_names.py`, and this leg pins the invariant
        directly: for every corpus spelling, the root scan's names
        filtered through `is_own_module` equal this scan's own
        imports. STACKS-H18 extends the invariant to the resolve
        flag: the (name, resolvable) entries agree too, so neither
        scan can call a `«X.Y»`-style name resolvable while the
        other calls it dangling. STACKS-H19 widens the flag and the
        own set to space-glued names, and the corpus gains the two
        measured spellings (`«Stacks Core».Foo`, `«StacksCore
        Foo».Bar`) plus `StacksCore.«Foo Bar»`: the invariant now
        holds on names that are OWN-and-UNRESOLVED in both scans,
        where before the two scans agreed only by both skipping the
        spelling as external -- agreement on an invisible name is not
        agreement worth having. STACKS-H20 extends the corpus to the
        command-shape residue: the junk-named spellings
        (`StacksCore,Foo`, `StacksCore(Foo)`, quoted `«Stacks,Core»`)
        previously agreed by both skipping too, and `StacksCore"x"`
        previously agreed on a CLEAN own import the pinned binary
        rejects; the corpus now carries both classes plus the allowed
        comment/restart followings, and the flag comparison pins that
        neither scan calls a rejected line resolved."""
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import test_root_module_coverage as root_suite
        for snippet in self.H17_CORPUS:
            from_root = [
                name for name in root_suite.root_import_names_from_text(snippet)
                if root_suite.is_own_module(name)
            ]
            from_this_scan = own_import_names_from_text(snippet)
            self.assertEqual(
                from_root, from_this_scan,
                f"root scan and own-import scan disagree on: {snippet!r}",
            )
            entries_root = [
                (name, resolvable)
                for name, resolvable in root_suite.root_import_entries_from_text(snippet)
                if root_suite.is_own_module(name)
            ]
            entries_this_scan = own_import_entries_from_text(snippet)
            self.assertEqual(
                entries_root, entries_this_scan,
                f"root scan and own-import scan disagree on resolvability of: {snippet!r}",
            )


if __name__ == "__main__":
    unittest.main()
