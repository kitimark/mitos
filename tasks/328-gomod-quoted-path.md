# The go.mod model reads a quoted path

phase: 2 follow-up, in the Phase 3 milestone
goal: `Models.GoMod.model` gives the fact for a `module` or `require` path written as a `"…"` string with no backslash, with the span of the text between the quotes, and the go.mod differential run needs no triage line.
statement: none in `statements.lock`. The model's statements, pinned by `examples/acme/models.lock`: `Models.GoMod.tokens_anchor`, `Models.GoMod.facts_anchored`, `Models.GoMod.model.adequate`.
touches: examples/acme/Models/GoMod.lean, examples/acme/Models/GoMod/, examples/acme/models.lock, examples/acme/Plugins/GoMod.lean (the proof of `entry_within` alone), examples/acme/accepted/*.json, eval/diff/triage.tsv, eval/diff/selftest.sh, this task, its run record
must_not_touch: statements.lock, core/, gate/, eval/cheats/, .github/, plan/, examples/acme/Models/ToyRequire*, examples/acme/Plugins/ToyRequire.lean
checks: build, imports, lock, lock-models, accept of both plugins (`--paranoid --record`), eval/diff (build, check-pins, selftest, run, `--refresh`), scorecard, core check, core comparator
budget: 10 iterations · 3h wall
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

- [Issue #328](https://github.com/kitimark/mitos/issues/328). P2-006 deferred quoted paths
  (`tasks/P2-006-gomod-model.md`, deferrals), and P2-008's differential run found them in
  `rsc.io/quote@v1.5.2` (`tasks/P2-008-gomod-diff.md`, S2).
- The change moves `examples/acme/models.lock`, so the PR needs `spec-approved` and the owner's
  merge. It is one PR, not a spec PR and an implementation PR: with the model changed alone, the
  `checks` job fails on the committed records and on the selftest of `eval/diff`.
- `plan/phase-3.md` gives this fix to row P3-009, after gate 7 (P3-006), and exit criterion 5
  wants gate 7 to reject today's model first. This PR lands the fix before gate 7 exists: the
  owner added `spec-approved` and chose to merge it first, and #715 changes the plan to match.
- Round 2 rebased onto #282 (`6719169`), which added `entry_within` to `Plugins/GoMod.lean`.
  That proof used `Mode.read_word`, which this PR renames, so the plugin's proof changes too.

## Design

depth: build. The model, the golden files and the adequacy proof are in the PR.
revisit_when: none

modules:
- `examples/acme/Models/GoMod/Tokens.lean` owns the lexer of one line. It gains the string token
  and the anchoring of both text tokens. 171 lines (93 before).
- `examples/acme/Models/GoMod.lean` owns statements, blocks and facts. `statement` takes a quoted
  first argument. 163 lines (151 before).
- `examples/acme/Models/GoMod/Examples.lean` owns the golden files: 23 (12 before).
- `examples/acme/Models/GoMod/Adequacy.lean` owns `model.adequate`.

types:

```lean
inductive Token where
  | word (start : Nat) (text : List Char)
  | quoted (start : Nat) (text : List Char)
  | openParen
  | closeParen
  | other

inductive Inside where
  | word
  | string

def endString (start : Nat) (reversedText : List Char) : Token
def tokens.go : List Char → Nat → Inside → List Char → List Token
def tokens (offset : Nat) (line : List Char) : List Token
def statement (verb : List Char) : List Token → Reading
```

No other definition changes its name or its type. `model`, `facts`, `facts_anchored`, `entries`,
`readings`, `readingsFrom`, `Mode.step`, `Mode.read`, `Reading.entry?` and `fact` keep theirs, and
`eval/diff` and `eval/score` build unchanged. Helper theorems do change, and none of them is in
`statements.lock`:

- Four are renamed, because each now covers a `quoted` token too: `endWord_word` is
  `endWord_text`, `punctuation_not_word` is `punctuation_no_text`, `statement_word` is
  `statement_path` and `Mode.read_word` is `Mode.read_path`. The last two give a token of the
  line that is a `word` or a `quoted` with the path, where they gave the `word` itself.
- Two are widened. `tokens.go_anchor` takes the lexer's `Inside` state, and it and
  `tokens_anchor` take the token's membership and its shape as two hypotheses, where they took
  the membership of a `word`.
- `endString_text` is new.

`Plugins/GoMod.lean` changes in one proof. Its `entry_within` (#282) called
`tokens_anchor (Mode.read_word hr)`. It now takes the token from `Mode.read_path hr` and passes
both hypotheses to `tokens_anchor`, as `entries_anchored` does. No definition or statement of the
plugin changes, and its record's `plugin_sha256` moves.

statements:
- `tokens_anchor`: a `word` or a `quoted` token of a line is the line's text at its offset. It
  covered `word` alone before, from one hypothesis, and now takes two (see above).
- `facts_anchored` and `model.adequate`: the statements are unchanged. `model.adequate` now
  covers 23 golden files.

### The rules for a quote, and where Go has them

| Model | Go 1.24.7, `golang.org/x/mod/modfile` |
|---|---|
| a `"` at the start of a token opens a string, which runs to the next `"` through blanks, `//` and punctuation | `readToken`: a quote at a token start reads to the same quote |
| the string ends at its closing `"`, and the next character starts a new token | `readToken` returns at the closing quote |
| a string with text and no backslash is a path, `quoted start text`, and its span is the text between the quotes | `parseString` unquotes it with `strconv.Unquote`. With no backslash, the value is the source text |
| a string with a backslash is `other` | Go reads the escape: `"example.com/l\x69b"` is `example.com/lib`. The key is then not source text. The first of two exceptions |
| an empty string is `other` | `module ""` prints the empty path, which is no module, and Go drops `require "" v1.2.0` |
| a string with no closing `"` is `other` | Go rejects the file |
| a quoted token is never a verb and opens no block | the verb is the token's raw text: `unknown directive: "require"` |
| a `"` inside a word opens no string, and the run is `other` | `readToken` scans the word to a blank, a `//` or punctuation, and `parseString` rejects an unquoted token that holds a quote |
| `'` and a backquote open no string, and a run that holds one is `other` (P2-006's rule) | Go lexes a backquote string too, and `parseString` rejects it as a path |

On a file Go accepts, the model's facts are now Go's `Module.Path` and `Require[].Path`, except
a quoted path that holds a backslash and a path that is one punctuation character (P2-006, O4).

reuse:
- `Mitos.utf8Len` and its lemmas, `Mitos.lines`, `Mitos.Span.text_eq_some`, as before.
- Mathlib: none. Gate 1 lets a model import only `Init`, `Std`, `Mitos.Core` and `Models`, and
  the plugin surface of `Mitos.Core` imports no Mathlib.

library: none applies. Every touched Lean file is a model or a plugin, and those stay
package-free until the rows of ML-C8 (#704 to #707) land (`docs/process.md`, Libraries). The
proofs use Lean core's `List` and `Option` lemmas and the `Mitos.utf8Len` lemmas, and add no
definition or theorem that Lean core has.

fixtures:
- The golden files this PR adds or changes. `quotedPathIsNotRead` becomes `quotedPath` with the
  same text, and now lists its quoted requirement. The other eleven of P2-006 are unchanged.

| Golden file | Bytes | Facts, with the byte where the key starts | Go 1.24.7 | Wrong rules that only this file catches |
|---|---|---|---|---|
| `quotedPath` | 67 | requires `example.com/lib` at 9 and `example.com/util` at 41 | same | none alone (see below) |
| `quotedModulePath` | 25 | provides `example.com/app` at 8 | same | a quoted `module` path gives no fact |
| `quotesHoldOneToken` | 41 | requires `example.com/my lib//(x)` at 9 | same | a blank ends a string; `//` in a string starts a comment; punctuation in a string is a token |
| `quoteTouchingVersion` | 32 | requires `example.com/lib` at 9 | same | a closing quote does not end the token |
| `escapedPathIsNotRead` | 36 | none | Go reads `example.com/lib` | a string with a backslash is a path |
| `emptyQuotesAreNotAPath` | 28 | none | same | an empty string is a path |
| `quotedVerbIsNotAVerb` | 33 | none | Go rejects the file | a quoted word is a verb |
| `unclosedQuoteIsNotAPath` | 24 | none | Go rejects the file | a string with no closing quote is a path |
| `quoteInsideWordOpensNoString` | 32 | none | Go rejects the file | a quote inside a word opens a string |
| `backquotedPathIsNotRead` | 25 | none | Go rejects the file | a backquote is not a quote |
| `doubleQuoteInsidePath` | 23 | none | Go rejects the file | a `"` inside a word leaves it a `word` |
| `singleQuotedPathIsNotRead` | 25 | none | Go rejects the file | a `'` opens a string that a `'` closes |

- Wrong rules that more than one file catches: P2-006's rule, that a quote opens no string
  (`quotedPath`, `quotedModulePath`, `quotesHoldOneToken`, `quoteTouchingVersion`); a quoted
  `require` path gives no fact (`quotedPath`, `quotesHoldOneToken`, `quoteTouchingVersion`); the
  fact covers the quotes (the four files of P2-006's rule); option B below (`quotesHoldOneToken`,
  `quoteTouchingVersion`, `quotedVerbIsNotAVerb`). `quoteInsidePath` still catches "an apostrophe
  is not a quote".
- Not pinned by a golden file:
  - The offset of a token after a string on the same line. No such token gives a fact, because
    a path is the first argument and a verb is never quoted. `tokens_anchor` pins the offsets.
  - Which Go-rejected texts give a fact. A port of Go's whole string lexer (option D below)
    gives every golden file's facts too. It differs from the model only on texts Go rejects.
  - A `'` that opens a string only a `"` closes. That one-edit variant changes no golden file.
    It differs from the model only where a token starts with `'` and holds a `"`, as in
    `module 'example.com/app"`, which Go rejects ("unquoted string cannot contain quote").

cut_line: ships the string token, the eleven golden files, the lock, both records, the removal of
the two triage lines and the selftest's new untriaged case. It leaves the rest to `deferrals`.

deferrals:
- To the Phase 3 plan, which is the owner's file. #715 makes both changes:
  - Row P3-009 and exit criterion 5 describe this fix after gate 7, with a first head on which
    gate 7 rejects today's model. Once this PR merges, `main` has no model with that gap. The
    demonstration needs another input: the model at the commit before this PR, or one of the two
    exceptions that remain.
  - Row P3-002 builds the GoMod corpus with "its 2 triage lines". After this PR there are none.
- To the first agent that needs a triage line for it, as #328 says for the second:
  - A quoted path with a backslash. A model that reads it gives a key that is not source text,
    so the span rule (`Anchored`) has to change first.
  - A lone punctuation path (P2-006, O4).
- From P2-006, unchanged: `// indirect` as a flag, `replace`, and cheat cases for this model.

owner_decisions: each has the default this PR takes. The owner settles them with `spec-approved`
or a comment on the PR. The owner added the label with no comment that changes a default, and
chose to merge before gate 7 (Q4). Round 2 added two golden files after the label.
- **Q1. A quoted path with a backslash gives no fact.** Go reads it. The golden file
  `escapedPathIsNotRead` states the exception.
- **Q2. Six more golden files are files Go rejects** (`quotedVerbIsNotAVerb`,
  `unclosedQuoteIsNotAPath`, `quoteInsideWordOpensNoString`, `backquotedPathIsNotRead`, and from
  round 2 `doubleQuoteInsidePath` and `singleQuotedPathIsNotRead`). This extends P2-006's O5:
  only a golden file can pin a rule that the differential run never sees.
- **Q3. The model is not Go's lexer on a file Go rejects.** It has no escape state and no
  backquote string (option D).
- **Q4. The fix lands before gate 7**, not as row P3-009.

## Rationale

### Options

- **A. A string token in the lexer (the pick).** `tokens.go` gets a second state. A `"` at a
  token start opens a string, and the closing `"` ends the token. The token is `quoted` when it
  has text and no backslash. Two states, one new constructor.
- **B. Unquote a whole run where it ends.** `endWord` turns a run `"…"` with no other quote into
  a word. It is the smallest diff, with no new state. It is wrong for a string that holds a
  blank, a `//` or punctuation, and for `"a"v1.2.0`, all of which Go accepts.
- **C. Keep the model and state the exclusion.** No spec change. The two triage lines stay for
  good, and every corpus with a quoted path needs its own. It does not do what #328 asks.
- **D. Port Go's string case in full,** with an escape state and backquote strings. It gives the
  same facts as A on every text Go accepts. It adds two states, and its extra behavior shows only
  on texts Go rejects.

One more choice sat inside A: give a quoted path the constructor `word`. Then a quoted verb
would read as a verb, which Go refuses, so a separate constructor is the smaller rule.

### The pick

A. The model has to say what Go says on the files Go accepts, and stay small enough to review.

- B fails on the first point (Evidence: 2,193 generated texts lack a key for no stated reason).
  A model with a known wrong rule is a symptom patch (Fix Root Causes).
- C leaves the gap that the issue exists to close.
- D costs two more states and their proofs, and no accepted text shows the difference, so the
  owner would review rules that no evidence can check (Laziness Protocol; Model the Domain: "do
  not force an abstraction onto a domain that lacks the invariant").
- A keeps the illegal state out of the type: a `quoted` token cannot be a verb, because
  `Mode.read` matches `word` alone (Type System Discipline).

### Evidence

Go 1.24.7, `go mod edit -json`. Each number is from one run.

- **The Go distribution.** Its 19 `go.mod` files and 1,048 distinct go.mod sections of its test
  archives are 1,067 texts, and Go accepts 1,031. The model gives Go's keys in Go's order on all
  1,031 (1,714 facts). `main`'s model does on 1,015, and lacks 19 keys on the other 16. 17
  accepted texts hold a quoted path, and 1 holds a backslash.
- **Generated texts.** 80,000 texts built from quoted, escaped, unclosed and mixed tokens are
  62,154 distinct texts, and Go accepts 12,490. The model gives Go's keys on 10,884. On the other
  1,606 it lacks a key and gives none that Go lacks: 1,022 hold only keys written with a
  backslash, 548 only lone punctuation paths, 36 both. Its 14,627 facts are all anchored. Option
  D gives the same facts on all 12,490, and differs from A on 647 texts, none of which Go
  accepts. Option B matches on 8,880, and 2,193 of its misses are neither exception. `main`'s
  model matches on 6,892.
- **The Lean model.** A Python mirror of the rules made the numbers above. `Models.GoMod.entries`
  itself gives the mirror's entries on all 1,067 distribution texts (1,763 entries) and all
  62,154 generated texts (85,440 entries).
- **Wrong rules.** Each of 16 one-edit variants of the Lean definitions changes the entries of
  at least one golden file, as the fixtures table lists. `main`'s model changes four:
  `quotedPath`, `quotedModulePath`, `quotesHoldOneToken`, `quoteTouchingVersion`. Both round 1
  verifiers named two more variants that survived the first 21 files. Built in Lean, each
  fails only the `decide` of its new file: `"` dropped from `endWord`'s quote test fails
  `doubleQuoteInsidePath`, and `'` opening and closing a string fails
  `singleQuotedPathIsNotRead`. Go 1.24.7 rejects both texts.
- **The differential run.** 13 pinned modules: 2,067 plugin facts, 2,067 Go facts, no mismatch,
  no triage line. Before: 2,065 plugin facts and two triaged mismatches.
- **The scorecard.** On `eval/fixtures/gomod`, recall goes from 0.83 (5/6) to 1.00 (6/6) and
  precision from 0.83 (5/6) to 0.86 (6/7): the edge `app` → `cli`, whose requirement is quoted,
  is now predicted. The labels are unchanged, and so are the other two fixtures' scorecards.
- **The gate.** Both plugins pass gates 0 to 6 with `--paranoid`. Both records change
  `models_lock_sha256`, and the GoMod record also changes `plugin_sha256` (round 2).

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms (`propext`, `Classical.choice`, `Quot.sound`)
- [x] run-log records written (`ops/runs/2026-11-28/328-gomod-quoted-path-builder-1.json`,
  `ops/runs/2026-11-29/328-gomod-quoted-path-builder-2.json`)
- [x] the owner adds `spec-approved`
- [ ] the owner merges
