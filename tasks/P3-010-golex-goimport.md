# tasks/P3-010-golex-goimport.md

phase: 3
goal: `Models/GoLex.lean` lexes Go source into tokens with byte spans and a proof that each token's text sits in the file at its offset, and `Models/GoImport.lean` states which string literals of a Go file are import paths as a relation over token positions, with golden files, an adequacy proof and a corpus of 20 `.go` files.
statement: none in statements.lock (no core change). Model theorems: `Models.GoLex.mem_tokens_anchor`, `Models.GoLex.plain?_anchor`, `Models.GoLex.go_fuel`, `Models.GoImport.golden_of_entries`, `Models.GoImport.model.adequate`, `Models.GoImport.reads_cases`, pinned through models.lock
touches: examples/acme/Models/GoLex.lean (new), examples/acme/Models/GoImport.lean (new), examples/acme/Models/GoImport/ (new: Examples.lean, Adequacy.lean, Corpus/), examples/acme/models.lock, examples/acme/accepted/GoMod.json, examples/acme/accepted/ToyRequire.json, tasks/P3-010-golex-goimport.md, ops/runs/<UTC date>/P3-010-pr-owner-<attempt>.json
must_not_touch: statements.lock, core/, gate/, eval/, .github/, plan/, examples/acme/Plugins/, examples/acme/Models/GoMod*, examples/acme/Models/ToyRequire*
checks: build (`cd examples/acme && lake build`), imports (`lake exe mitos-gate imports`), models lock (`lake exe mitos-gate lock-models --workspace examples/acme --check`), accept-plugins (`.github/scripts/accept-plugins.sh --lint-only`, then `--record`), the oracle (`eval/oracle/refresh.sh --check`), run-log check
budget: 3 iterations · 6h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-010, issue #670. Class B: the owner merges, with `spec-approved` (`models.lock`).
  Design input: #943 (deriving, bounded `Holds`, adequacy by `decide +kernel`, the plugin
  trade-off) and #953 (library lemmas, the identifier rule, escaped paths). #941 lifted the gate 1
  ban on `deriving` and `instance` in models, and #669 (P3-008) merged the oracle that writes
  `expected.tsv`.
- Two PRs, stacked: GoLex alone first (the lexer and its theorems, no model), so P3-012's GoEnv
  (#672) can rebase onto it, then GoImport on GoLex's branch. Each regenerates `models.lock` and
  re-records `accepted/GoMod.json` and `ToyRequire.json` (their `models_lock_sha256` moves). The
  one task file is in the first PR.

## Design
depth: build. Both PRs type-check with no `sorry`, and all 16 golden files and 18 lexer cases
close by `decide +kernel`.

revisit_when: none.

modules:
- `Models/GoLex.lean`: the lexer. One topic. Scanners return a text and a rest, `step` takes one
  token off the front, `lex.go` runs it with fuel (the input's length plus one, `go_fuel`).
- `Models/GoImport.lean`: `reads`, `ImportPath`, `Imports`, `fact`, `model`, the anchoring theorem
  and `golden_of_entries`.
- `Models/GoImport/Examples.lean`: 16 golden files. `Models/GoImport/Adequacy.lean`: `model.adequate`.
- `Models/GoImport/Corpus/`: 20 cases (7 sampled from the pinned repositories of the GoMod corpus,
  13 hand-made hard cases), its pins, licences, `expected.tsv` (written by `eval/oracle/refresh.sh`)
  and `triage.tsv`.

types:
- `GoLex.Kind` and `GoLex.Token` (`kind`, `start`, `text : List Char`) derive `DecidableEq, Repr`
  (#943 item 1). Texts stay `List Char`: comparing `String`s overflowed nanoda under `--paranoid`.
- `GoLex.lex : List Char → List Token` (comments included), `GoLex.tokens` (without them),
  `Token.isWord`, `Token.isPunct`, `Token.isString`, `Token.plain? : Token → Option (Nat × List Char)`.
  This is the API P3-012 builds on. A change to it is a lexer change, which is its own model PR.
- `GoImport.ImportPath ts j : Prop` (an `abbrev`, so Init's instances decide it),
  `Imports s e`, `fact e`, `model : Mitos.Model` with `Holds s f := ∃ e, Imports s.toList e ∧ f = fact e`.

statements:
- `GoLex.mem_tokens_anchor`: every token's text sits in the input at its byte offset, on every
  input. `GoLex.plain?_anchor`: the text between the quotes of a plain literal does too.
- `GoLex.go_fuel`: more fuel than the input's length changes nothing, so no token is lost.
- `GoImport.imports_anchored`, `holds_anchored`: every fact that holds is anchored.
- `GoImport.golden_of_entries`: the model-local lemma (#943 item 3). One golden file's iff and
  anchoring follow from two bounded halves, each closed by `decide +kernel`.

Decisions, with their reasons.
- **Holds form** (#943 item 2). A relation over positions `i < (tokens s).length`: `∃ i < n,
  ImportPath ts i ∧ ts[i]?.bind Token.path? = some e`, with `ImportPath` using bounded `∃`/`∀`
  over positions. Init's `Nat.decidableBallLT` and `Nat.decidableExistsLT` decide it, no library
  import. A `∀ e ∈ (option).toList` over a position-dependent list has no instance, so the first
  half of `golden_of_entries` states it through `Option.all`.
- **Adequacy closes by `decide +kernel`** on the two halves of `golden_of_entries`, with no case
  analysis over token positions by hand. The facts are compared as `Nat × List Char`, never as
  `String`, and the golden's `facts` list is matched to them by `simp [fact] <;> decide +kernel`, as
  GoMod does.
- **Identifier rule** (#953). A letter is an ASCII letter, `_` or any non-ASCII character; an
  identifier is a letter followed by letters and ASCII digits. Go's rule is Unicode letters and
  digits, and a file that Go accepts has no other character there. U+FEFF is whitespace.
- **Escaped paths.** An interpreted string with a backslash, and a raw string with a carriage
  return, have a value that differs from their text, so no span reads as the key. `Token.plain?` is
  `none` for them, the model has no fact for such a path, and the corpus case `hard-escape` lists
  its three missing keys in `triage.tsv` (#983). The empty path has no fact either.
- **The trade-off of #943.** `Holds` is decidable position by position, so a plugin that imports
  `Models.GoLex` and `Models.GoImport` can state `run` as a filter over positions and prove it by
  `List.mem_filter`, which is close to the `run := facts` plugin the plan avoids. The model
  accepts that. A decidable `Holds` is what lets every golden file close with no hand analysis, and
  the plan's other Holds form (membership in a computed list) is the one it was built to avoid. What
  a pilot plugin then measures is the pipeline (sandbox, gates 0 to 7, the corpus, the author's
  brief), not the author's skill at extraction. A plugin that does not read the model's `ImportPath`
  has to find the paths itself, and gate 7 judges it on bytes the model never saw. The way to take
  the shortcut away would be a model whose `Holds` is not computable, which cannot be decided on
  the golden files; that is a plan change.
- **Corpus.** 20 cases: 7 sampled `.go` files from the pinned repositories of the GoMod corpus
  (cobra, gopls, kubernetes, rsc-quote, tailscale with a real `import "C"` and a build constraint,
  traefik, zap: aliases, blank imports, long groups) and 13 hand-made hard cases (alias, byte order
  mark, build tag, cgo, comments and strings that look like imports, CRLF, duplicate, escapes,
  none, plain, separators, imports followed by strings, non-ASCII). `expected.tsv` is written by
  `eval/oracle/refresh.sh` (go1.24.7): 106 rows. A model filter over positions, run on the 20
  files, gives the same rows but for the 3 triaged ones (#983).
- **Plugin read of the lexer.** The lexer is public. A plugin may import `Models.GoLex`, as GoMod's
  plugin imports `Models.GoMod`'s tokens.

reuse: `Mitos.utf8Len`, `Mitos.Span.text_eq_some`, `Mitos.Model.Adequate`; Init's `List.takeWhile`,
`dropWhile` and `takeWhile_append_dropWhile`, `List.getLast?_eq_some_iff`, `Nat.decidableBallLT`,
`Nat.decidableExistsLT`. `fun_induction` and `fun_cases` for the scanners.

fixtures: lexer cases in `GoLex.lean` (comment hides import, block comment, raw string, escaped
quote, rune, unclosed string, byte offsets, numbers, dot, byte order mark, tokens drop comments,
`plain?`); 16 golden files in `GoImport/Examples.lean`; the corpus.

threat_model: none. The model adds no check to the gate. Its meaning is pinned by `models.lock` and
approved by the owner (`spec-approved`).
cut_line: ships the lexer, the model, its goldens, adequacy and the corpus. It leaves GoEnv to
P3-012 and the plugin to the row after P3-007.
deferrals: escaped import paths (#983).
owner_decisions: none.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] each in-scope statement is proved
- [ ] run-log record written (ops/runs/)
