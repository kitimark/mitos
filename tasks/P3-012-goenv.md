# tasks/P3-012-goenv.md

phase: 3
goal: `Models/GoEnv.lean` states which string literals of a Go file are keys of an environment read (`os.Getenv`, `os.LookupEnv`) as a relation over the token positions of `Models.GoLex.tokens`, with `reads`, golden files, an adequacy proof and a corpus of 23 `.go` files.
statement: none in statements.lock (no core change). Model theorems: `Models.GoEnv.reads_cases`, `Models.GoEnv.reads_anchored`, `Models.GoEnv.holds_anchored`, `Models.GoEnv.golden_of_entries`, `Models.GoEnv.model.adequate`, pinned through models.lock
touches: examples/acme/Models/GoEnv.lean (new), examples/acme/Models/GoEnv/ (new: Examples.lean, Adequacy.lean, Corpus/), examples/acme/models.lock, examples/acme/accepted/GoMod.json, examples/acme/accepted/ToyRequire.json, tasks/P3-012-goenv.md, ops/runs/<UTC date>/P3-012-pr-owner-<attempt>.json
must_not_touch: statements.lock, core/, gate/, eval/, .github/, plan/, examples/acme/Plugins/, the other models (`Models/GoLex.lean` included: a lexer change is its own model PR)
checks: build (`cd examples/acme && lake build`), imports (`lake exe mitos-gate imports`), models lock (`lake exe mitos-gate lock-models --workspace examples/acme --check`), accept-plugins (`.github/scripts/accept-plugins.sh --lint-only`, then `--record`), the oracle (`eval/oracle/refresh.sh --check`), run-log check
budget: 3 iterations · 6h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-012, issue #672. Class B: the owner merges it, with `spec-approved` (`models.lock`).
  It reads `Models.GoLex` (merged in #986) and builds on #943 (bounded `Holds`, adequacy by
  `decide +kernel`, the plugin trade-off) and #953 (reuse lines). The oracle is
  `eval/oracle/goenv.go` (#669).
- GoImport (P3-010's second PR) is the reference for the shape: `ImportPath`, `Token.path?`,
  `golden_of_entries`. GoEnv does not import it. A model that imports another model would make
  the two lock lines depend on each other, and the row's Reads list names `GoLex` only.

## Design
depth: build. The model, 19 golden files and the adequacy proof type-check with no `sorry`, and the
corpus is written by the oracle.

revisit_when: #997 is resolved (the three triaged gaps), or GoLex's API changes.

modules:
- `Models/GoEnv.lean`: `reads`, `ImportPath`, `OsName`, `EnvCall`, `Token.path?`, `Reads`, `fact`,
  `model`, the anchoring theorems and `golden_of_entries`.
- `Models/GoEnv/Examples.lean`: 19 golden files. `Models/GoEnv/Adequacy.lean`: `model.adequate`.
- `Models/GoEnv/Corpus/`: 23 cases (6 sampled from the pinned repositories of the GoMod corpus and
  17 hand-made hard cases), its pins, licences, `expected.tsv` (written by
  `eval/oracle/refresh.sh`) and `triage.tsv`.

types:
- `Entry := Nat × List Char`: the byte offset and the characters of a key, as in GoImport.
- `EnvCall ts m : Prop` (an `abbrev`): the reader name is at position `m`, the literal at `m + 2`.
- `OsName ts n : Prop` (a `def` with an instance): the file gives the package `os` the name `n`.
- `Reads s e`, `fact e`, `model : Mitos.Model` with `Holds s f := ∃ e, Reads s.toList e ∧ f = fact e`.
  The fact is `requires`, identity kind `env`, key the literal's value, span the text between the
  quotes, scope `runtime`.

statements:
- `GoEnv.reads_anchored`, `holds_anchored`: every fact that holds is anchored, by
  `GoLex.plain?_anchor`.
- `GoEnv.golden_of_entries`: the model-local lemma (#943 item 3). A golden file's iff and
  anchoring follow from two bounded halves, each closed by `decide +kernel`.

Decisions, with their reasons.
- **Holds form** (#943 item 2). A bounded `∃ m < (tokens s).length` over `EnvCall`, itself bounded
  quantifiers over import positions. Init's instances decide it, with no library import.
  `OsName` is a `def` with an explicit `instance` that unfolds it, because the one-piece `abbrev`
  was too large for instance synthesis; the adequacy theorem sets `maxHeartbeats 1600000` for its
  19 golden files.
- **What a call is.** `name . reader ( literal )` or `name . reader ( literal , )`, with `reader`
  in `Getenv`, `LookupEnv`, `name` a name that an `import` of `"os"` gives (the bare name, or its
  alias; the dot import gives `reader ( literal )`; the blank import gives none), and no `.` before
  `name`. The trailing comma is there because gofmt puts one on a call that breaks over lines.
- **Import section.** The same relation as GoImport's `ImportPath`, written again here so the
  models stay independent. A string after `import`, after `import` and an alias, or inside the
  parentheses after `import`.
- **Triaged gaps** (#997). Three differences from the oracle are in `triage.tsv`: a key with an
  escape (2 missing rows, as GoImport's #983), a parenthesised argument or callee (2 missing), and
  a call on a shadowed `os` (2 extra). The first two could be closed in the model; the third needs
  a scope analysis. The owner decides which, and this PR records them.
- **The trade-off of #943.** As for GoImport: `Holds` is decidable position by position, so a
  plugin could filter positions and prove it with `List.mem_filter`. The pilot then measures the
  pipeline, not the extraction. A plugin that does not read `EnvCall` finds the calls itself, and
  gate 7 judges it on the corpus bytes.
- **Corpus.** 23 cases, 38 expected rows (go1.24.7). The model gives the same rows except for the
  6 triaged. Sampled: gh-iostreams, tailscale-paths, tailscaled, k8s-kubelet, prometheus-main,
  cobra-completions, at the revisions of the GoMod corpus. Hard cases: alias, blank import, byte
  order mark, comments and strings, CRLF, dot import, escapes, other functions of `os`,
  multi-line calls, no import, no read, argument that is not one literal, parentheses, raw
  strings, a shadowed `os`, two names for `os`, non-ASCII.

reuse: `Models.GoLex` (`tokens`, `Token.isString`, `isPunct`, `isWord`, `plain?`,
`plain?_anchor`), `Mitos.utf8Len`, `Mitos.Span.text_eq_some`, `Mitos.Model.Adequate`, Init's
`Nat.decidableBallLT`, `Nat.decidableExistsLT`, `List.mem_of_getElem?`.

fixtures: 19 golden files in `GoEnv/Examples.lean`; the corpus.

threat_model: none. The model adds no check to the gate. Its meaning is pinned by `models.lock` and
approved by the owner (`spec-approved`).
cut_line: ships the model, its goldens, adequacy and the corpus. It leaves the plugin to P3-015.
deferrals: escapes, parentheses and a shadowed `os` (#997).
owner_decisions: none.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] each in-scope statement is proved
- [ ] run-log record written (ops/runs/)
