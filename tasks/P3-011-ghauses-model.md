# tasks/P3-011-ghauses-model.md

phase: 3
goal: `Models.GhaUses.model` states which `uses:` values of a GitHub Actions workflow are `requires` facts of the identity `gha-uses`, over `Mitos.lines`; `reads` names `.github/workflows/*.yml` and `*.yaml`; its golden files, adequacy module and corpus are pinned in `models.lock`.
statement: none in statements.lock (no core change). Model theorems: `Models.GhaUses.reads_*` and `not_reads_*` (11, `decide`), `facts_anchored`, `holds_anchored`, `reads_iff`, `model.adequate`.
touches: examples/acme/Models/GhaUses.lean (new), examples/acme/Models/GhaUses/ (new: Examples.lean, Adequacy.lean, Corpus/), examples/acme/models.lock, tasks/P3-011-ghauses-model.md, ops/runs/<UTC date>/P3-011-pr-owner-<attempt>.json
must_not_touch: statements.lock, core/, gate/, eval/, .github/, plan/, docs/, examples/acme/Plugins/, examples/acme/accepted/, the other models
checks: build (`lake build` in examples/acme), models lock (`lake exe mitos-gate lock-models --workspace examples/acme --check`), imports, oracle check (`eval/oracle/refresh.sh --check`), run-log check
budget: 2 iterations · 4h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-011 in `plan/phase-3.md`, issue #671. Class B: the owner merges it, with
  `spec-approved` (`models.lock`). It waited for P3-002 (#663, the corpus format and `reads`) and
  P3-008 (#669, `eval/oracle/`), both merged.
- The oracle fixes the contract: kind `requires`, identity kind `gha-uses`, and the key is the
  value of a `uses` key of `jobs.<id>` or `jobs.<id>.steps[n]` exactly as PyYAML reads it
  (`eval/oracle/ghauses.py`). A local action `./x` and `docker://img` are values like any other.
- The pilot plugin (P3-014) is judged against this model, and `Holds` is a relation over lines
  (`Reads`), not membership in a function, so a plugin cannot be `run := facts`. #953's reuse
  line is applied: `reads` uses Batteries `List.dropPrefix?` and `List.dropSuffix?`, and the
  anchoring proofs use Init's `List.takeWhile_append_dropWhile`.

## Design
depth: build. The model, golden files, adequacy module and corpus are built and checked
(`lake build` in `examples/acme`; 28 corpus cases and 101 rows that `refresh.sh --check` finds
unchanged).

revisit_when: none.

modules:
- `examples/acme/Models/GhaUses.lean`: the model. `reads`, a line scanner (`scan`, `step`), the
  relation `Reads` that `Holds` is, the computed `facts` and `entries`, `reads_iff`, and
  `facts_anchored` (every fact's key is the text of its span). It copies the layout of
  `Models/GoMod.lean`.
- `examples/acme/Models/GhaUses/Examples.lean`: 16 golden files, facts as literals.
- `examples/acme/Models/GhaUses/Adequacy.lean`: `model.adequate`, one theorem per golden file so
  that each has its own heartbeat budget (the proof of all 16 in one theorem timed out).
- `examples/acme/Models/GhaUses/Corpus/`: 13 workflow files of real repositories at the commits
  of the GoMod corpus, and the 11 hand cases of `eval/oracle/testdata/GhaUses/` plus 4 more
  (`run-block`, `same-indent`, `comments`, `non-ascii`). `expected.tsv` comes from
  `eval/oracle/refresh.sh`. `triage.tsv` lists the 5 rows the model leaves out, all under #985.

types:
- `State { frames : List Frame, block : Option Nat }`: the keys that enclose a line by
  indentation, and the open block scalar's column.
- `Use { pre name post : List Char }`: a line split around the value.
- `Reads : State → List (Nat × List Char) → Fact → Prop`, an inductive relation over lines.

statements:
- `facts_anchored`: a fact that `Holds` has a span that reads as its key. This is the bridge to
  `Mitos.Anchored`.
- `model.adequate`: gate 6.

reuse: `Mitos.lines`, `Mitos.mem_lines`, `Mitos.Span.text_eq_some`, `Mitos.utf8Len_append`;
Batteries `List.dropPrefix?`, `List.dropSuffix?`; Init `List.takeWhile_append_dropWhile`.

fixtures: the 16 golden files and the 28 corpus cases.

threat_model: none. A model is not a check. Its `Holds` is spec that the owner reads, and gate 6
and gate 7 judge a plugin against it. What it leaves out is listed in #985 and in the module doc
of `Models/GhaUses.lean`: a flow collection, an alias, an anchor or a tag in front of the value,
a block scalar, a double-quoted escape and a single-quoted `''`. A plain scalar over more lines is read as its first line, which is wrong against the oracle.

cut_line: this task ships the model and its corpus. The plugin and its record are P3-014.

deferrals: the unread YAML forms and the multi-line plain scalar go to #985.

owner_decisions: none.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
