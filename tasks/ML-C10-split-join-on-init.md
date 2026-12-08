# ML-C10 row 1 · The gate's split and join on Init

phase: 3, library refactors ([#912](https://github.com/kitimark/mitos/issues/912), row 1)
goal: The gate keeps no copy of the split/join pair: every caller uses Init's `List.splitOn` and `List.intercalate`, and every proof that used the hand lemmas uses Init's lemmas.
statement: none (tooling task); gate theorems outside the lock
touches: gate/MitosGate/Base/Text.lean, gate/MitosGate/Cheats.lean, gate/MitosGate/IndexMod.lean, gate/MitosGate/LandCloses.lean, gate/MitosGate/LandCloses/Fixtures.lean, gate/MitosGate/SuitesRecord.lean, gate/MitosGate/Watch/Gh.lean, gate/MitosGate/Watch/Time.lean, gate/MitosGate/Watch/Observe/Posts.lean, tasks/ML-C10-split-join-on-init.md, ops/runs/2026-12-08/ML-C10-split-join-on-init-builder-1.json
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, gate/vendor/, lakefile.toml, lake-manifest.json, lean-toolchain, .github/, docs/process.md, plan/
checks: build (`mitos-gate mitos-lint-test +MitosGate.Land.Fifo.Fixtures`), imports, lock --check, lint test, gate/watch-test.sh, gate/land-closes-test.sh, gate/cheats-shard-test.sh, cheat corpus
budget: 6 iterations · 4h wall · 1M tokens
escalation: hint → automation → stronger model → keep the executable definition and prove its bridge to `List.splitOn`

## Context

- #912 row 1: one split/join pair copied in four files, `Base/Text.lean` (`split`, `join`),
  `Cheats.lean` (`splitLines`, `joinLines`), and the lemmas about it in `IndexMod.lean` and
  `LandCloses.lean`. The owner's rulings D and E (`plan/phase-3.md`) and `docs/process.md`,
  Libraries: use the pinned library's definition and lemma, and prove by hand only what no pinned
  library states.
- Rows 2 to 14 of #912 are other PRs.

## Design

depth: build
revisit_when: none
modules: no new module. `Base/Text.lean` keeps `splitStr`, `linesOf` and one hand lemma; the other
  files call `List.splitOn` and `List.intercalate` directly.
types: unchanged, except that `Base.Text.split`, `Base.Text.join`, `Base.Text.lines` and
  `Cheats.splitLines`, `Cheats.joinLines` are gone. Their callers write `cs.splitOn sep` and
  `[sep].intercalate ps`.
statements: none new in the lock. Kept and re-proved from Init: `Cheats.readVerdict_eq_some_iff`,
  `Cheats.verdictLines_of_readVerdict`, `Cheats.Expect.fileLines_render`,
  `IndexMod.Shard.parse_render`, `SuitesRecord.parseRecord_render`, `LandCloses.bodyLines_append`
  and `LandCloses.aReadLineHoldsNoLineEnding`.
reuse: `MitosGate.Base.Text` (`splitStr`, `linesOf`, `parseNat`).
library: every name below is in `Init`, which every Lean file imports, so no file gains an import
  line.
  - `Base/Text.lean`: `List.splitOn` (`Init.Data.List.SplitOn.Basic`); `List.splitOn_ne_nil`,
    `List.splitOn_cons_eq_ite_modifyHead` (`Init.Data.List.SplitOn.Lemmas`);
    `String.toList_split_char` (`Init.Data.String.Lemmas.Pattern.Split.Char`). Kept by hand:
    `sep_not_mem_split`, that no piece of `cs.splitOn sep` holds `sep`. No pinned library
    states it: Init's `SplitOn/Lemmas.lean` has no membership lemma, and Std, Batteries and
    Mathlib state nothing about `List.splitOn` at their pins. Its proof is seven lines on the two
    Init lemmas above. Kept own definition: `splitStr` (and `linesOf`, which is `splitStr '\n'`),
    because `String.split` does not reduce under `decide +kernel` and Base's examples and the
    Watch and Suites readers need it to. Its bridge is `splitStr_eq_split`, from
    `String.toList_split_char`.
  - `Cheats.lean`: `List.splitOn`, `List.splitOn_intercalate`, `List.intercalate_splitOn`
    (`Init.Data.List.SplitOn.Lemmas`); `List.intercalate` (`Init.Data.List.Basic`),
    `List.intercalate_cons_of_ne_nil` (`Init.Data.List.Lemmas`). Kept by hand:
    `intercalate_append_nil`, the bridge from `['\n'].intercalate (ls ++ [[]])` to
    `printedLines ls`, the `flatMap` form that `readVerdict_eq_some_iff` states. No pinned library
    relates `intercalate` to `flatMap`.
  - `IndexMod.lean`, `SuitesRecord.lean`: `List.splitOn_append_cons_self_of_not_mem`,
    `List.splitOn_eq_singleton`, `List.splitOn_intercalate` (`Init.Data.List.SplitOn.Lemmas`);
    `List.intercalate` (`Init.Data.List.Basic`).
  - `LandCloses.lean`: `List.splitOn`, `List.splitOn_append_cons_self`
    (`Init.Data.List.SplitOn.Lemmas`).
  - `Watch/Gh.lean`, `Watch/Time.lean`, `Watch/Observe/Posts.lean`: `List.splitOn`,
    `List.intercalate`.
  No refactor-first row comes before this one.
fixtures: the `decide +kernel` examples of `Base/Text.lean` (`splitStr`, `linesOf`) run on
  `List.splitOn` unchanged. A scratch file, not committed, copies the removed `split`, `join`,
  `splitLines` and `joinLines` and proves each equal to the Init form on every input
  (`Old.split sep cs = cs.splitOn sep`, `Old.join sep ps = [sep].intercalate ps`, and the same for
  the `'\n'` copies), with standard axioms only.
threat_model:
  - In scope. Each executable caller computes what it computed before, on every input: the
    scratch equalities above. Each theorem listed under `statements:` still states the same
    result and is proved from Init.
  - In scope, compiled code. `List.splitOn` unfolds to the `noncomputable` `List.splitOnP`,
    which Init's `@[csimp] splitOnP_eq_splitOnPTR` swaps for `List.splitOnPTR`. `List.intercalate`
    is `noncomputable`, and `@[csimp] intercalate_eq_intercalateTR` swaps it for
    `List.intercalateTR`. Both swaps are theorems in `Init`. `SuitesAudit` trusts declarations
    whose module root is `Init`, `Std` or `Lean` and stops its walk there, as it does for every
    other Init function the audited roots call. Its build passes. The cheat corpus runs the
    compiled verdict reader.
  - Out of scope: the soundness of Init's `csimp` theorems and of the compiler, which the pinned
    toolchain carries; `RunLog.splitLines`, which drops a trailing empty line and is not a copy;
    Speech's CR-aware lines; rows 2 to 14 of #912.
cut_line: row 1 of #912 only.
deferrals: none.
owner_decisions: none; the owner merges because the PR touches `gate/`.

## Done when

- [x] all `checks` pass locally (corpus minus model_include_str_src; CI runs the full corpus)
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
