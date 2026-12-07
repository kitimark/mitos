# ML-C6: The gate and seam rows take the libraries

phase: 2
goal: A gate file outside Base and the vendored parser may import Batteries and Mathlib, `mitos-gate` links them, and `RunLog`, `DecideList` and the lock check take their list lemmas from them.
statement: none locked (gate task). New gate theorems `MitosGate.Imports.open_on_libraries` and `MitosGate.Accept.lockCheck_eq_nil_iff`, with its helper `MitosGate.Accept.lookup_eq_some_iff_mem`. Every other public `RunLog` and `DecideList` statement is kept.
touches: `gate/MitosGate/Imports.lean`, `gate/MitosGate/ImportsCli.lean`, `gate/MitosGate/Lint.lean`, `gate/MitosGate/RunLog.lean`, `gate/MitosGate/RunLog/Runtime.lean` (deleted), `gate/Main.lean`, `gate/MitosGate/ContentId.lean`, `gate/MitosGate/DecideList.lean`, `gate/MitosGate/Accept.lean`, `gate/MitosGate/Provenance/OutsideFixtures.lean`, `gate/MitosGate/Watch/Wake.lean`, `gate/MitosGate/Watch/Render.lean`, `gate/MitosGate/Watch/Deliver/Move.lean`, `gate/MitosGate/Watch/Deliver/Report.lean`, `gate/MitosGate/Shadow/Reading.lean`, `gate/imports-test.sh`, `gate/runlog-test.sh`, `ops/runs/README.md`, `docs/process.md`, `plan/phase-3.md`, `README.md`, `.coderabbit.yaml`, `tasks/ML-C6-runlog-proofs.md`, `tasks/ML-C6-gate-on-libraries.md`, `ops/runs/2026-12-07/ML-C6-builder-1.json`
must_not_touch: `statements.lock`, `models.lock`, `core/`, `eval/cheats/`, `.github/`, `lakefile.toml`, `lake-manifest.json`, `gate/MitosGate/Base/`, `gate/vendor/`
checks: build, imports, `gate/imports-test.sh`, `gate/runlog-test.sh`, `lake exe mitos-lint-test`, every other `gate/*-test.sh`, lock (`--check` unchanged), accept-toy, cheats
budget: 3 iterations · 4h wall · 300k tokens
escalation: hint → stronger model → split (`DecideList` on Batteries first, `RunLog` on Mathlib second)

## Context

[#658](https://github.com/kitimark/mitos/issues/658), #595 step 6. The owner's rulings of 7 Dec 2026, in his words:

- "I'd like to adopt all of lean source code use Mathlib for base prove."
- On the card "Should the gate program itself link Mathlib, or stay package-free?" he chose "Link Mathlib into mitos-gate". That answers #658's owner call 3 as "link".
- "I'd like to make this mitos project trust the mathlib prove more than we writing the all handwritten prove."

`plan/phase-3.md` records them as rulings A, C and D ([#904](https://github.com/kitimark/mitos/pull/904)). [#898](https://github.com/kitimark/mitos/pull/898) kept the judge package-free with a split: `RunLog/Runtime.lean` for the judge, a `RunLog.lean` proof module outside it, an exact-import allowance for that one file, and a `runlog-test.sh` check that the judge links no package. Under the link ruling the split guards nothing, so this row removes it.

## Design

depth: build. Built and run locally on Lean 4.36.0 with Mathlib `v4.36.0` (`fc4f59e`) and Batteries `b4b25a3`, the closure built from source.
revisit_when: none
modules:
- `gate/MitosGate/Imports.lean`: `.seam => libraryRoots ++ ["Lean", "MitosGate", vendorName]`, `.gate => libraryRoots ++ ["Lean", "MitosGate"]`, `open_on_libraries`, and `#guard`s with the literal gate and seam lists. `runLogProofFile`, `runLogProofImports` and `exactImportsFor` go, and `describe` loses its extra line.
- `gate/MitosGate/Lint.lean`, `gate/MitosGate/ImportsCli.lean`: the `exactImports` parameter goes, back to its form before #898.
- `gate/MitosGate/RunLog.lean`: one module again, `RunLog/Runtime.lean` with the proofs back at their places before #898. Imports `Batteries.Data.List.Perm`, `Mathlib.Data.List.Nodup` and `Mathlib.Data.List.Perm.Subperm`. The bridges `Subperm`, `subperm_iff_count` and `eq_of_nodup_map` go: nothing outside the file used them. `appendOnly_iff_subperm` comes first and is proved from `List.subperm_ext_iff`, and `appendOnly_iff_count` is it composed with `List.subperm_iff_count`, so the 12-line proof of `appendOnly_iff_count` goes. `gate/Main.lean` and `gate/MitosGate/ContentId.lean` import `MitosGate.RunLog` again.
- `gate/MitosGate/DecideList.lean`: imports `Batteries.Data.List.Perm`. `mem_iff_of_nodup_length_subset` becomes one term. `firstDup_none_iff_nodup` uses `List.nodup_iff_count`, and its two private count lemmas go.
- `gate/MitosGate/Accept.lean`: imports `Mathlib.Data.List.Nodup`. Adds `lookup_eq_some_iff_mem` and `lockCheck_eq_nil_iff` after the last definition.
- Every gate file that imports `RunLog`, directly or not, now elaborates with Mathlib in scope: its keywords, simp set, deprecations and linters. Six files change for it. No statement and no executable definition changes, and the build has no warning but the module-system note that `core/` already prints:
  - `gate/MitosGate/Provenance/OutsideFixtures.lean`: the helper `says` is renamed `appSays`, because Mathlib's `says` tactic combinator makes `says` a keyword.
  - `gate/MitosGate/Watch/Wake.lean`: `simp` leaves `explains_iff` in another normal form, and its closing term follows it.
  - `gate/MitosGate/Watch/Render.lean`: the pattern variable `hidden` of `Note.newTopic` is renamed `passed`, because Mathlib declares a deprecated global `hidden`.
  - The unused-tactic and style linters flag wrappers that do nothing: two `all_goals` in `Wake.lean` around a single goal, one `try` in `Wake.lean`, one in `Report.lean` and five in `Move.lean` around a tactic that always succeeds, and one `<;>` in each of `Report.lean` and `Shadow/Reading.lean` before a single goal. Each wrapper goes, and the tactic inside it stays.
types: none
statements:
- `open_on_libraries (l : Layer) (hl : l ∉ Layer.closed) (r : String) (hr : r ∈ libraryRoots) : r ∈ l.allowed`. With `closed_never_package`, a layer is closed or it takes every library root.
- `lockCheck_eq_nil_iff : lockCheck lock actual = [] ↔ lock ≠ "" ∧ ∃ listed, lockEntries lock = .ok listed ∧ ∀ e, e ∈ actual ↔ e ∈ listed`, the statement P3-002 deferred to this row ([#658 comment](https://github.com/kitimark/mitos/issues/658#issuecomment-7261870930)). `lock ≠ ""` is there because `lockEntries ""` parses to no entries while `lockCheck ""` reports a missing lock.
- `lookup_eq_some_iff_mem (h : (es.map (·.1)).Nodup) : es.lookup p = some v ↔ (p, v) ∈ es`.
- `appendOnly_iff_subperm` is stated on `List.Subperm`, as on `main`.
reuse: `Lint.importRules`, `Imports.libraryRoots`, `Imports.Layer.closed`, `Accept.lockEntries_nodup`.
mathlib: Mathlib `v4.36.0` (`fc4f59e`) and Batteries `b4b25a3`, as `core/lake-manifest.json` pins them. Every lemma used, and the one hand proof kept, is under `library:`.
library:
- `DecideList.lean`: `Batteries.Data.List.Perm` (7 Batteries modules) for `List.subperm_of_subset` and `List.Subperm.perm_of_length_le`, with `List.Perm.mem_iff` from `Init`. `List.nodup_iff_count` (`Init.Data.List.Pairwise`) states what Mathlib's `List.nodup_iff_count_le_one` states and needs no import. `sameNames_iff` keeps its own proof on `Init`'s `List.perm_ext_iff_of_nodup`.
- `RunLog.lean`: `Batteries.Data.List.Perm` for `List.subperm_ext_iff`, `Mathlib.Data.List.Perm.Subperm` for `List.subperm_iff_count`, `Mathlib.Data.List.Nodup` for `List.inj_on_of_nodup_map`. No own lemma is kept where a library has one. `appendOnly` stays a hand-written `Bool` check: Batteries' `List.isSubperm` decides the same relation, and swapping it in changes the judge's executable code, so it goes to ML-C9 (#660) with the rest.
- `Accept.lean`: `Mathlib.Data.List.Nodup` for `List.inj_on_of_nodup_map`, and `List.lookup_eq_some_iff`, `List.lookup_isSome_iff`, `List.filterMap_eq_nil_iff`, `List.append_eq_nil_iff`, `List.any_eq_true` and `String.isEmpty_iff` from `Init`. `lookup_eq_some_iff_mem` is kept because no library states it for `List.lookup` on pairs: Mathlib's `List.mem_dlookup_iff` is the same fact for `List.dlookup` on lists of `Sigma`, `Init` has only `List.lookup_eq_some_iff` (the list split at the first match) and `List.lookup_eq_none_iff`, and Batteries has no `List.lookup` lemma. Its proof is those `Init` lemmas and `List.inj_on_of_nodup_map`.
- `Imports.lean`: none, it stays on `Init` so that every gate module can read it.
- Waits for no refactor row. The other hand-written lemmas of the gate, `RunLog` included, go to ML-C9 (#660).
fixtures:
- `gate/imports-test.sh`: the four reject cases for a gate file and a `MitosGate/` file importing `Mathlib.Data.List.Nodup` or `Batteries.Data.List.Perm` become accept cases. Each file also refuses the quoted `«Mathlib.Data.List.Nodup»`. One accept case is new: the seam may import the libraries. The reject cases for `MathlibX.Foo` and the three `Mitos` roots stay. The nine cases of the exact RunLog allowance go with it, and the policy fixture is back to the twelve rows.
- `gate/runlog-test.sh`: back to its form before #898's split. Its 76 cases are unchanged.
threat_model: In scope: `Imports.Layer.allowed` on every layer (`open_on_libraries`, `closed_never_package` and the `#guard`s on the literal lists), the import check without the exact-import allowance (`gate/imports-test.sh`), `DecideList.sameNames` and `firstDup` (`sameNames_iff`, `firstDup_none_iff_nodup`), `RunLog.appendOnly` and `noDupKeys` (`appendOnly_iff_count`, `appendOnly_iff_subperm`, `noDupKeys_iff`), and `Accept.lockCheck` (`lockCheck_eq_nil_iff`). No executable definition of the gate changes. Compiled code: `SuitesAudit` checks every declaration under `DecideList` and `Imports`, and every csimp entry in its environment, now Batteries' included, for `implemented_by`, `extern`, `init`, `partial`, `unsafe` and invalid csimp. Out of scope: the libraries' own compiled code, which the pins fix and a pin move gets owner review for (`spec-approved`, `docs/process.md`, Libraries, ML-C0c); build tools and CI authorization, which follow their own owner process.
cut_line: ships the two rows, the theorem, the three proof files and the removal of #898's split. Base, the vendored parser and every other gate file's proofs are untouched.
deferrals:
- The other gate files with hand-written list lemmas, and `RunLog`'s `appendOnly` against Batteries' `List.isSubperm`, go to ML-C9 (#660).
- CI wall time is read from this PR's own CI run, against the last `main` run.
owner_decisions:
- Owner call 3: link. The owner's card choice, quoted above.
- Owner call 5, at its default: the seam takes the libraries, and Base and the vendored parser stay on the toolchain.

## Done when

- [ ] all `checks` pass locally
- [ ] `lake exe mitos-gate imports --policy` shows `Batteries, Mathlib` on the seam and gate lines, and not on the Base and vendor lines
- [ ] the PR body states the binary size, the link-line count, the start time (with run counts) and CI's wall time, each against `main`
- [ ] the cheat corpus table at the head equals the table at the base
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (`ops/runs/`)
