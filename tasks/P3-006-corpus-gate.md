# tasks/P3-006-corpus-gate.md

phase: 3
goal: `mitos-gate accept` runs gate 7: every case of the model's corpus is read by the model, runs within its budget, has only readable spans, and gives exactly `expected.tsv`'s keys after the triage lines, each triage line used
statement: none in the lock (tooling task). Gate theorems in `MitosGate.Corpus`: `table_eq_ok_iff`, `read_ok`, `findings_eq_nil_iff`, `findings_eq_nil_of_no_triage`, `mem_findings`, `emittedKeys_eq_ok_iff`, `notRead_eq_nil_iff`, the decoder iffs, `mem_under`, `Case.mem_*`, the `keyOf` equations; `Cheats.pastComparator_iff` restated
touches: gate/MitosGate/Corpus.lean (new), gate/MitosGate/GateId.lean, gate/MitosGate/Accept.lean (`CorpusCheck`, the gate 7 call in `judge`, `runAccept`), gate/Main.lean (deviation: the import and the `runAccept` call), gate/MitosGate/Cheats.lean (gate-number text, `pastComparator`, `withoutRuleFullRunAccepted` renamed `guardHolds`), eval/cheats/{corpus_missing,corpus_model_gap,corpus_stale_triage,corpus_slow,runtime_diverges,corpus_extra,corpus_reads}/ (new), eval/cheats/model_include_str/expect, eval/cheats/model_include_str_src/expect, gate-test/MitosGateTest/Suite/Corpus.lean (new), gate-test/MitosGateTest/Registry.lean, docs/process.md, this file, ops/runs/2026-12-11/P3-006-pr-owner-1.json
must_not_touch: examples/acme/Models/, examples/acme/models.lock, examples/acme/accepted/, eval/diff/, gate/MitosGate/Worker.lean, gate-test/MitosGateTest/Suite/Extract.lean, statements.lock, core/, .github/, lakefile.toml
checks: lake build; lake test; lake exe mitos-gate imports; lake exe mitos-gate cheats (the 7 new cases, the 2 strengthened ones and the 14 other comparator-accept cases); lake exe mitos-gate accept --all --record (records byte-identical)
budget: 8 iterations · 8h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-006 in `plan/phase-3.md`, issue #667. Class B: it touches `gate/`, `eval/cheats/` and `docs/process.md`, so the owner merges it.
- Waits for #666 (P3-005, merged): the worker, its build and its launch.
- Design: the plan-time design comment on #667 (`issuecomments/7611252799`), with its attack pass. This file records only what the build changed.

## Design
depth: build. The design's type-checked sketch of the pure part, with its two open theorems (`table_eq_ok_iff`, `read_ok`) proved; the IO step as sketched.
revisit_when: re-check the `judge` call site if P3-M1 (#919) edits `Accept.judge`.

What the build changed against the design:
- **Crux R1 failed, fix C (the root's default).** `lib_dyadic_interval` and `lib_dyadic_interval_query` import a Mathlib module outside the closure whose native objects core's build compiles: their worker needed 391 objects that core's read-only packages do not hold, so the worker did not link and the comparator-only run got no judgment. `Corpus.build` builds the worker as `Worker.build` does, but first copies each package's `.lake/build/ir` folder into a temporary folder of the run and binds each copy writable over the read-only packages (`Corpus.buildArgv`), so Lake compiles the missing objects into the copy. The copy is removed right after the build. Measured locally: the copy is 690 MB and takes about 1.2 s; the dyadic cases' comparator runs took 144 s and 133 s in all (one run each). bwrap 0.9.0 has no overlay, and `Worker.lean` stays untouched. Fix A, compiling those objects in CI so that the copy can go, is #1091 (owner-kept trust infrastructure).
- **`read`** names its steps (`getFile`, `need`, `needAll`, `caseOf`) so that `read_ok` is proved over them. `read_ok` is sharpened: it also states the pins rows and that every corpus file is allowed.
- **`buildArgv` and `corpusDir` checks** are in `Suite.Corpus`, not `#guard`s: a `#guard` in a module cannot run an imported definition at elaboration.
- **`guardHolds`** is the new name of `Cheats.withoutRuleFullRunAccepted`, the proposition `guardsWhy_holds_iff` characterizes: once `pastComparator` takes `reject@7`, the comparator-only run of a guarded case may stop at gate 7 rather than be accepted. Its body is unchanged.
- **`notRead`** returns the cases, so the FAIL line names each refused path.
- **The `lake test` row** of `docs/process.md` does not name `Suite.Corpus` (#667, comment 7510847482 asked it to). Default, with its reason: `docs/process.md` says it "does not list suites", the design's text names none, and `Registry.lean` is the list.

threat_model: closed, stated before the first review; the PR body carries the same lists. The design comment's model, with the attack pass's changes (M3, M4, M8 and the writable `ir` copies are out of scope below).
  In scope (threat: function, theorem; what pins it):
  1. A malformed table (header, final newline, cell count, a line twice): `table`, `table_eq_ok_iff`; `Suite.Corpus`.
  2. A bad cell (case name, fact kind, identity kind, direction, issue, path): the `*.ofCells` decoders, `*.ofCells_eq_ok_iff`, `Tag.ofText?_eq_some_iff`, `Direction.ofText?_eq_some_iff`; `Suite.Corpus`.
  3. Files outside the layout, an unpinned row, a pinned case with no bytes: `read`, `read_ok`, `mem_under`, `Case.mem_*`; `corpus_missing`, `Suite.Corpus`.
  4. A path that the model does not read: `notRead`, `notRead_eq_nil_iff`; `corpus_reads` (on the last pinned case).
  5. A plugin past its budget, or whose compiled code does not end well: `emittedKeys`, `emittedKeys_eq_ok_iff`; `corpus_slow`, `runtime_diverges`.
  6. A mark whose span does not read: `emittedKeys` through `Worker.readFacts`; `Suite.Corpus`.
  7. A `binds` fact: the `keyOf` equations; `Suite.Corpus`.
  8. An expected key not emitted, an emitted key not expected, a triage line not used: `findings`, `findings_eq_nil_iff`, `mem_findings`; `corpus_model_gap`, `corpus_extra`, `corpus_stale_triage` (on the last pinned case).
  Out of scope, each with its reason:
  1. A model or plugin written to fit the public corpus: owner review of `Holds` and gate 8.
  2. A wrong `expected.tsv`: corpus content is under `spec-approved`; P3-008 and P3-016 check it.
  3. Fact counts, spans and scopes: printed, not judged, because `CompleteWrt` checks only kind and identity.
  4. Comparing `binds` facts: gate 7 refuses them until binds-target anchoring lands (#1071).
  5. The repository, revision and licence columns and the licence files' text: layout only (P3-016).
  6. An escape from the worker policy: the sandbox probes (P3-003).
  7. Total time across cases, and the gate's time and memory on a flood of marks: both fail closed (#1092 tracks a bound on marks).
  8. Case size and encoding: gate 0 refuses non-UTF-8, and `runFile` caps input at 64 MiB.
  9. A span that reads but names the wrong bytes: it shows as a wrong key, which the compare judges.
  10. Different compiled code in production: `extract` builds afresh from the same pinned inputs.
  11. Judged code that ran during gates 2 to 6 or the worker build and planted build products (`.c`, `.o`, `bin/`, the writable `ir` copies): the rebuild check covers `.olean` only; gate 1 refuses code that runs at elaboration in a full run; each `ir` copy is made from core's read-only packages for one run and removed.
  12. A theorem for `read`'s refusal direction: a false refusal costs a false rejection, which `Suite.Corpus` and `accept --all` catch.
  13. The IO step (`build`, `buildWorker`, `gate`) as a theorem: it is IO, pinned by the seven cases, the two strengthened lines and `accept --all --record`. Three guards in it only choose between a judgment and none, or stop early, and no case pins them yet (#1092): the rebuild hash check (`Accept.changedOutputs`), the refusal preflight (`Sandbox.refusals`, characterized by `Sandbox.preflight_eq_nil_iff`), and the stop at the first case that does not end `ok`.
  14. Which failures are judged (`buildJudged`, `Stop.judged`): each chooses only between a judged rejection and one with no judgment, never accept; `model_include_str(_src)` and `Suite.Corpus` pin them. A plugin that declares `reads` for a model with none (M3): owner review of the model (#1092).
  15. `buildJudged` reads only the first 2,000 characters that `Worker.failureText` keeps (M4): a cut turns a judged rejection into one with no judgment, never an accept (#1092).
deferrals: the follow-up issue of the PR takes the attack pass's minor findings (M5, M10, M11), `Suite.Extract`'s hand-written `expectedByCase` reader and its "2 to 10 s" timing bound, and `extract run`'s worker build, which has the same R1 gap for a plugin that imports a library outside core's compiled closure.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
