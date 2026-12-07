Superseded by `tasks/ML-C6-gate-on-libraries.md`. The package-free split was removed under the owner's 7 Dec link ruling (ruling C in `plan/phase-3.md`).

# ML-C6 RunLog proofs

phase: 2
goal: Use the pinned list theorems for RunLog while keeping the judge package-free.
statement: Preserve the public RunLog contracts and their executable checks.
touches: gate/MitosGate/RunLog.lean, gate/MitosGate/RunLog/Runtime.lean, gate/Main.lean, gate/MitosGate/ContentId.lean, gate/MitosGate/Imports.lean, gate/MitosGate/ImportsCli.lean, gate/MitosGate/Lint.lean, gate/imports-test.sh, gate/runlog-test.sh, ops/runs/README.md, docs/process.md, this task and its builder record.
checks: build, import policy, imports-test, runlog-test, exact diagnostics, kernel replay, link inputs, lock.
budget: one implementation round
escalation: reduce to the proof boundary

## Design

Part of [#658](https://github.com/kitimark/mitos/issues/658). The public RunLog module exposes the proof API. Main and ContentId consume its runtime. The import checker compares plain name components against the two exact imports for the one proof file. The other table rows retain their existing roots.

library: Batteries.Data.List.Basic defines List.Subperm. Mathlib.Data.List.Perm.Subperm exposes it and proves List.subperm_iff_count. Mathlib.Data.List.Nodup proves List.inj_on_of_nodup_map. The bridges keep existing callers on the same names and preserve lawful Boolean equality for generic counts.

fixtures: Exercise the exact file, its runtime child, a similar sibling, a different parent, an ancestor module, a descendant, a lookalike and a quoted component. Run the production RunLog suite and check Main's Lake transitive imports and the mitos-gate link arguments.

threat_model: A source edit could widen a proof-file or module match or bring the facade or library dependencies into the judge through another import. The checks cover parsed direct imports, the executable's workspace import graph and its link inputs. Changes to dependency pins, build tools or CI authorization follow their existing owner process.
