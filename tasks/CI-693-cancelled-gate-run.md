# CI-693: a cancelled run is the snapshot's gate

phase: n/a (CI and toolchain milestone; issue #693)
goal: `land.sh` re-runs a cancelled gate from the snapshot, and a gate check that concluded `failure` is read from its run the same way as one that concluded `cancelled`
statement: `gateRead` of a success is that check. A cancelled reading is the run of that check at that head, completed with conclusion `cancelled`, the check id in its jobs, an attempt below 3, a note that starts with `The run was canceled by @`, and no note that starts with the timeout sentence, and the newest gate check at the head concluded `cancelled` or `failure`
touches: .claude/scripts/land.sh, .claude/scripts/land.test.sh, the land.sh rows of .claude/README.md and docs/process.md, gate/MitosGate/Snapshot/Fields.lean, gate/MitosGate/Snapshot/Fixture/Rerun.lean, gate/MitosGate/SnapshotCli.lean, gate/snapshot-fetch.sh, gate/snapshot-test.sh, this task, its run log
must_not_touch: statements.lock, models.lock, core/, eval/, gate/MitosGate/Snapshot/Types.lean
checks: lake build, gate/snapshot-test.sh, .claude/scripts/land.test.sh and its --mutants, shellcheck
budget: 8 iterations · 2h wall · 400k tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#693](https://github.com/kitimark/mitos/issues/693) asks to stop `land.sh` classifying a cancelled
run itself, so `land.sh` and `land-decide` share the snapshot. #780 landed that reading for a gate
check that concluded `cancelled`, as `gateRead`. After `if: always()`, the gate check of a cancelled
workflow concludes `failure`, and #780 does not read that check from its run. `land.sh` on main
still does, in bash, and then overwrites the snapshot.

## Design

depth: build: the script, the snapshot reading and their tests
revisit_when: the gate check's conclusion for a cancelled workflow changes, or the re-run leaves `land.sh`

modules:

| File | Topic |
| --- | --- |
| `gate/MitosGate/Snapshot/Fields.lean` | `fromRun` is the reading #780 uses for a cancelled check. `gateRead` uses it for a check that concluded `failure` too, and leaves any other red conclusion, such as `timed_out`, as that check |
| `gate/MitosGate/Snapshot/Fixture/Rerun.lean` | the failure-check cases #780 does not have: someone cancelled, attempts 2, 3 and 4, a timed-out cancelled job, a concurrency cancel, a failed run, a run that is not over, no run, a skipped check, and a `timed_out` check that is not read |
| `gate/snapshot-fetch.sh` | the fetch reads the run of a completed gate check whose conclusion is `cancelled` or `failure`, and still only the annotations of jobs that concluded `cancelled` |
| `gate/MitosGate/SnapshotCli.lean` | the same line for a failed check as for a cancelled one |
| `gate/snapshot-test.sh` | the fetch of a failed check, a skipped check left unread, a timeout annotation on a job that did not conclude `cancelled`, and the reader cases main's land tests had: a queued re-run is pending and a missing attempt or status is red, read directly for a failed check and a cancelled check, and after the fetch for a failed check only |
| `.claude/scripts/land.sh` | no bash reading. Only an `awaitGate` step whose head is the snapshot head, and whose snapshot gate is `cancelled`, re-runs the id in `gate-run-<pr>.json`. A missing or non-integer id is an error |
| `.claude/scripts/land.test.sh` | that re-run, the missing id, a failed gate left red, and the mutants of those lines |
| `.claude/README.md`, `docs/process.md` | the land.sh rows say the snapshot reads the run |

types: `GateRun` is main's inductive. `fromRun` returns `failure` when the run is not that check at that head, `pending` only when that run is not over, `cancelled` on the re-run rule, and `failure` otherwise.
statements: a green or skipped check ignores the run. An unread run of a failed or cancelled check is red. A timeout annotation counts only on a job that concluded `cancelled`.

library: `gateRead`, `GateRun` and `fromRun` in `gate/MitosGate/Snapshot/Fields.lean` and `gate/MitosGate/Snapshot/Types.lean`. The failure-check reading is those definitions, not a second run type.

Choices and reasons:

- The re-run stays a write in `land.sh`. The snapshot has no GitHub write.
- A `timed_out` check stays red. The case #780 missed is the `failure` conclusion, which is what `if: always()` leaves.
- The cache save, `continue-on-error`, fetch depth and `ci-trust` notes on #693 stay there.

## Done when

- [ ] `land.sh` does not classify a run, and re-runs only a snapshot gate of `cancelled`
- [ ] a gate check that concluded `failure` is `cancelled` only when its run is that check at that head, conclusion `cancelled`, the check id is in the jobs, someone cancelled it, the attempt is below 3, and no note starts with the timeout sentence
- [ ] `lake build`, `gate/snapshot-test.sh` and `.claude/scripts/land.test.sh` pass
