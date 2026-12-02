# Offline FIFO transitions for Land

goal: Check which PR keeps its turn when an owner cancels a request or main advances.
statement: none in `statements.lock` (fixture coverage).
touches: gate/MitosGate/Land/Fifo/Fixtures/Transitions.lean, gate/MitosGate/Land/Fifo/Fixtures.lean, tasks/822-fifo-transitions.md, ops/runs/2026-12-02/822-fifo-transitions-builder-1.json
checks: `lake build MitosGate.Land.Fifo.Fixtures` and `bash gate/land-test.sh` from the repository root.

## Design

library: The fixtures use the selector from #840, `writerCandidate_eq_some`,
`OwnerReview.check_ok_iff` and `Land.pushKeepsCover`.

| Input to the fixture | Expected result |
| --- | --- |
| Empty list of checked admissions | Empty line and blocker list, no front or writer candidate |
| A previously admitted binding loses its active owner comment on the same head | The owner check returns `inactiveOwnerCommand`. PR 41 leaves the line with that reason. PR 7 precedes PR 3 and becomes the candidate. |
| PR 41 leaves after landing. PR 7 awaits replay onto the next main, then CI on the replayed head. | PRs 7 and 3 keep authorization places 20 and 30. Neither wait lets the ready PR 3 write. |
| A new checked snapshot supplies PR 7 as ready | PR 7 is the candidate at place 20 without another authorization in the fixture. |
| The modeled updater replay preserves covered content but changes the SHA | The existing carry theorem preserves coverage and the modeled push resets the gate to pending. The current owner check still returns `staleHead` for the original binding on that replayed head. |

The FIFO takes checked admissions. The fixture supplies the empty input, the result of
cancelling the active owner comment, the main advance and the two wait reasons.
It assumes the ready snapshot has already passed its checks. The replay comparison
requires prior coverage and equal known content IDs. It supplies no new writer
identity or authorization evidence.

Live cutover, command capture, identity of the replay writer, exact-head CI collection
and carrying an owner binding across a replay remain open integration work.
The in-flight exception depends on #821. Part of #822.
