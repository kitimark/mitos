# Keep the first owner in line across an unchanged replay

goal: Give the workflow, caller and protected PR reports the same FIFO front whenever the queue has an active ordinary pin.
touches: gate/MitosGate/Land/OrdinaryQueue.lean, gate/MitosGate/LandCli.lean, gate/MitosGate/LandAnswer.lean, .github/scripts/land-decide.test.sh, tasks/822-mixed-owner-fifo.md, ops/runs/2026-12-03/822-mixed-owner-fifo-builder-1.json, ops/runs/2026-12-04/822-mixed-owner-fifo-builder-2.json
checks: `.github/scripts/land-decide.test.sh`, `gate/land-test.sh`, `.claude/scripts/land.test.sh`, `.github/scripts/land-apply.test.sh --cases`, `gate/review-evidence-test.sh`

## Design

library: `OrdinaryQueue` uses `Fifo.select`, `Fifo.mem_activeLine`, `Fifo.front_is_earliest`, `List.mem_map_of_mem` and `List.mem_append_left`. The proof that each write names the selected PR uses `write_names`, `next_mem`, `List.find?_some` and `List.mem_filterMap`. `LandCli` and `LandAnswer` reuse the protected step, reply renderer and merge handoff.

Compare every landable protected owner entry with every active ordinary pin. A protected owner's first valid authorization in an unbroken run sets its place. The newest valid authorization identifies the handoff. An ordinary pin supplies one frozen owner comment ID. With no active ordinary pin, the existing protected queue still selects its front.

The decision fixture puts a replaying protected owner ahead of an ordinary pin and a current protected owner. It checks that the later protected PR still waits behind the front when it needs its own CI or replay. The oldest PR keeps its place through pending CI and success on the replayed head. Conflict, changed content, a hold or an adverse review releases its turn. The fixture checks the selected PR, the caller's step, the protected follower's reply, the replay bundle and the workflow handoff.

## Dependencies

The snapshot replay fixture in [#844](https://github.com/kitimark/mitos/pull/844) and pure queue transitions in [#850](https://github.com/kitimark/mitos/pull/850) belong to their existing changes. Proving the first place across repeated ordinary approvals still needs a checked history of each authorization and any intervening breaks under [#836](https://github.com/kitimark/mitos/issues/836).

Both `land.yml` and `update-prs.yml` can push through the updater app under separate concurrency groups. The shared app login leaves the initiating workflow ambiguous, so it cannot establish an in-flight Land replay. A merge independently requires successful CI on its exact head. The single-writer retirement and operational evidence belong to [#821](https://github.com/kitimark/mitos/issues/821). The empty cutover queue and authorized write boundary remain part of [#819](https://github.com/kitimark/mitos/issues/819).
