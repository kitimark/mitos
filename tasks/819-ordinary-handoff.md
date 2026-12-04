# Check the selected ordinary binding at the workflow handoff

The hosted decision and apply commands described here are historical. Current Land operation is the [read-only PR queue and manual owner merge](../README.md#inspect-the-open-land-queue). The [retirement inventory](land-writer-retirement.md) lists the shared readers that still run.

goal: Keep the privileged workflow handoff empty for an ordinary front, including when the decision and snapshot disagree.
touches: .github/scripts/land-decide.sh, .github/scripts/land-decide.test.sh, tasks/819-ordinary-cutover.md, tasks/819-ordinary-handoff.md, ops/runs/2026-12-03/819-ordinary-handoff-builder-1.json
checks: `.github/scripts/land-decide.test.sh`, `gate/review-evidence-test.sh`

## Design

library: Reuse the native queue selection, the snapshot's ordinary pins and the existing jq handoff check.

The ordinary pin includes the PR, owner action, bound review, reviewed and current head and base, and binding digest. A protected front can still produce its existing handoff when another PR has an ordinary pin.

## Remaining owner decision

The handoff compares two local records. Both can be stale by the time a later merge runs. The GitHub PR merge API accepts an expected head. GitHub also documents atomic updates to multiple Git refs with expected prior OIDs. That guarantee covers Git refs. It supplies no transaction over native PR comments, review publications, check results or PR merge state. [PR merge API](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request) · [Git ref transactions](https://docs.github.com/en/graphql/reference/git#updaterefs)

Keep ordinary merges owner-controlled. Before connecting a writer, identify where a typed `/land`, `/hold`, or adverse review takes effect and how that authority orders it with every update to main, including a human merge. A newly delivered notification alone cannot establish that all effective events are present. The authority must consume the same FIFO front, frozen owner and reviewer binding, exact head and base, successful required CI for that pair, and applicable owner and spec controls in one decision at the write. A change or unreadable input must withhold it. An uncertain outcome must be reconciled before a fresh attempt. #821's single writer for replays supplies a different guarantee on the PR branch.

The cutover under #819 still requires a verified empty queue, no in-flight apply, fresh approvals, and preserved adverse history. #856 remains open until a supported write boundary can enforce these conditions.
