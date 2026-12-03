# Ordinary merge at the point of the write (#856)

goal: Exercise one conditional ordinary merge after the read-only apply check succeeds.
touches: gate/test_land_review_routes.py, gate/test_ordinary_merge_fixture.py, tasks/819-ordinary-cutover.md, tasks/856-ordinary-merge-boundary.md, ops/runs/
must_not_touch: production workflow, apply writer, capture permissions and identities, protected admission, #586
checks: `gate/review-evidence-test.sh`

## What GitHub enforces

The synchronous PR merge endpoint accepts an expected PR head. GitHub evaluates its configured merge rules. The request has no expected base, owner action, review receipt or Land queue revision. GitHub requires its asynchronous endpoint for native stacks. That operation can include open downstack PRs. An accepted request may still be pending, and a queued result only records admission to GitHub's queue. [GitHub PR merge APIs](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request-asynchronously)

A native merge queue tests the proposed merge group against the latest target and work ahead in that queue. Land additionally requires a particular reviewed head, tested base, first valid owner command and current adverse standing. GraphQL's merge and enqueue inputs expose an expected head. Its atomic ref update can compare several Git ref OIDs, but a PR comment, review or check transition does not update such a ref in the same transaction. [Merge queue behavior](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue#how-merge-queues-work) · [PR mutation inputs](https://docs.github.com/en/graphql/reference/pulls#mergepullrequestinput) · [Atomic ref update](https://docs.github.com/en/graphql/reference/git#updaterefs)

## Offline write contract

The test represents one ordinary merge in a synthetic repository. It gives a local authority the current decision from the native workflow reader. The caller samples the authority's revision before invoking `land-apply.sh --check-ordinary-merge`. After success the caller offers the full ordinary pin and merge coordinates from the final native decision. The fixture accepts one PR only. An idle, protected or inconsistent offer cannot match.

Every observation that could change eligibility advances the fixture revision, including loss of evidence and restoration of earlier values. In one SQLite statement a separate connection compares the revision and the candidate, consumes the authorization, and stores the accepted pin as the simulated merge receipt. Refusal changes no row. Competing callers and a client that loses the reply can inspect the same durable result. Native Land supplies the eligibility and FIFO decisions. SQLite supplies serialization and durability inside this fixture.

The fixture assumes an authority that participates synchronously in every relevant state change and the merge. A workflow run, polled digest or counter incremented on webhook delivery cannot establish that property for live GitHub comments. The production primitive is still missing. A production design must identify who can enforce both the complete state transition and the protected merge, or bring a proposed policy change to the owner. The ordinary workflow handoff stays empty.

## Cutover acceptance for #819

1. Verify the original opening, review receipt, independent reviewer and complete contributor set, and a distinguishable original owner action with its complete history. Establish that bare `/land` selects one eligible prior PASS at the creation head and that a later effective `/hold` or standing adverse review invalidates it.
2. Identify the operation that enforces the current binding, FIFO front, protections, successful required CI, exact head and base **when the merge takes effect**. Account for pending requests, retries, unconfirmed outcomes and every PR the operation could merge. Require evidence of one authorized result. Reject unreadable or stale state.
3. At the direct cutover, establish an empty queue and no in-flight apply. Preserve the source, reviewer, head and order of unresolved adverse results, including related reopened or recreated work. Exclude historical approvals. Validate the workflow and hook on a genuinely new ordinary PR under separate owner authorization. Keep protected and spec controls in force and defer #820 until every live legacy consumer has been replaced.
