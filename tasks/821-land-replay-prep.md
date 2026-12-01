# Prepare the Land-only replay evidence for #821

goal: Check the local Land replay path and record the hosted evidence required to retire the updater.
statement: none (offline integration fixtures)
touches: gate/snapshot-test.sh, gate/workflow-pins-check.py, this file, ops/runs/
checks: snapshot-test.sh, land-decide.test.sh, land-apply.test.sh, workflow-check.py, workflow-pins-test.sh, rebase-prs.test.sh, clear-needs-rebase.test.sh

## Offline checks

`gate/snapshot-test.sh` feeds GitHub-shaped reads and local commits through `mitos-gate snapshot` and `mitos-gate land`. The replay fixture starts with one behind PR, an existing authorization and a green check. It checks the one pinned replay plan, then presents a force-push of that replay with the old green check and a stale `needs-rebase` label. An old green or pending replay check results in an idle plan. The fresh green check produces a merge plan pinned to the replayed head and base. Its force-push row supplies the shared actor as fixture data.

The existing `.github/scripts/land-decide.test.sh` covers the plan and replay bundle handoff. `.github/scripts/land-apply.test.sh` covers the one leased push to a local remote and the one exact-head merge request to a fake API. The existing snapshot conflict fixture checks the conflict answer.

Keep `.github/scripts/rebase-prs.test.sh` and `.github/scripts/clear-needs-rebase.test.sh` as the reference for the current opt-outs, conflict labeling, and stale-label cleanup. The updater limits its dispatch to one eligible PR and leaves conflicts visible. Cleanup uses the current PR head and current base and preserves unrelated labels. A replacement needs an actionable conflict report and a disposition for existing `needs-rebase` labels and `no-auto-rebase` opt-outs. Label-triggered CI also serves other labels, including `spec-approved`.

`gate/workflow-pins-test.sh` exercises the decoded workflow contract. The current inventory has four trusted app mint sites. Land uses contents and workflows write for the replay path. `land-protection.yml` uses administration read. `record.yml` uses statuses write and must remain required when the updater is retired. `update-prs.yml` also has contents and workflows write, plus pull-requests write. The cleanup uses GitHub's workflow token for pull-requests write. Preserve the retained mint scopes and reject extra mint sites through the existing pin checker. [Workflow token inventory](https://github.com/kitimark/mitos/blob/2d8b5078f25113574a0a351c83a35f703b7218ed/gate/MitosGate/Workflow/AppTokenPins.lean)

## Public receipts rechecked

I inspected the eight PRs merged after #815 and through the merge of #839 on December 1, 2026 UTC. In the three replay cases below, the branch activity actor was `mitos-pr-updater[bot]` (GitHub account ID `353694240`). Each Land `apply` log named the PR, old head, base and replay SHA and recorded a successful push that matched the activity row. The green `gate` completed after that push. The later Land `apply` merge plan named the same checked SHA and returned the PR's merge commit. The legacy updater was dispatched for each PR between the push and the merge and reported the named PR was already up to date. [Land run history](https://github.com/kitimark/mitos/actions/workflows/land.yml) · [Updater dispatch history](https://github.com/kitimark/mitos/actions/workflows/update-prs.yml)

| PR | Force-push UTC and replayed head | Land push | Updater dispatch UTC | Green gate UTC | Land merge |
| --- | --- | --- | --- | --- | --- |
| [#808](https://github.com/kitimark/mitos/pull/808) | 07:44:38 · [5ec11a7](https://github.com/kitimark/mitos/commit/5ec11a76b087d266e4d639f800d3b19c5681f28f) | [apply](https://github.com/kitimark/mitos/actions/runs/46600176872/job/142481350935) | [07:45:18](https://github.com/kitimark/mitos/actions/runs/46600965723/job/142481777667) | [07:57:48](https://github.com/kitimark/mitos/actions/runs/46600882170/job/142487598613) | [apply](https://github.com/kitimark/mitos/actions/runs/46602727818/job/142488261284) |
| [#795](https://github.com/kitimark/mitos/pull/795) | 13:04:35 · [ae8b849](https://github.com/kitimark/mitos/commit/ae8b84970ad5898d85c07662cda664b2e8d025c0) | [apply](https://github.com/kitimark/mitos/actions/runs/46652240537/job/142660184759) | [13:05:20](https://github.com/kitimark/mitos/actions/runs/46652688012/job/142660795027) | [13:15:57](https://github.com/kitimark/mitos/actions/runs/46652583875/job/142667015347) | [apply](https://github.com/kitimark/mitos/actions/runs/46654514925/job/142668040842) |
| [#826](https://github.com/kitimark/mitos/pull/826) | 17:40:16 · [6035f6b](https://github.com/kitimark/mitos/commit/6035f6b33287039ab8bfe73b78e5d1275eb90a81) | [apply](https://github.com/kitimark/mitos/actions/runs/46705473309/job/142851386023) | [17:40:40](https://github.com/kitimark/mitos/actions/runs/46705932214/job/142851946981) | [17:53:38](https://github.com/kitimark/mitos/actions/runs/46705878278/job/142860745415) | [apply](https://github.com/kitimark/mitos/actions/runs/46708450166/job/142862133125) |

The other five checked heads came from an owner-account push or branch creation. The Land `apply` jobs for #783, #827 and #832 performed only their merges. The bounded search yielded no behind PR with a Land replay and zero updater dispatches. [#783](https://github.com/kitimark/mitos/pull/783) · [#827](https://github.com/kitimark/mitos/pull/827) · [#832](https://github.com/kitimark/mitos/pull/832) · [#840](https://github.com/kitimark/mitos/pull/840) · [#839](https://github.com/kitimark/mitos/pull/839)

## Evidence required before removal

- Observe a naturally occurring behind PR under the existing owner authorization and a separately owner-approved observation window. Record the PR, repository and branch, original PR head and base SHA, and the evidence that the original head was behind.
- Match the first-attempt Land `apply` push plan and successful outcome to one branch activity row. Keep its full before and after SHAs, the pinned base, the actor login and account ID, timestamps, and Land run and job links. Both writers use the same app. The actor identifies the account and the `apply` receipt identifies the workflow.
- Match the replay SHA to a completed successful GitHub Actions `gate` after the push. Record the check ID, CI run and job, and completion timestamp. Match the same SHA to the later Land `apply` merge plan, its successful outcome, and the PR's merged state and resulting main SHA.
- Review the legacy updater's dispatch history over the entire observation window, from the behind state through merge. Include overlapping or queued runs and their named PR inputs. A dispatch targeting the candidate, incomplete history, or missing workflow attribution leaves the acceptance evidence open.
- Verify the conflict notification reaches the PR owner and decide how to handle existing labels and opt-outs before retiring the legacy writers. Keep the #822 in-flight exception unavailable until the owner has evidence that only Land can routinely push a replay as the app. [#821](https://github.com/kitimark/mitos/issues/821) · [#822](https://github.com/kitimark/mitos/issues/822)
