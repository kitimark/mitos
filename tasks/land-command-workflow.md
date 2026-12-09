# Land a pull request on the owner's command

goal: A new native owner `/land` on a Mitos PR targeting main updates the source if behind, waits for GitHub's required checks and requests a normal rebase merge for the candidate SHA.
touches: README.md, docs/process.md, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, .github/workflows/land-command.yml, .github/workflows/land-one-shot.yml, .github/scripts/land-command/land.py, .github/scripts/land-command/test_land.py, .github/scripts/land-once/land.py, .github/scripts/land-once/test_land.py, gate/land-command-test.sh, gate/land-native-one-shot-test.sh, labs/land-native/README.md, tasks/land-command-workflow.md, ops/runs/2026-12-05/land-command-workflow-builder-1.json
checks: bash gate/land-command-test.sh, workflow pins, pre-PR review and PR CI.

## Operation

Post `/land` as the personal repository owner. GitHub queues eligible jobs in the order they reach the concurrency group, up to 100 pending. Concurrent deliveries can arrive out of comment order. An original comment starts one job on the trusted default branch. A queued job binds its source to branch activity preceding the comment and uses current main when its turn starts. A visible later `/hold` or `/land` stops the earlier request at its next command read.

Land rebases a behind Mitos branch locally. It uses the existing updater App with contents write on Mitos for the push leased to the original source SHA. This push triggers ordinary PR CI. A missing App credential or refused push stops the job. A contributor must rebase a behind fork in its own repository. An up-to-date source needs no App token. A conflict, branch movement, failed check or expired wait stops that job. A PR in a GitHub stack lands only as the stack's lowest open PR, and Land replays it only when no other PR of its stack is open.

Land requests the merge with `PUT /pulls/{n}/merge-async`: rebase, `direct_merge`, `bypass_rules` false, and `sha` set to the candidate. It is the route GitHub requires for stacked PRs and the one agents use. GitHub enforces protections when it runs the request, and cancels the request if the head moves. Land polls the request every 5 seconds for up to 5 minutes, until it is merged or failed. A retarget, main update or hold after the final reads can still race the merge. After an unconfirmed outcome, inspect the PR and the Actions log before issuing another command.

Before each request, Land reads the owner command, the PR, its branch, main and the PR's stack again. An answer it cannot read, or a 5xx, gets the same request again after two and then four seconds, three requests in all. Before each repeat, Land reads the PR back and stops if the PR has merged. A repeat that finds a request already pending takes it over only when it has the same head, method and action. Any other refusal stops at once. Land counts a merge only after it reads the PR back as merged after the command, at the candidate, with its merge commit on main. The log and the comment hold no text from GitHub's answers, only the HTTP status, the result name and the request's UUID.

GitHub does not close the issues a PR links when the job's token merges it. After a confirmed merge, Land closes each open issue of this repository that GitHub lists as closed by the PR, as completed. When Land cannot read that list or close an issue, the run still succeeds, and a warning in its log and summary names what to close by hand. [Design](land-close-linked-issues.md)

For an actionable failure, look for a Land comment on the PR with the Actions run link and next step. The same guidance goes in the job summary before the comment attempt. A stopped runner, unavailable GitHub or unreadable command history can prevent delivery.
