# Land: merges on the owner's /land

How `.github/workflows/land-command.yml` and `.github/scripts/land-command/land.py` behave.
`.github/scripts/land-command/test_land.py` pins them. Which PRs the owner merges is in
`.claude/skills/kitimark-mode/SKILL.md`, What stays with the user.

## Commands

Post `/land` on a PR as the repository owner, in a comment or as the whole text of a submitted review.
A new, unedited owner comment or review starts one job on the trusted default branch. Jobs queue in the concurrency group `land-owner-commands` in the order
GitHub receives them, and concurrent deliveries can arrive out of comment order. A later owner
`/hold` or `/land` on the same PR, in either form, withdraws the earlier command at its next read. For an
immediate stop, disable auto-merge on GitHub too. A merge can beat the next poll.

### Commands in a review

GitHub has no review event that runs `main`'s own workflow: `pull_request_review` runs the PR's copy.
So a review only wakes Land. `.github/workflows/land-review.yml` holds no token and no secret, and its
one job never runs. When it ends, `workflow_run` starts `land-command.yml` from `main`. The run's title
names the PR and the review, and Land treats it only as a pointer. It takes the event, the account, the
file and the branch from GitHub's record of the run, and reads the review again through the API. The
review must be the owner's, say exactly `/land`, be neither edited nor dismissed, and have been submitted
at most ten minutes before the run ended.

- **What counts.** Any submitted review: comment, approval or change request, with or without line
  comments. The text of a line comment never counts. An edit or a dismissal starts nothing, and it
  stops a landing that the review started. A dismissed `/hold` still counts. As with a comment, an edited
  one counts while its text is still `/hold`.
- **The order.** Comments and reviews are ordered by time. Two commands in the same second, one of them a
  review, withdraw each other, so post `/land` again.
- **When nothing starts.** GitHub runs the review workflow from the PR's merge commit, so a PR that conflicts
  with its base, or a stack whose branches do not have `land-review.yml` yet, may start none. A `/hold` in such a review still stops a landing,
  because Land reads the reviews itself. Post `/land` as a comment there.
- **Apps.** Land refuses a comment that an app posted in the owner's name. GitHub does not say whether an app
  submitted a review, so Land cannot refuse that. `.claude/hooks/check-no-merge-command.sh` blocks an
  agent's `/land` in both forms, as far as it reads the command.

### Preview a comment in the terminal

Use a trusted checkout of `main` and an authenticated GitHub CLI. Build with
`lake build mitos-pr` and put `.lake/build/bin` on your PATH. The client always addresses
`github.com/kitimark/mitos`. It accepts one positive decimal PR number. The following
commands read the PR and show its current head and exact comment without posting.

| Preview | Equivalent GitHub comment |
|---|---|
| `mitos-pr land 42` | `/land` |
| `mitos-pr hold 42` | `/hold` |
| `mitos-pr bench 42` | `/bench` (sample) |
| `mitos-pr bench 42 --profile full` | `/bench full` |

Append `--post` once to submit one new comment. Each invocation takes its own preview.
Posting requires two matching reads of an open, non-draft PR within that invocation.
A head can move between invocations or after the final read. If posting is unconfirmed,
inspect the PR before trying again. The client never retries a write. Repeating a
successful invocation with `--post` creates another request, so a second owner
`/land` supersedes the first.

The client uses only PR reads and comment creation through `gh api`. Give it PR read
and issue comment access only. Never give it the updater App token. The receipt confirms
posting only. Check Actions for acceptance and completion. All authority, branch checks,
Git operations and merge decisions stay with trusted Land on `main`.

You can always type the comment directly in GitHub. Use a new comment or review containing the
exact command alone. Surrounding spaces, tabs, CR and LF are allowed. Benchmark requests
neither start nor withdraw Land. Only the [sample benchmark](bench.md) can run on GitHub.
Land requires no Lean installation. Its offline reference in `tools/PR/Commands.lean`
and the trusted Python adapter share the cases in `tools/PRTest/grammar.json`.

## The landing and `conflict` labels

An unfinished `/land` shows on every PR it covers, which is the commanded PR and every open PR below it
in its stack:

- [`landing:queue`](https://github.com/kitimark/mitos/pulls?q=is%3Aopen+label%3A%22landing%3Aqueue%22):
  the PR waits for its turn.
- [`landing:now`](https://github.com/kitimark/mitos/pulls?q=is%3Aopen+label%3A%22landing%3Anow%22):
  its turn started. Land rebases the PR if it is behind `main`, waits for CI and merges it.

`.github/scripts/land-command/label.py` keeps them, without the App token:

- The `mark` job starts on `/land`, outside the queue, and adds `landing:queue`.
- A step at the start of the Land job swaps it for `landing:now`, because only that job knows when its
  turn starts. The step has one minute, and Land goes on if it fails.
- The `unmark` job starts when Land ends, whether it merged, stopped, timed out or was cancelled, and
  removes the label from the same PRs.
- The `hold` job starts on `/hold` and removes the label from the open PRs of the stack.

An open PR that another unfinished `/land` still covers gets that command's label instead of none. When
a running and a waiting `/land` both cover a PR, it shows `landing:now`. The labels can lag or overlap
for some seconds while a job changes them. After a `/hold`, a missing label means that the hold was seen.
Land stops at its next read, and a merge can still get there first.

[Open PRs with the `conflict` label](https://github.com/kitimark/mitos/pulls?q=is%3Aopen+label%3Aconflict)
are the ones whose code conflict stopped Land. When a conflict stops Land, `unmark` puts the label on
the PR that conflicts, which in a stack can be any open PR. Other stops do not add it. A push takes the
label off if the PR's branch then merges cleanly into `main` (`.github/workflows/land-conflict.yml`), and
so does a new `/land` on its stack, because Land checks the PRs again. A PR without the label can still
conflict, because Land looks only at a PR's turn.

The labels are display only: Land never reads them, and a failed label change is a warning in the run
that does not affect the merge. If GitHub is unavailable, a label can stay behind. Remove it by hand.

## When commits change after `/land`

A `/land` covers the commits at the time of the comment or review. A push, a rebase or any other change to the
branch of a PR it covers ends it, and the owner checks the new head and posts `/land` again:

- **While it waits**, `.github/workflows/land-moved.yml` cancels its run, removes `landing:queue` and
  posts the same comment as a stop at its turn. It uses Land's own rule: each branch must be unchanged
  since the command. A `/land` posted after the push stays.
- **While it runs**, Land stops at its next read, disables its own auto-merge, comments and frees the
  queue. The workflow never cancels a running Land job, because that could leave auto-merge enabled.

Land's own push does not end the command it runs. It does end a waiting `/land` on a PR above in the
same stack, whose branch Land replayed. That command stops at its turn, because the workflow ignores
pushes by the Mitos updater App. GitHub can report a Land job as waiting for minutes after it started,
and the workflow once cancelled running landings after their own push (#1607, #1612, #1618 and #1620).
The workflow runs only on a PR with a landing label. If it fails, or the push comes before the label,
Land rejects the command at its turn.

## What a job does

1. It reads the command, the PR, its branch and `main`. The PR must be open, not a draft, and
   based on `main`, unless it is in a GitHub stack. Then its scope is the PR and every open PR
   below it in the stack, bottom-up, and the PRs above it are left unmerged. Each open PR of the
   stack, also one above, must not be a draft, must come from this repository and must target the
   open PR below it, the lowest one `main`.
   Each PR in the scope must have its branch unchanged since the command, and each PR below the
   commanded one must have no session or project link in its body, because a stack merge may not
   use the message Land writes for it. A later owner `/hold` or `/land` on any PR in the scope
   stops the job at its next read.
2. If the stack is behind `main`, Land replays it as **Rebase stack** would. Going up from the
   lowest open PR, a PR keeps its head while the PR below kept its own and its branch contains that
   head (`main` for the lowest). From the first PR that does not, each PR becomes one commit with
   its own changes, its diff from where it left the PR below, on top of the replayed PR below. The
   PRs above the scope are replayed too, so the stack stays linear. Land pushes every replayed
   branch in one `git push --atomic` with the Mitos updater App, each leased to the head the
   command saw. That push starts ordinary PR CI. A conflict, a fork, a missing App token or a
   refused push stops the job before any branch changes. A stack that is up to date needs no push.
   A standalone PR is a stack of one.

### Standalone PRs

A standalone PR belongs to no GitHub stack. Only the trusted workflow acting on the owner's
`/land` may enable auto-merge. Agents may neither post the command nor enable auto-merge. If
auto-merge is on already and Land did not turn it on, Land leaves it alone and stops. If checks are
pending or have not appeared, Land rechecks authorization, branch tips and stack membership, then
requests GitHub squash auto-merge with the candidate head and stack inclusion off. It uses the same
filtered squash message as a direct merge. A PR already green takes the direct path below. If the
request fails because checks finished in the meantime, Land first checks for an existing request or
merge and repeats the checks before submitting directly.

**The owner authorizes the head at the command, not later pushes.** Land holds the queue and polls
every 30 seconds for up to 90 minutes. If the branch moves, Land disables its auto-merge and stops at
the next poll, and the new head needs a new `/land`. GitHub enforces required checks on the head it
merges, so a new head can merge before that poll only if its checks are already green. A green check or an accepted request alone cannot complete
the job. Land verifies the merged PR, its source, target and actual head, and the merge commit
on `main` before closing linked issues.

Land tries to disable its own request on withdrawal, a push, failed required checks, a changed target,
stack membership or `main`, timeout or monitoring failure. If GitHub disables the request,
Land stops. A cancelled job, a stopped runner or an API outage can leave auto-merge on after the job
exits, and GitHub can then still merge the PR. Disable it on the PR if it should not merge.

**The next `/land` turns off what an earlier one left on.** Before it fetches or pushes anything, Land
looks at every open PR of the stack, also at one above the scope. It turns off a squash request that
GitHub says `github-actions[bot]` enabled, because Land is the only workflow here that enables
auto-merge, and reads the PR again to see that it is off. The old request is never reused. If Land
cannot confirm that it is off, or GitHub merged the PR first, Land stops. Land does not touch a request
from anyone else: on a standalone PR it stops the job, and in a stack Land goes on beside it.

### Stacked PRs and direct merges

Even a stack with one open PR follows this path. Standalone PRs already ready to merge use it too.

3. It waits up to 90 minutes for the required checks at the head of every PR in the scope, and for
   every `ci` run on each of those heads to finish, reading the commands and the PRs again each
   time. A push that moves a stacked PR and the branch it targets starts two `ci` runs on its head.
   The newer one cancels the older (`cancel-superseded` in `ci.yml`), which can leave a red `gate`.
   GitHub's merge check reads the newer run, while the check rollup shows only a `gate` that already
   exists (stack 1296). So a red `gate` stops the job only once no `ci` run on the head is going and
   the newest run has no green `gate`. Another failed check, a moved branch, a retargeted PR or a
   moved `main` stops it at once.
4. It requests a squash merge of the commanded PR with `PUT /pulls/{n}/merge-async`
   (`direct_merge`, `bypass_rules` false, `sha` set to the head). For a stacked PR GitHub merges it
   and every open PR below it, bottom-up, one squash commit each, and applies branch protection to
   each. GitHub cancels the request if the head moves. An unreadable answer or a 5xx gets the same
   request again after two and then four seconds, three requests in all, and each repeat first
   reads the PRs back and checks the required checks and the PRs below again. Land polls a pending
   request every 5 seconds for up to 5 minutes. If GitHub fails the request while every planned
   head, `main` and the stack still read back unchanged and nothing merged, Land waits up to ten
   minutes for the commands, heads, stack and checks to pass the same reads as before the first
   request, then asks once more. A second failure stops the job.
5. It counts a merge only after it reads every PR in the scope back as merged at its head, with the
   merge commits on `main` in stack order. If GitHub merged only the lower PRs, the job stops and
   names them, and a new `/land` on the same PR merges the rest. A retarget, a `main` update or a
   hold after the final reads can still race the merge.
6. GitHub does not close the issues a PR links when the job's token merges it, so Land closes each
   open issue of this repository that GitHub lists as closed by a merged PR, as completed. If it
   cannot read that list or close an issue, the run still succeeds, and a warning in its log and
   summary names what to close by hand.

The log and the PR comment hold no text from GitHub's answers, only the HTTP status, the result
name and the request's UUID.

## Retrying GitHub reads

Land's REST GET helper, and its GraphQL read of a PR's history and reviews, allow up to six attempts
for timeouts, HTTP 408, 429 and 5xx. Other failures keep the four-attempt limit. Before each retry
it waits 2, 4, 8, 16 or 32 seconds, with independent jitter of up to 20% either way. The Actions log
shows each failed attempt, the delay before another try and which attempt recovered. The log omits query
strings and response bodies. This policy leaves push confirmation and merge requests unchanged.

## When it stops

Land posts a comment on the PR with the Actions run link and the next step, and writes the same
guidance to the job summary first. A stopped runner, an unavailable GitHub or an unreadable
command history can prevent the comment. After an unconfirmed outcome, read the PR and the
Actions log before posting another command.

If the checks need more than 90 minutes, the comment says that Land timed out. The checks keep
running. Once they pass, post `/land` again. If `main` has not moved, Land uses those checks and
pushes nothing.
