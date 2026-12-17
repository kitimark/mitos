# Land: merges on the owner's /land

How `.github/workflows/land-command.yml` and `.github/scripts/land-command/land.py` behave.
`gate/land-command-test.sh` pins them. Which PRs the owner merges is in `CLAUDE.md`, What stays
with the user.

## Commands

Post `/land` on a PR as the repository owner. A new, unedited owner comment starts one job on the
trusted default branch. Jobs queue in the concurrency group `land-owner-commands` in the order
GitHub receives them, and concurrent deliveries can arrive out of comment order. A later owner
`/hold` or `/land` on the same PR stops the earlier request at its next read of the command.

## What a job does

1. It reads the command, the PR, its branch and `main`. The PR must be open, not a draft, and
   based on `main`. A PR in a GitHub stack lands only as the stack's lowest open PR.
2. If the PR is behind `main`, Land writes one commit on top of `main` with the PR's changes and
   pushes it to the PR branch with the Mitos updater App, leased to the source SHA the command
   saw. That push starts ordinary PR CI. A conflict, a fork, a PR behind `main` that shares its
   stack with another open PR, a missing App token or a refused push stops the job. An
   up-to-date PR needs no push.
3. It waits up to 35 minutes for the required checks at that head, reading the command and the
   PR again each time. A failed check, a moved branch or a moved `main` stops the job.
4. It requests a squash merge with `PUT /pulls/{n}/merge-async` (`direct_merge`, `bypass_rules`
   false, `sha` set to the head). GitHub applies branch protection when it runs the request and
   cancels it if the head moves. An unreadable answer or a 5xx gets the same request again after
   two and then four seconds, three requests in all, and each repeat first reads the PR back and
   checks the required checks and the stack again. Land polls a pending request every 5 seconds
   for up to 5 minutes.
5. It counts a merge only after it reads the PR back as merged at that head. A retarget, a `main`
   update or a hold after the final reads can still race the merge.
6. GitHub does not close the issues a PR links when the job's token merges it, so Land closes each
   open issue of this repository that GitHub lists as closed by the PR, as completed. If it cannot
   read that list or close an issue, the run still succeeds, and a warning in its log and summary
   names what to close by hand.

The log and the PR comment hold no text from GitHub's answers, only the HTTP status, the result
name and the request's UUID.

## When it stops

Land posts a comment on the PR with the Actions run link and the next step, and writes the same
guidance to the job summary first. A stopped runner, an unavailable GitHub or an unreadable
command history can prevent the comment. After an unconfirmed outcome, read the PR and the
Actions log before posting another command.
