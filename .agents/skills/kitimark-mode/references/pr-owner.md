# kitimark mode: PR owners carry their PR

Follow `docs/process.md` from issue through verification. One implementer owns failures
and replies, including on outside PRs. Never call your own work independently reviewed.

1. Branch from the latest `main`. Give each PR one concern: one task, or a few tightly coupled
   ones. A fix the task does not need goes in its own PR. So does a security fix found while
   reviewing a feature, when it does not depend on the feature's code. Keep the branch current by
   rebasing onto `main`, not by merging `main` in. A move of `main` rebases no PR (#596), and no
   agent rebases a PR only so that it can land. When the owner types `/land` on a PR that is
   behind `main`, Land (`.github/workflows/land-command.yml`) replays it: it rebases the PR onto
   `main` and pushes the replay with a lease pinned to the head the owner commanded.
   On a standalone PR with pending checks, Land enables GitHub squash auto-merge. A later push
   to a PR that a `/land` covers ends that command, waiting or running. Before pushing, check for
   the `landing:queue` and `landing:now` labels, and tell the owner that the new head needs a new
   `/land`. A conflict stops Land
   before it pushes: the run fails with `local Git rebase failed`, and the branch stays as it was.
   The PR then gets a PR owner (see `references/root.md`, Handing over to the owner), who rebases by
   hand, resolves, reruns the checks and force-pushes with a lease. An outside agent's PR goes
   back to that agent instead (see Outside branches). Land replays no fork's PR. For a PR in a GitHub stack, Land
   replays the whole stack and merges the PR with every open PR below it (see
   `references/stacks.md`, **Stacks**).
2. Before pushing, run locally every check in the `docs/process.md` check matrix that the change
   can affect. For Lean work, that includes `cd core && lake check` and
   `lake exe mitos-gate core --paranoid`.
   Prefer existing lemmas. Check coverage of changed decisions as described in
   `docs/process.md`, Libraries. No proof-search report is needed.
3. Review the committed diff and draft PR body. Use **pre-pr-review** or specialist
   help where useful. Keep required independent model review, by another agent in the same
   session (`docs/process.md`, Trusted changes).
4. Open the PR without asking, with `.claude/scripts/open-pr.sh --head <branch> --title <title>
   --body-file <file>`. The session proxy adds a session link to the body of every PR create. The
   script reads the body back and cleans it. `check-no-session-link.sh` refuses any other command
   whose text names a create, even one that only mentions it, so run the script alone. The first
   revision in the body's edit history keeps the link, and only the user can delete it, in the
   browser. So the owner's report names the PR for that list (#91, call 3). Batch known fixes into one push.
5. When CI is red, reproduce the failure locally, fix it and push. Never weaken a theorem, gate or
   cheat expectation to get green. That is a spec change, and it goes to the user. A `gate` that
   was cancelled, or whose log says `prove` was still pending at the bound or concluded
   `cancelled`, is not red, unless a job of its run timed out. A job that hits `timeout-minutes`
   concludes `cancelled` too, and its annotation says it exceeded the maximum execution time.
   Once its run completes, re-run its failed jobs
   (`gh api -X POST repos/{owner}/{repo}/actions/runs/<id>/rerun-failed-jobs`). When `prove`
   failed because a job it needs was cancelled (not timed out) at the current head, re-run the
   run that `gate`'s message names, not the latest run. The one exception is a run that a newer run on
   the same head cancelled (`cancel-superseded` in `ci.yml`). Leave it and read the newer run's `gate`.
6. Check each review comment against the code. Answer every thread and leave security
   findings open for the owner. Keep `Closes #n` for finished work or `Part of #n` otherwise.
   Check every required result on the exact head.

## Conflicts and outside branches

- A conflict resolution is new content, not a rebase. A PR owner that resolved a conflict lists
  each resolved file in its report and confirms that every check either side added survives the
  resolution. A check that a resolution drops is a blocking finding (see Rounds).
- **Outside branches.** Claude never pushes onto an outside agent's branch. Only the outside
  agent and Land, on the owner's `/land`, push there. A round, a rebase or a fix on an outside
  PR goes to its outside agent, and starting that agent stays with the user (see Outside the
  repo). Claude work on that task goes in a new PR that the `claude` app opens.
