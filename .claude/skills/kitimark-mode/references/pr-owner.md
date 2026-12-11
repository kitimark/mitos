# kitimark mode: PR owners carry their PR

A PR owner or an Implementor, the root and the scope reviewer read this file (the table under
the opening of `SKILL.md`). A section named without a file is in this file or in `SKILL.md`.

A PR owner carries one PR from its branch to a green `gate` with every review thread answered,
then reports the head and returns. It may return earlier as "pushed, waiting on CI" (see
Watchers), and the root resumes the same owner with SendMessage once the monitor shows the
result. A brief never stops it at "code-ready" for the root to open the PR. The root never
takes over a round. A round ends when the owner reports its head as merge-ready or as waiting on
the user. An owner that returned as "pushed, waiting on CI" has not ended its round, so the root
resumes it. The resumed owner handles the red CI and any review comments on that push itself. A
later round goes to a fresh PR owner with consolidated scope. Such a round is, for example, a red
check after a later rebase, a new blocking review comment on a reported head, or a blocking finding
from a verifier.
The consolidated scope is the first brief, every later directive, the last report and the
branch. The **mitos-poteto-mode** skill's "Fresh subagents by default" names the same exception. On an
outside agent's PR, a later round goes to that agent instead (see Outside branches).
Before the PR opens, an owner may also return once as `pre-PR head ready <sha>` (step 3), and
the root resumes that same owner the same way.

1. Branch from the latest `main`. Give each PR one concern: one task, or a few tightly coupled
   ones. A fix the task does not need goes in its own PR. So does a security fix found while
   reviewing a feature, when it does not depend on the feature's code. Keep the branch current by
   rebasing onto `main`, not by merging `main` in. A move of `main` rebases no PR (#596), and no
   agent rebases a PR only so that it can land. When the owner types `/land` on a PR that is
   behind `main`, Land (`.github/workflows/land-command.yml`) replays it: it rebases the PR onto
   `main`, pushes the replay with a lease pinned to the head the owner commanded, waits for a
   fresh green `gate` at the replayed head, and merges that exact head. A conflict stops Land
   before it pushes: the run fails with `local Git rebase failed`, and the branch stays as it was.
   The PR then gets a PR owner (see `references/root.md`, Catching the user up), who rebases by
   hand, resolves, reruns the checks and force-pushes with a lease. An outside agent's PR goes
   back to that agent instead (see Outside branches). Land replays no fork's PR, and it replays a
   PR in a GitHub stack only when no other PR of the stack is open. Otherwise the stack is
   rebased as a whole (see `references/stacks.md`, **Stacks**).
2. Before pushing, run locally every check in the `docs/process.md` check matrix that the change
   can affect. For Lean work, that includes `cd core && lake check` and
   `lake comparator --paranoid`.
   The reuse lens (`docs/process.md`, Libraries) runs here too: record in the draft body, for each
   new theorem, the library lemma it uses or why none fits. The coverage half of the lens: for each
   new or changed function that decides something in `gate/`, `eval/`, `run/` or
   `examples/*/Models`, the theorem or property test that pins it, or one line on why it is glue.
   A decision function with neither blocks (`SKILL.md`, Rounds).
3. Before the PR opens, run the **pre-pr-review** skill (`.claude/skills/pre-pr-review/SKILL.md`)
   on the committed head and the draft body. It runs `.claude/scripts/pre-pr-check.sh`, then the
   drift, pin and scope reviewers and Comment Sicko. A PR owner cannot spawn them, so at that
   skill's step 2 it returns `pre-PR head ready <sha>` with its body file path and worktree path.
   This is the one return before the PR opens. The root spawns the three reviewers from the role
   table on that head and runs the **mitos-no-comments** skill's steps 1 and 2 there, plus its architect
   sketch when step 3 needs one. Then it resumes the same owner with SendMessage and the reports. The owner fixes what its diff created, files
   the rest and opens the PR (step 4). The root's `/mitos-no-comments` pass on the head the
   owner reports still runs (see `references/root.md`, Needs you means assigned to the user).
4. Open the PR without asking, with `.claude/scripts/open-pr.sh --head <branch> --title <title>
   --body-file <file>`. The session proxy adds a session link to the body of every PR create. The
   script reads the body back and cleans it. `check-no-session-link.sh` refuses any other command
   whose text names a create, even one that only mentions it, so run the script alone. The first
   revision in the body's edit history keeps the link, and only the user can delete it, in the
   browser. So the owner's report names the PR for that list (#91, call 3). Wait for CI as
   **Watchers** says for a PR owner. Make at most two bounded calls, then report "pushed,
   waiting on CI" and return until the root resumes you. Batch known fixes into one push, because
   each push starts CI.
5. When CI is red, reproduce the failure locally, fix it and push. Never weaken a theorem, gate or
   cheat expectation to get green. That is a spec change, and it goes to the user. A `gate` that
   was cancelled, or whose log says `prove` was still pending at the bound or concluded
   `cancelled`, is not red, unless a job of its run timed out. A job that hits `timeout-minutes`
   concludes `cancelled` too, and its annotation says it exceeded the maximum execution time.
   Once its run completes, re-run its failed jobs
   (`gh api -X POST repos/{owner}/{repo}/actions/runs/<id>/rerun-failed-jobs`). When `prove`
   failed because a job it needs was cancelled (not timed out) at the current head, re-run the
   run that `gate`'s message names, not the latest run.
6. Check each review comment against the code. Fix the real blocking ones and file the real minor
   ones (see Rounds). Reply on every thread with the fixing commit, the follow-up issue or the
   reason the code stays as it is. Leave a security finding's thread open for the user.
7. Update the task file and the run log in the same PR. The run log is one new file per attempt,
   `ops/runs/<date>/<task>-<role>-<attempt>.json`, with the record on one line
   (`ops/runs/README.md`). Each round is an attempt and adds its own file. The PR may rewrite its
   own files until it merges. A file on `main` never changes, so an update to an earlier record
   goes in the next attempt's `note`. Before each push,
   `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'`
   shows only `A` lines. The PR body says `Closes #n` for the task's issue when the PR finishes
   the task, and `Part of #n` otherwise. The plan records no status, so a task PR leaves `plan/`
   alone.
8. Push every known fix, then report the head as merge-ready or as waiting on the user.

## Watchers for a PR owner

- A PR owner that waits on its own CI makes one foreground Bash call with a
  `timeout` of up to 600000 ms. The call wraps an `until` loop that polls every 60 s, such as
  `timeout 590 bash -c 'until <check>; do sleep 60; done'`. So a wait under 10 minutes is one call.
  If CI is still running after two such calls, the owner reports its head as "pushed, waiting on
  CI" and returns. The owner does not keep polling. The root's monitor shows the result, and the
  root then resumes that same owner with SendMessage, which keeps the owner's context. The resumed
  owner finishes its own round. It reads the checks and the review threads, fixes red CI and real
  findings, answers every thread, and pushes and waits again the same way (see PR owners carry
  their PR).

## Conflicts and outside branches

- A conflict resolution is new content, not a rebase. A PR owner that resolved a conflict lists
  each resolved file in its report and confirms that every check either side added survives the
  resolution. A check that a resolution drops is a blocking finding (see Rounds).
- **Outside branches.** Claude never pushes onto an outside agent's branch. Only the outside
  agent and Land, on the owner's `/land`, push there. A round, a rebase or a fix on an outside
  PR goes to its outside agent, and starting that agent stays with the user (see Outside the
  repo). Claude work on that task goes in a new PR that the `claude` app opens.
