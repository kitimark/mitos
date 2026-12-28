# kitimark mode: PR owners carry their PR

Follow `docs/process.md` from issue through verification. One implementer owns failures
and replies. These rules are the same for every agent, from any provider. Never call your own work
independently reviewed.

1. Branch from the latest `main`. Give each PR one concern: one task, or a few tightly coupled ones.
   A small fix that you meet on the way may come along when it touches no path that the user keeps, and
   the body names it. A plugin PR keeps to its brief. Any other fix that the task does not need goes in
   its own PR. To pick up `main`, rebase instead of merging it in, and only when you need what is there:
   Land replays a PR that is behind (`docs/land.md`).
   Before you push, check for the labels `landing:queue` and `landing:now`. A push ends that `/land`,
   so tell the owner that the new head needs a new one. When a conflict stops Land, the PR's owner
   rebases by hand, resolves it, reruns the checks and force-pushes with a lease.
2. Before pushing, run locally the fast checks that are directly about the change
   (`docs/process.md`, What runs where). CI runs the full set.
   Prefer existing lemmas. Check coverage of changed decisions as described in
   `docs/process.md`, Libraries. No proof-search report is needed.
3. Review the committed diff and draft PR body. Use **pre-pr-review** or specialist
   help where useful. Keep required independent model review, by another agent in the same
   session (`docs/process.md`, Trusted changes).
4. Open the PR as a draft without asking, with `.claude/scripts/open-pr.sh --draft --head <branch>
   --title <title> --body-file <file>`, and keep it one until it can land (see Draft until it can
   land). The session proxy adds a session link to the body of every PR create. The
   script reads the body back and cleans it. `check-no-session-link.sh` refuses any other command
   that creates a PR. The first revision in the body's edit history keeps the link, and only the user can delete it, in the
   browser. So the owner's report names the PR for that list (#91, call 3). Batch known fixes into one push.
5. When CI is red, reproduce the failure locally, fix it and push. Never remove or weaken a
   check, a theorem or a cheat expectation to get green. That is a spec change, and it goes to the user. A `gate` that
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

## Draft until it can land

The owner reads "ready for review" as "I can `/land` this now", so a PR is a draft at all other
times. This wins over the pstack files that say to open a PR ready (`playbooks/opening-a-pr.md` and
`worker.md` of poteto-mode). CI runs on a draft as on any PR, and neither switch starts a run.

- **Mark it ready** when all of this holds: `gate` and every other required check are green at the
  exact head, the independent review of a trusted change is done, every thread is answered, the PR
  has no conflict with its base (`mergeable` in `gh api repos/{owner}/{repo}/pulls/<n>`; read a
  `null` again), and nothing else has to happen first, such as an answer from the owner or the
  landing of a PR outside its stack. Being behind `main` is fine, because Land replays the PR.
- **Turn it back to a draft** before you push to it, and as soon as you see a red check (step 5 says
  what is not red), a conflict or an open blocking finding.
- **A stack switches together.** Land refuses a stack while any open PR in it is a draft, even one
  above the PR that the owner commands. So mark its PRs ready once all of them can land and the top
  branch merges into `main` (`git merge-tree --write-tree origin/main <top>`), and turn all of them
  back when one goes back. If the owner wants only the lower ones landed first, mark the whole
  stack ready and name in the report the PRs that can land.
- **A running `/land` comes first.** While any PR of the stack has `landing:queue` or `landing:now`,
  turn none of its PRs back to a draft and add no draft to it, because Land stops on a draft. That
  holds while CI runs again after Land's own push. If you have to push, step 1 applies. Once the
  label is gone, the rules above apply again.
- `/bench` refuses a draft too, and drops its result if the PR switches while it runs, so wait for
  the run to end.

`gh pr ready <n>` marks a PR ready and `gh pr ready <n> --undo` turns it back. A session that blocks
GraphQL uses `gh api -X POST repos/{owner}/{repo}/pulls/<n>/ccr/ready_for_review` and
`.../ccr/convert_to_draft` instead. Read `draft` back from the PR after a switch.

## Conflicts and taking over a PR

- A conflict resolution is new content, not a rebase. A PR owner that resolved a conflict lists
  each resolved file in its report and confirms that every check either side added survives the
  resolution, or says which one went (see Rounds).
- **Taking over a PR.** One agent at a time pushes to a branch, and Land on the owner's `/land`. Any
  agent may take over a PR that another one opened, whatever the provider, when the user or the PR's
  owner hands it over, or when it is stuck: it has a red check, a conflict or an open blocking
  finding, and its owner has not pushed or commented for two hours, the longest that one command of an
  agent may run. Read the landing labels first (step 1). Then say in a comment on the PR that you take
  it over, and push with a lease on the tip that you read. The PR is now yours to carry. An agent that
  finds such a comment, or whose lease fails, stops pushing to that branch.
