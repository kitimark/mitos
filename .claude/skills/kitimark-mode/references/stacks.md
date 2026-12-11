# kitimark mode: Stacks

The root, and a PR owner or an Implementor whose PR is in a stack, read this file (the table under
the opening of `SKILL.md`). A section named without a file is in this file or in `SKILL.md`.

- PRs that build on each other form a GitHub stack, not a base-branch chain retargeted by hand.
  A chain that exists anyway, such as #73 on #62's branch, gets no replay from Land, because Land
  takes only PRs based on `main`. When its base merges, the root
  gives it to a PR owner, except an outside agent's PR, which goes back to that agent (`references/pr-owner.md`,
  Outside branches). The owner retargets it to `main`. Then the owner
  rebases and pushes it the way the next bullet does for a stack's bottom branch. So the push
  starts `gate` against `main`, and the pinned lease refuses the push if anyone else pushed in
  between. Its old base is
  the parent of its own first commit, not the base branch's last tip, which Land may have
  replayed since. These sessions block GraphQL. `gh stack submit` and `gh stack link` find and open
  PRs over GraphQL, so they fail here. Open each PR with `.claude/scripts/open-pr.sh` instead
  (step 4 of PR owners carry their PR in `references/pr-owner.md`, plus `--base <branch>`). Open the bottom one on `main` and
  each next one on the branch below it. Then make the stack with
  `gh api -X POST repos/{owner}/{repo}/stacks -H "X-GitHub-Api-Version: 2026-03-10"
  -F 'pull_requests[]=<bottom>' -F 'pull_requests[]=<next>'`, one `-F` per PR, bottom to top. That
  sends the body field `pull_requests`, a list of 2 to 100 PR numbers.
- When a stack's bottom PR merges, GitHub rebases the rest of the stack and retargets the next PR
  to `main`. So nobody retargets or force-pushes a stacked PR to follow its parent. GitHub does
  not rebase a stack when `main` moves ahead, and neither does Land. Land merges a stack one PR at
  a time from the bottom, and it squash-merges each one. A squash leaves GitHub to replay the
  remaining PRs' own commits onto the new `main`. If that replay conflicts, the next PR's owner
  rebases it. It takes only the stack's lowest open PR, and it replays that PR only
  when no other PR of the stack is open, because a replay of one branch would split the stack. So
  a catch-up may ask the user to `/land` a stack's lowest open PR once the stack is up to date
  with `main` and that PR's `gate` is green, and never a PR above it. When `main` moves ahead of a
  stack, its owner rebases the whole stack, or the root gives the stack to a PR owner, as it would
  a PR whose Land run stopped on a conflict. It is not yet known whether GitHub starts CI on the
  next PR when Land, not a person, merged the bottom one (`tasks/970-land-merge-async.md`,
  revisit_when). If that PR shows no `gate` run at its new head, say so in its catch-up.
  A stack that holds an outside agent's PR never goes to a Claude PR owner, because the push
  below names every branch. A stack of only that agent's PRs goes back to that agent, and a
  mixed one waits on the user. Claude never stacks a PR with an outside agent's PR.
  Fetch first. Then, for each branch, note its remote tip (`git rev-parse origin/<branch>`) and
  its base. The base is the branch below it, or `origin/main` for the bottom one. Note the base's
  `git rev-parse` before any rebase. Check that each local branch contains its noted tip
  (`git merge-base --is-ancestor origin/<branch>
  <branch>`). If one does not, reconcile it first, because the pinned lease would let the push
  drop the commits it lacks. Then rebase bottom-up with
  `git rebase --onto <new-base> <old-base> <branch>`. The new base is `origin/main` for the bottom
  branch and the rebased branch below for the others. This way, each branch replays only its own
  commits, even when a conflict changed its parent's patch. Then push every branch of the stack in
  one `git push --atomic
  --force-with-lease=<bottom>:<old-tip> --force-with-lease=<next>:<old-tip> ... origin <bottom>
  <next> ...`. Name each branch, because a bare `git push` pushes only the current one. Pin each
  lease to the noted tip, because a bare `--force-with-lease` checks against whatever a later
  fetch, perhaps from another worktree, put in `origin/<branch>`. Do the rebase and the push with
  plain git, not `gh stack rebase` and `gh stack push`. `gh stack push` fetches before it pushes,
  so its leases are not the noted tips. Also, gh-stack v0.0.8 does not push atomically. The
  **Rebase stack** button does this on the server, but only in the browser. The REST API has no
  route that rebases a stack.
- Merge a stack bottom-up, one PR at a time. Each PR needs its own green `gate` at its head before
  its turn, as for any PR.
- An agent merges a stacked PR with the asynchronous endpoint, because the legacy `/merge` route
  cannot merge a stack. The command is `gh api -X PUT repos/{owner}/{repo}/pulls/<pr>/merge-async
  -H "X-GitHub-Api-Version: 2026-03-10" -f merge_method=rebase -f merge_action=direct_merge
  -f sha=<head>`. `direct_merge` keeps a merge queue out of the merge. The endpoint answers `202`
  for a new request, and `409` when a request is already pending. On a `409`, `gh` exits 1 but
  still prints the body. It answers `200` when the PR has already merged or is already queued, and
  `400` (`failed`) when the PR cannot merge, such as a draft. `202` and `409` carry the request's
  id at `.details.uuid`. A `409` names the request that is already pending. Poll that request only
  if its `.details.expected_head_sha`, `merge_method` and `merge_action` are the ones you sent.
  Otherwise, stop and report the mismatch. Poll `GET
  repos/{owner}/{repo}/pulls/<pr>/merge-async/<uuid>` until `.status` is no longer `pending`.
  `merged`, `failed` (with the reason at `.details.message`) and `enqueued` are final. `enqueued`
  means only that a merge queue took the PR. Read the PR back and check for `merged` before you
  call it landed.
- Never merge a mid-stack PR to land the ones below it. Merging a stacked PR merges every open PR
  below it too, whether or not they are ready. So a PR above one that waits for the user (a
  label or a merge) waits as well.
