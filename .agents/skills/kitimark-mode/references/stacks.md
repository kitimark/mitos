# kitimark mode: Stacks

The root, and a PR owner or an Implementor whose PR is in a stack, read this file (the opening of
`SKILL.md` points here). A section named without a file is in this file or in `SKILL.md`.

- PRs that build on each other form a GitHub stack, not a base-branch chain retargeted by hand.
  A chain that exists anyway, such as #73 on #62's branch, gets no replay from Land, because Land
  takes only PRs based on `main` or in a GitHub stack. When its base merges, the root
  gives it to a PR owner, except an outside agent's PR, which goes back to that agent (`references/pr-owner.md`,
  Outside branches). The owner retargets it to `main`. Then the owner
  runs `.claude/scripts/restack.sh start --old-base <commit> <branch>` and `restack.sh push`, which
  starts `gate` against `main`. The commit is the parent of the branch's own first commit, not the
  base branch's last tip, which Land may have replayed since. These
  sessions block GraphQL. `gh stack submit` and `gh stack link` find and open PRs over GraphQL, so they fail here. Open each PR with `.claude/scripts/open-pr.sh` instead
  (step 4 of PR owners carry their PR in `references/pr-owner.md`, plus `--base <branch>`). Open the bottom one on `main` and
  each next one on the branch below it. Then make the stack with
  `gh api -X POST repos/{owner}/{repo}/stacks -H "X-GitHub-Api-Version: 2026-03-10"
  -F 'pull_requests[]=<bottom>' -F 'pull_requests[]=<next>'`, one `-F` per PR, bottom to top. That
  sends the body field `pull_requests`, a list of 2 to 100 PR numbers.
- When a stack's bottom PR merges, GitHub rebases the rest of the stack and retargets the next PR
  to `main`. So nobody retargets or force-pushes a stacked PR to follow its parent. An owner
  `/land` on a stacked PR merges that PR and every open PR below it with one `merge-async` request,
  one squash commit each (`docs/land.md`).
  If the stack is behind `main`, Land first replays the whole stack and pushes every branch in one atomic, leased push, so nobody rebases a stack only so
  that it can land. A handoff may ask the user to `/land` the highest PR of a stack whose PRs all
  have a green `gate`, or a lower one to land only the PRs up to it. Either way no open PR of the stack may
  be a draft (`references/pr-owner.md`, Draft until it can land). A conflict stops Land before
  it pushes. Then the stack's owner rebases the whole stack, or the root gives it to a PR owner,
  as it would a PR whose Land run stopped on a conflict.
  A stack that holds an outside agent's PR never goes to a Claude PR owner, because the push
  below names every branch. A stack of only that agent's PRs goes back to that agent, and a
  mixed one waits on the user. Claude never stacks a PR with an outside agent's PR.
  Rebase and push the stack with `.claude/scripts/restack.sh start <bottom> <next>...`. It replays
  each branch's own commits onto the branch below and stops on a conflict. Resolve it, run
  `git rebase --continue`, then `restack.sh continue`. Rerun the checks, then `restack.sh push`
  pushes every branch in one atomic push, each leased to its tip at the start. Never use
  `gh stack rebase` or `gh stack push`, whose leases and push do not have those properties.
- Land merges a stack bottom-up in one request. Each PR it merges needs its own green `gate` at its
  head, as for any PR, and Land waits for all of them.
- An agent merges a stacked PR with the asynchronous endpoint, because the legacy `/merge` route
  cannot merge a stack. The command is `gh api -X PUT repos/{owner}/{repo}/pulls/<pr>/merge-async
  -H "X-GitHub-Api-Version: 2026-03-10" -f merge_method=squash -f merge_action=direct_merge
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
- An agent never merges a mid-stack PR to land the ones below it. Merging a stacked PR merges every
  open PR below it too, whether or not they are ready. So a PR above one that waits for the user (a
  label or a merge) waits as well. Only the owner's `/land` merges a downstack.
