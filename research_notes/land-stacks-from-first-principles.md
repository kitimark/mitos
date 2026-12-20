# Land for GitHub stacks, from first principles

Status: the owner approved this design on 20 Dec 2026, and the PR that adds this note implements
it in `.github/scripts/land-command/land.py`, with tests in `test_land.py`. It changes trust
infrastructure and agent rules, so the owner merges it. It is an alternative to the plan in #1288,
#1289, #1290 and #1291, which it shrinks rather than replaces. Not done yet: the scope in the
`mitos-pr land` preview, and a Lean model of the decisions; the Python decisions have exhaustive
or scenario tests instead.

## 1. What goes wrong today

Land (`.github/scripts/land-command/land.py`) treats a stack as a chain of independent PRs that it
merges one at a time from the bottom. Three rules follow from that, and each blocks the owner:

| Rule in `land.py` | Effect on a stack |
|---|---|
| `read_pr`: a stacked PR whose base is not `main` stops with "not the lowest open PR" | `/land` on the top PR is refused. The owner needs one `/land` per PR, each after the one below merged. |
| `prepare`: a behind PR that shares a stack with another open PR stops | Once `main` moves, Land cannot land any PR of the stack. Replaying one branch would split the stack, and REST has no stack rebase route. |
| one merge per run, then wait for GitHub to restack the next PR | N PRs cost N commands, N CI waits and N restacks, and each restack can race `main` again. |

What the owner actually did shows the gap. The last three stacks all bypassed Land:

| Stack | PRs | Merged | How |
|---|---|---|---|
| 1274 | #1272, #1273 | 19 Dec 16:43:28, both | by hand, one stack merge |
| 1280 | #1278, #1279 | 19 Dec 19:19:08-09 | by hand, one stack merge |
| 1285 | #1282, #1283, #1284, #1286 | 20 Dec 07:41:13-15 | by hand, one stack merge |
| 1159 | #1155, #1158 | 14 Dec 21:38 and 21:57 | Land, two `/land` runs, a manual force-push between |

Stack 1285 in detail, from the PR timelines and check runs:

1. 07:04 `/land` on #1287 merged it, so the stack fell behind `main`.
2. 07:14:28-29 the owner pressed **Rebase stack**: one `head_ref_force_pushed` on each of the four
   PRs, all four new commits committed by GitHub.
3. 07:15:19-20 the owner enabled auto-merge on the top PR #1286. GitHub recorded
   `auto_squash_enabled` on all four PRs.
4. `gate` passed on each new head (#1283 at 07:30, #1282 at 07:38, #1284 at 07:39, #1286 at 07:40).
5. 07:41:13-15 GitHub merged all four, bottom-up, as four squash commits `70891bb`, `76fe999`,
   `71a0d5c`, `a1f0e8d` on top of `aa2ae99` (#1287).

So GitHub already does the hard part. The open stack 1296 (#1294, #1295) is behind `main` now and
hits the same two refusals.

## 2. What GitHub provides (docs read 20 Dec 2026)

From docs.github.com, *Merging stacked pull requests*, *Stacked pull requests* reference, *Stacked
PR APIs and webhooks*, and the REST pulls and stacks pages:

- Merging a stacked PR merges it and every unmerged PR below it, bottom-up, "as a single
  operation". With squash, "merging n pull requests creates n squashed commits".
- `PUT /pulls/{n}/merge-async` "is the required API for merging stacked pull requests. For a
  stacked pull request, the operation includes all open downstack pull requests." It takes `sha`,
  `merge_method`, `merge_action` and `bypass_rules`, which Land already sends.
- Branch protection is evaluated per PR against the stack base: merging #3 requires #1 and #2 to
  pass checks too. Workflows run for each PR as if it targets the stack base.
- Atomicity is stated twice and inconsistently: the API page says the whole group merges or none
  of it does; the troubleshooting page says a failure part way leaves the lower PRs merged. A
  design must survive the weaker reading.
- **Rebase stack** exists only in the browser. The REST stacks API has list, get, create, add and
  unstack, and GraphQL has no stack mutations. A rebase must be done with Git.
- `bypass_rules` works only on the bottom PR.

Unverified by docs, and answered by the first real stack `/land` (section 7): whether a stack
merge honours `commit_title` and `commit_message` for the lower PRs, and how a partial failure
reads back.

## 3. First principles

1. **The owner authorizes a set of reviewed heads, not a PR number.** A `/land` binds exactly
   the PRs it will merge, each at the head SHA the owner saw, and `main`.
2. **The merge unit is the downstack.** GitHub cannot merge a PR without the PRs below it, so the
   only honest meaning of `/land` on PR *k* is "merge PRs 1..*k* of this stack". A standalone PR is
   a downstack of one. This removes the special cases instead of adding a stack mode.
3. **One merge request per command.** GitHub orders the merges, enforces protection on every PR and
   writes one squash commit per PR. Land should not re-implement ordering, restack waits or a
   multi-step controller.
4. **Land's own writes stay minimal and leased.** The only write besides the merge is bringing the
   stack up to date with `main`, done locally with Git and published with one atomic push, one
   lease per branch.
5. **Readback, not receipts.** Progress is what the stack reads back as merged. A partial merge is
   a prefix, and a fresh `/land` resumes from it with no extra state.

## 4. The design

### Command

`/land` on any open PR of a stack, or on a standalone PR, as today (new, unedited owner comment).
Its scope is the commanded PR *k* and every open PR below it, read from
`GET /stacks?pull_request=k`. PRs above *k* are not merged. Nothing changes for a standalone PR.

The scope is shown in the job summary and in `mitos-pr land <n>` preview (#1251): stack number,
the ordered PRs with head SHAs, and whether a rebase is needed.

### Authorization (pure decision, Lean model, #1289 shrunk)

Inputs: the command comment, the stack read, each scoped PR and its branch, `main`. The request is
valid only if:

- the stack read is complete: one stack, the commanded PR in it once, every member open or
  closed-and-merged, members below *k* that are closed are merged (a closed unmerged PR below *k*
  stops);
- the lowest open PR targets `main`, and each open PR above it targets the branch of the open PR
  below it (the chain GitHub reports, never inferred from branch names);
- every scoped PR is open, not a draft, from this repository, and its branch's last update
  (`activity` API, as `authorization` does today for one branch) is before the comment;
- no scoped PR has a later owner `/hold` or `/land` (today's `visible`, run for each scoped PR).

Output: `Plan { stack, scope: [(pr, branch, head)], main, rebase: bool }`. Theorems: every merged
PR is in `scope`; `scope` is a prefix of the stack's open members; a hold on any scoped PR yields
no plan; adding a PR to the stack after the command cannot enter `scope`.

### Bring the stack up to date (only if the lowest open PR does not contain `main`; #1290 shrunk)

Replay the whole open stack, not only the scope, so that the stack stays linear the way **Rebase
stack** leaves it. Branches above *k* get a rebase but no merge.

For open PRs 1..*n* with heads h₁..hₙ and old bottom base b₀ = merge-base(main, h₁):

```
c₀ = main,  p₀ = b₀
cᵢ = commit-tree(merge-tree --write-tree --merge-base=pᵢ₋₁ cᵢ₋₁ hᵢ) -p cᵢ₋₁   ; pᵢ = hᵢ
```

Each PR becomes one commit carrying only its own changes on top of its rebased parent, which is
what the current single-PR path already does with one `merge-tree`. Any conflict stops the job
before a push. Publish with one command:

```
git push --atomic --force-with-lease=refs/heads/B₁:h₁ ... --force-with-lease=refs/heads/Bₙ:hₙ \
  c₁:refs/heads/B₁ ... cₙ:refs/heads/Bₙ
```

with the Mitos updater App token, as today, then read every ref back. A rejected or uncertain push
stops the job; nothing partial is possible with `--atomic`. A fork in the stack stops, as today.

The App push starts `gate` on every rebased head, as the single-PR replay does now.

### Wait for checks

For every scoped PR, required checks green at its exact (possibly rebased) head, with the existing
35-minute budget and the existing rereads of commands, heads and `main` on every poll. A moved
branch, a moved `main`, a failed check or a hold on any scoped PR stops the job.

### Merge (#1291 collapses to this)

Before the request, reread everything once more (today's `final_checks`, for every scoped PR).
Then one request, unchanged in shape:

```
PUT /pulls/{k}/merge-async  {sha: head_k, merge_method: squash, merge_action: direct_merge, bypass_rules: false}
```

GitHub merges 1..*k*. Poll the request as today.

### Confirm and close issues

Read `GET /stacks/{n}` and each scoped PR. The confirmed result is the longest prefix of `scope`
that reads merged at its planned head, with its merge commit on `main` in order. Theorem: the
confirmed set is a prefix of `scope`. Land reports each PR as merged, or not merged with the
reason, then closes linked issues for each merged PR (today's `close_linked`, per PR).

A partial result needs no recovery state: the merged PRs leave the stack's open set, so a new
`/land` on the same PR plans only the rest.

### Squash messages

`squash_text` strips session links from the commanded PR's message. Whether a stack merge applies
`commit_title`/`commit_message` to lower PRs is unknown. Until the first real stack `/land` shows it, the
authorization step reads every scoped PR's body and stops if any line matches `DROPPED_LINE`,
naming the PR to edit. That keeps the attribution rule without depending on the unknown.

## 5. Why not the alternatives

| Alternative | Why not |
|---|---|
| Keep bottom-up, one PR per run (today, and #1291) | N commands and N CI waits; each restack races `main`; depends on whether a `GITHUB_TOKEN` merge starts CI on the next PR; needs reconcile logic GitHub already does. |
| One run merging bottom-up in a loop | Same restack race inside one job, plus a 45-minute job budget per PR. |
| Enable auto-merge on the top PR (what the owner did by hand) | Agent rules forbid auto-merge; a later `/hold` would need a watcher to disable it; enabling it needs GraphQL. One `merge-async` after Land's own checks is the same merge with the hold check kept. |
| Require `/land` only on the top PR | Loses landing a ready lower part while the top is still in review. Downstack scope covers both. |

## 6. What changes, file by file

| File | Change |
|---|---|
| `land.py` `read_pr` | drop the "not the lowest open PR" stop; the stack chain check moves into authorization |
| `land.py` `authorization`, `command`, `final_checks` | iterate over `scope` |
| `land.py` `prepare`, `publish` | replay the open stack and push atomically with one lease per branch |
| `land.py` `merge`, `confirm_merged` | wait on every scoped head; confirm a prefix from the stack read |
| `tools/PR/` Lean model and `grammar.json` style fixtures | scope selection, replay parent mapping, prefix confirmation, with theorems |
| `docs/land.md`, `references/stacks.md` | `/land` on PR *k* merges its downstack; remove "lowest open PR only" and the manual rebase-before-land steps |

`.github/workflows/land-command.yml` keeps its triggers, permissions, environment and
concurrency group.

## 7. Validation on a real stack (#995)

Stack support only adds behaviour to `/land`: a standalone PR and the bottom PR of an up-to-date
stack take the same path as today. So there is no throwaway test stack and no gate before enabling.
The first real stack the owner lands with `/land` on its top PR is the live check, and any bug it
shows is fixed in a follow-up PR. That run's summary and the PRs' readback answer the open
questions:

1. whether `merge-async` on the top PR with `GITHUB_TOKEN` merges the whole downstack as one squash
   commit per PR;
2. if the stack was behind `main`: whether Land's replay, the atomic push and `gate` on every head
   worked;
3. whether the lower PRs' squash commits take the commanded PR's `commit_message` or their own.

Stale-`sha` and failed-check cases are not set up on purpose; they are checked when they happen.

Evidence so far: after Land merged #1155 with `GITHUB_TOKEN`, GitHub retargeted #1158
(`automatic_base_change_succeeded`, 21:38:15) and a `pull_request` workflow commented 3 minutes
later, so a token merge did start CI on the next PR once. With the downstack design that question
no longer gates landing.

## 8. Effect on the open issues

- #1289 stays, with the scope defined as the downstack of the commanded PR.
- #1290 stays, as the replay and atomic push above.
- #1291 shrinks to one `merge-async` call and prefix confirmation; no per-PR merge loop or restack
  wait.
- #1288's owner experience holds, and also allows `/land` on a middle PR. Its release criterion of
  a reviewed exercise before enabling stack writes is replaced by validation on the first real
  stack (section 7).
