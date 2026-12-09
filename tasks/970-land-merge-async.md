# Land merges through merge-async

goal: The owner's `/land` merges through GitHub's asynchronous merge route, so a stack's lowest open PR lands like any other PR, and a stopped run names the real cause: a stack, a branch that moved after `/land`, or GitHub's refusal.
statement: none (tooling task)
touches: .github/scripts/land-command/land.py, .github/scripts/land-command/report.py, .github/scripts/land-command/test_land.py, tasks/970-land-merge-async.md, tasks/land-command-workflow.md, tasks/land-merge-receipt.md, tasks/land-close-linked-issues.md, .claude/skills/kitimark-mode/references/stacks.md, .claude/skills/kitimark-mode/references/pr-owner.md, .agents/skills/kitimark-mode/references/stacks.md, .agents/skills/kitimark-mode/references/pr-owner.md, .agents/scripts/agents-roster.tsv, ops/runs/2026-12-09/970-land-merge-async-builder-1.json
must_not_touch: .github/workflows/, the job's permissions and tokens, gate/ (LandCommandPins.lean, AppTokenPins.lean, workflow-pins-check.py, LandViewCli.lean, land_local_git.py), docs/process.md, statements.lock, models.lock, core/, eval/cheats/
checks: python3 -IB .github/scripts/land-command/test_land.py (every test but test_workflow locally; CI's gate/land-command-test.sh runs all), python3 .agents/scripts/agents-skills.py check, runlog, pre-PR review and PR CI.
budget: 3 iterations · 4h wall · no Lean build
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

- **#954 and #968.** On #954 ([run 48240064343](https://github.com/kitimark/mitos/actions/runs/48240064343))
  and #968 ([run 48242769935](https://github.com/kitimark/mitos/actions/runs/48242769935)), Land's
  `PUT /pulls/{n}/merge` answered `HTTP 403, ... no safe API message`, because both PRs were in
  GitHub stack 969. The comment then said "GitHub refused the merge. Check the PR state and
  resolve any conflicts or required checks." Neither was the cause. The owner merged #954 with
  the button. Within 4 s GitHub retargeted #968 to `main` and force-pushed its rebased head
  `7d6eade8`. Both events carry the actor `kitimark`, and `ci` ran on that head as a
  `pull_request` event.
- **#971 ([run 48274172118](https://github.com/kitimark/mitos/actions/runs/48274172118)).** The
  owner's `/land` came at 09:46:10, on head `ee6c0bef`. The PR's agent force-pushed `ee6c0bef` →
  `336da080` as `kitimark` at 09:46:34, the same second Land's lease push was refused. Land then
  posted "Land could not confirm the source push. Inspect the branch and run before trying
  again." A second `/land` at 10:00:41 replayed and merged the PR at 10:13:04.
- **Why stacks were kept out.** `tasks/P1-020-land-merge-workflow.md` ("Stacks stay out") kept
  `merge-async` out of Land because "that route merges every open PR below the one named,
  verdict or not". This design keeps that property: Land sends no request while any PR below the
  commanded one is open.
- **Already dead code.** #939 deleted the offline worker (`gate/land_worker.py`). It left the
  checked-replay half of `gate/land_local_git.py` and its test behind, and nothing runs either
  (PR A).
- Related: #822 (FIFO queue and checked replay), #917 (the stop report),
  `.claude/skills/kitimark-mode/references/stacks.md` (the agents' `merge-async` recipe, which
  Land now follows too).

## Design

depth: build. The change is in this PR's diff: `land.py`, `report.py` and `test_land.py`. The
  tests that the design lists as new, adapted or deleted are under fixtures.
revisit_when: (1) Land merges a stack's bottom PR, and the next PR gets no `gate` run at the head
  GitHub rebased. Then owner decision 2 below comes due.
modules:
  - `.github/scripts/land-command/land.py` owns Land's steps. It grows from 475 to about 530 lines
    (+126/−71). The layout stays. `Stack`, `stack_of` and `final_checks` follow `current`.
    `MERGE_REQUEST`, `RESULTS` and `UUID` replace `SAFE_MESSAGES`. `put_merge`, `ours`,
    `confirm_merged` (renamed from `merged_or_open`), `refuse`, `submit`, `await_merge` and `land`
    replace `fixed_length_body`, `submit`, `merged_or_open` and `submit_checked`.
  - `.github/scripts/land-command/report.py` owns the advice for each notice (+4/−3).
  - `.github/scripts/land-command/test_land.py` holds the tests: harness +21/−3, new tests about
    +230, 14 deleted tests and 2 helpers about −185, and adapted tests about ±25.
  - The doc edits are the four `kitimark-mode` reference files, `agents-roster.tsv`, `tasks/land-command-workflow.md`, `tasks/land-close-linked-issues.md` and a superseded note in `tasks/land-merge-receipt.md`.
types:
  - `MERGE_REQUEST = {"merge_method": "rebase", "merge_action": "direct_merge", "bypass_rules": False}`.
    The same constant builds the request body and judges a pending request.
  - `RESULTS = ("pending", "merged", "enqueued", "failed")`, the result names GitHub defines.
  - `UUID = re.compile(r"[0-9A-Fa-f]{8}(?:-[0-9A-Fa-f]{4}){3}-[0-9A-Fa-f]{12}")`
  - `class Stack(NamedTuple): number: int; open_below: list; open_above: list`
  - `stack_of(pr) -> Stack | None`: one `GET stacks?pull_request={pr}&per_page=100`. `None` when
    the PR is in no stack. It stops with "unreadable PR stack" on more than one stack, on a list
    without exactly one row for this PR, or on a state other than `open` or `closed`.
  - `final_checks(req, head) -> None` runs `command`, then `current`, then the stack. An open PR
    below stops with "stack".
  - `put_merge(req, head) -> (int | None, dict)`. A failed connection, an unreadable answer or
    JSON that is not an object gives `(None, {})`.
  - `ours(details, head) -> bool`: a pending request is Land's own only with a valid UUID, the same
    head, `rebase`, `direct_merge`, and `bypass_rules` false or absent.
  - `confirm_merged(req, head) -> bool`: `False` while the PR reads open. `True` only when the
    readback shows the merge. It stops on any other state.
  - `refuse(req, head, what) -> None`. If the readback shows the merge, it returns. Otherwise
    `current` raises "moved" when the branch or head moved, or Land stops with "refused".
  - `submit(req, head) -> str | None`. It returns the UUID of a pending request, or `None` when
    GitHub says the PR is already merged.
  - `await_merge(req, head, uuid) -> None` polls every 5 s, for at most 5 minutes.
  - `land(req, head) -> None` runs `submit`, then `await_merge` when there is a UUID, then the
    readback, at most three times, 5 s apart.
  - Notices: `moved` and `stack` are new, and `exhausted` goes. The rule in `report.py` becomes
    `if attempted and reason not in ("moved", "refused"): reason = "unknown"`.
statements: none (tooling task). The new decisions are small pure checks of GitHub's JSON inside
  a Python I/O script, like the rest of `land.py`. The Land job builds no Lean. A Lean port would
  add a binary to the job, which is a workflow and pin change. Named tests characterize each
  in-scope function instead (threat_model).
reuse: `get`, `read_ref`, `expect_ref`, `read_pr`, `current`, `command`, `green`,
  `closing_issues`, `close_linked`, `summary`, the leased push in `publish`, and `report.py`'s
  posting, marker and withdrawal logic. The request body and the 409 rule are the ones in
  `stacks.md`.
fixtures (tests in `test_land.py`; `git diff origin/main...HEAD -- .github/scripts/land-command/test_land.py` shows the full keep/adapt/delete list). New tests:
  test_merge_request_is_one_exact_pinned_put, test_pending_request_is_polled_until_merged,
  test_pending_request_of_other_options_is_not_adopted, test_already_merged_answer_still_needs_the_readback,
  test_refused_answer_stops_without_a_second_put, test_transient_answer_repeats_the_same_put_after_fresh_checks,
  test_three_transient_answers_stop_unknown_once, test_failed_request_reports_refused,
  test_failed_request_after_a_push_reports_moved, test_request_pending_past_five_minutes_stops_unknown,
  test_unexpected_request_result_stops_unknown, test_readback_lag_is_read_again,
  test_stack_bottom_merges_through_merge_async, test_behind_stacked_pr_with_another_open_pr_stops_before_replay,
  test_last_open_pr_of_a_stack_is_replayed_and_merged, test_open_pr_below_stops_before_the_merge_request,
  test_mid_stack_land_names_the_stack, test_unreadable_stack_stops,
  test_rebase_pushed_during_land_wins_the_lease_and_reports_moved, test_push_at_or_after_land_reports_moved,
  test_head_moved_during_ci_wait_reports_moved, test_every_stop_notice_has_advice,
  test_only_diagnosed_notices_survive_a_submission.
threat_model: The PR body states these closed lists before its first review.
  In scope, a closed list. Each item names its functions and the tests that pin it.
  1. **Exact head.** Land merges only the head whose required checks it saw green. The request
     pins `sha` to that head. GitHub cancels a request whose head moves, and the readback requires
     the merged PR's head to be that head. Functions: `put_merge`, `ours`, `confirm_merged`. Tests:
     test_merge_request_is_one_exact_pinned_put, test_pending_request_of_other_options_is_not_adopted
     (the sha case), test_recovered_merge_identity_and_ancestry.
  2. **A live command.** Before every merge request, the first and each repeat, Land reads the
     owner's command again. A later `/hold` or `/land` stops it, and so does a retarget, close or
     reopen since `/land`. Functions: `final_checks`, `command`. Tests:
     test_later_hold_or_command_stops_final_submission, and the hold case of
     test_transient_answer_repeats_the_same_put_after_fresh_checks.
  3. **Only the commanded PR merges.** `merge-async` also merges every open PR below the named one.
     Land sends no request while any PR below in the stack is open, and it stops on a stacked PR
     whose base is not `main`. Functions: `read_pr`, `stack_of`, `final_checks`. Tests:
     test_open_pr_below_stops_before_the_merge_request, test_mid_stack_land_names_the_stack, the
     below case of test_transient_answer_repeats_the_same_put_after_fresh_checks,
     test_unreadable_stack_stops.
  4. **No split stack.** Land never replays (rebases and force-pushes) a PR while another PR of its
     stack is open. Function: `prepare`. Tests:
     test_behind_stacked_pr_with_another_open_pr_stops_before_replay,
     test_last_open_pr_of_a_stack_is_replayed_and_merged.
  5. **No queue and no bypass.** Every request is a direct merge with `bypass_rules` false. A
     pending request with any other option or head is never polled or taken as Land's own.
     Functions: `MERGE_REQUEST`, `ours`. Test: test_pending_request_of_other_options_is_not_adopted.
  6. **No overwrite of a concurrent push.** Land's push is leased to the commanded head. When
     someone else moves the branch, their commits stay, and the first check that sees the move
     stops Land with "moved". Functions: `authorization`, `current`, `publish`, `refuse`. Tests:
     test_rebase_pushed_during_land_wins_the_lease_and_reports_moved,
     test_push_at_or_after_land_reports_moved, test_head_moved_during_ci_wait_reports_moved,
     test_failed_request_after_a_push_reports_moved,
     test_concurrent_identical_publication_is_not_our_update.
  7. **No text from GitHub in the log, the summary or the comment.** Of GitHub's answers, Land
     prints only the HTTP status as an integer, a name from `RESULTS`, a UUID that matched `UUID`,
     and validated commit IDs. The comment is fixed advice plus the run link. Functions: `submit`,
     `await_merge`, `report`. Tests: test_three_transient_answers_stop_unknown_once,
     test_failed_request_reports_refused.
  8. **No path injection.** The poll path takes only a UUID that matched `UUID`. Function: `ours`.
     Test: the `../x` case of test_pending_request_of_other_options_is_not_adopted.
  9. **No false success.** Land counts a merge, and closes linked issues, only after it reads the
     PR back as closed and merged after `/land`, at the pinned head, on the `main` it authorized,
     with a valid merge commit on `main`. A `200 merged` answer and a `merged` poll result count
     only through that readback. Functions: `confirm_merged`, `land`. Tests:
     test_already_merged_answer_still_needs_the_readback, test_readback_lag_is_read_again,
     test_no_linked_issue_closes_without_a_confirmed_merge, test_recovered_merge_identity_and_ancestry.
  10. **A bounded number of requests.** A run sends at most three merge requests, each repeat after
      a readback, a fresh `green` and `final_checks`. Land never repeats a refusal (any 4xx) or a failed result.
      Function: `submit`. Tests: test_refused_answer_stops_without_a_second_put,
      test_three_transient_answers_stop_unknown_once, test_response_reconciled_again_after_backoff.
  11. **Honest notices.** Every notice `land.py` raises has advice. Once a request is sent, only
      "moved" and "refused" keep their own advice, and every other stop reads "outcome could not be
      confirmed". Functions: `run`, `report`. Tests: test_every_stop_notice_has_advice,
      test_only_diagnosed_notices_survive_a_submission.
  Out of scope, each with its reason:
  - GitHub's own enforcement when it runs the request: the required `gate` check, the up-to-date
    rule, and cancelling a request whose head moved. Land relies on ruleset 27298080 (strict
    required check `gate`, no bypass actors), as it does today.
  - CI on the next PR after GitHub rebases a stack. GitHub, not Land, pushes that rebase. Whether
    CI starts when the job's token did the merge is not known (revisit_when 1, owner decision 2).
  - A request GitHub has already accepted when a later check fails. The API has no cancel route.
    GitHub's head pin and rules govern that request, and Land reports "unknown" for any later
    stop.
  - The text of `details.message`, which Land never prints (item 7).
  - The queue preview (`.claude/scripts/land.sh queue`, `gate/MitosGate/LandViewCli.lean`). It
    still marks every stack member "manual". It is read-only and confers no authority (deferral 1).
  - Merge queues. The repository has none, and `direct_merge` keeps one out.
  - Fork PRs. Land replays none, as today, and the stack and base checks apply to them unchanged.
  - Compiled code: none. No Lean changes, and nothing compiles to other code.
cut_line: PR A ships the deletion. PR B ships the merge-async transport, the stack checks, the
  "moved" notices, the report advice, the tests and the doc edits. Everything else goes to the
  deferrals.
deferrals: (items 1, 3, 4 and 5 are in follow-up issue #995, with the pin reviewer's minor pins,
  the doc lines this PR leaves behind and the real-run check)
  1. The queue preview's "stack member" block (`gate/MitosGate/LandViewCli.lean` lines 89–91) goes
     to follow-up issue #995. It is Lean in `gate/`, so the owner merges it.
  2. The Mitos App token as the merge identity: owner decision 2, revisit_when 1.
  3. Printing GitHub's `details.message` for a failed request. Only if "refused" stops prove hard
     to diagnose, and only with an output rule that keeps item 7.
  4. In `references/root.md`, "Land's report comment has not reached a PR so far (#917)" is
     already wrong on `main` (reports reached #954, #968 and #971). This PR does not touch it. It
     goes to the root for the next rules batch.
  5. In `.agents/skills/kitimark-mode/references/stacks.md`, "The merge procedure is in
     `docs/process.md`" is already wrong on `main` (`docs/process.md` has no merge procedure). It
     goes to the same rules batch.
  6. A merge queue as Land's long-term path (shape C): an owner option, with no issue now.
owner_decisions:
  1. No decision is needed before the build. The owner merges PR A and PR B (trust
     infrastructure).
  2. After the first Land merge of a stack's bottom PR: if the next PR gets no `gate` run, Land
     could merge with the Mitos App token. That changes `land-command.yml`, `LandCommandPins.lean`
     and `workflow-pins-check.py`'s `merge-identity` case, so it is the owner's call.

## Proof needed from a real run

The tests use a stub `gh` and a mock HTTPS connection. `issue_comment` runs the workflow from
`main`, so the proof comes after PR B merges, from the owner's next commands:
1. A `/land` on an up-to-date PR outside any stack. The log shows `Merge request 1/3 for PR N at
   <sha>: HTTP 202, pending`, then `Merge request <uuid> is pending ...`, then `GitHub confirms PR N
   merged at <sha>`.
2. A `/land` on a PR behind `main`. The replay, push and CI wait run as today, then the same
   three lines.
3. A `/land` on a stack's lowest open PR. The same lines appear, then GitHub retargets and
   rebases the next PR. Check whether `gate` started on that PR's new head (revisit_when 1).
4. Any stop posts one of the `ADVICE` texts in `.github/scripts/land-command/report.py`.

Rollback: revert PR B. Land goes back to the legacy route, and stacked PRs fail with 403 again.

## Done when
- [ ] `python3 -IB .github/scripts/land-command/test_land.py` passes locally, all but test_workflow, and `gate/land-command-test.sh` is green in CI
- [ ] each new guard's one-line mutant fails a test (pin reviewer)
- [ ] `python3 .agents/scripts/agents-skills.py check` exits 0 after the roster restamp
- [ ] run-log record written (ops/runs/)
- [ ] the real runs above (after the merge; tracked in follow-up issue #995)
