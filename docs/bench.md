# Requesting a sample benchmark

On an open, ready PR from this repository into `main`, the human owner
can post a new comment containing only `/bench`. Surrounding spaces,
tabs, CR and LF are allowed. Preview with `mitos-pr bench 42`. See
[the command client](land.md#preview-a-comment-in-the-terminal).

A run compares the two commits at the time of the comment using the
[trusted sample harness](../tools/Bench/README.md#comparing-first-scans-locally).
**No rebase is required.** Later pushes to either branch leave the pair
unchanged. If the PR is behind, the comparison can include unrelated
changes from `main`. Read the two SHAs in the result before interpreting it.

Post a new `/bench` to measure a new pair. A newer owner benchmark
command supersedes the old one. Editing or deleting the request invalidates
it. Re-running an Actions job cannot repeat the measurement.
`/bench full` cannot start a measurement. Enabling full needs a separate
owner-reviewed change with hosted cost evidence.

Look for **Sample benchmark** in Actions. After authorization, the
publisher updates one bot comment on the PR with the two revisions, a
run link and either a comparison or a failure notice. A missing or
invalid artifact fails publication and gets a fixed notice when the
request is still authorized. Cancellation, lost job outputs, a revoked
request or a failed API read can leave an earlier comment in place.
Check the SHAs and the linked run. Neither Land nor any required check
reads these results.

### When a run fails

In **measure**, the comparison step reports its exit status and the last
checkpoint written outside the sandbox. For example, `base-gate exited 1`
means the baseline gate build failed. An exit of 0 at a checkpoint means
that command finished successfully before the comparison stopped. A timeout
can leave just the name of the active command. The pack step runs separately
after a successful comparison. Raw build logs, candidate output and exception
text stay out of Actions. The publisher logs its own progress through request
checks, receipt validation and comment publication.

## Which commits are measured?

```mermaid
stateDiagram-v2
    [*] --> Authorize : Owner posts /bench
    Authorize --> Snapshot : Eligible PR and known commits
    Snapshot --> Measure : Build and check authorization
    Measure --> Verify : Same pair even after pushes
    Verify --> Publish : Valid evidence and still authorized
    Verify --> Notice : Failed sample and still authorized
    Authorize --> Stop : Invalid or ambiguous request
    Snapshot --> Stop : Authorization lost
    Verify --> Stop : PR closed or request revoked
    Publish --> [*]
    Notice --> [*]
    Stop --> [*]
```

GitHub pins `main` in the comment event. The event omits the PR head,
so the dispatcher reads the most recent update to the PR branch before
the comment. This also covers a push while the job was queued. GitHub
timestamps have one-second resolution. If a push shares that second with
the comment, or the last 100 branch events cannot establish the commit,
the check stops. A missing commit never falls back to a newer one.

## Trust and cost

- Both jobs check out the event's default-branch SHA without persisting
  credentials. Before setup, comparison and publication the dispatcher
  checks the request-time pair, live PR eligibility, PR transitions,
  owner comment history and workflow deliveries. Closing the PR stops
  publication. Only the first run ID for a comment qualifies. An incomplete
  read fails closed. This includes 100 or more recent comments, more than
  100 matching owner runs since the request, or a request three hours old.
- Measurement and publication each have one queue, with one concurrent
  hosted runner apiece. Their job limits are 90 and 10 minutes. The
  comparison has a 60-minute wall bound. A new worker builds the trusted
  harness and dependencies from the pinned manifests without restoring
  or saving an Actions cache. It fetches the head by SHA without a token.
  Only the trusted checkout drives Lake outside Bubblewrap. The comparison
  sandboxes have no credentials or network, with private writable build
  and result directories. The normal workers of `extract run` stay sandboxed,
  one process to a batch of files.
- Only the publisher has PR write permission, for the result comment.
  It reads at most 16 KiB of benchmark archive and checks the digest
  from the worker. Only a single
  bounded receipt is allowed. Lean checks the exact request, schedule,
  metrics and report hashes and recomputes the result. The artifact expires
  after one day. No downloaded code or artifact prose is executed or posted.
- This trusts GitHub's API, the hosted runner, the reviewed workflow and
  harness on main, and the system isolation and pinned build dependencies.
  A candidate can replay known results or run slowly. Measurements remain
  advisory. GitHub provides no atomic check-and-comment operation. A new
  command or PR closure racing the last read can leave the old result visible.

## Check one hosted sample

Use a PR that changes no [pinned inputs](../tools/Bench/README.md#comparing-first-scans-locally).
For a control, pick one with identical gate and runner sources. It should
report inconclusive speedup even if all five first scans are faster.
Have the owner request one sample. Neither branch needs to stay still.

1. Save the PR number, new comment number (the digits after
   `#issuecomment-` in its link), full main and PR head SHAs and the
   run ID from the Actions **URL**. The title must read
   `Sample PR <pr> request <comment>`. On this event, GitHub's
   `head_sha` is **main**. Compare the PR head separately.
2. Check that attempt 1 ran both jobs. In `measure`, confirm the revision check,
   sample comparison and upload steps actually ran. Before expiry, check
   the run has one `bench-sample` artifact of at most 16 KiB and its SHA-256
   matches the upload log. The publisher checks the receipt before reporting a comparison.
3. Find the single Actions bot result on the PR. Check the run link, both
   full SHAs, 14 matching scans, two first-scan medians and ranges, and
   the speedup verdict. Check the pair against the commits at request time.
   Later pushes do not invalidate that result. A different pair, missing
   result or failure notice gives no comparison for this request.
   Record unsuccessful attempts and their consumed job time separately.
   Never publish a retry by rerunning a job.

### Measure runner use

With `PR`, `COMMENT`, `RUN` and `BASE` from step 1, run these read-only
queries from a trusted checkout with GitHub CLI and the pinned Lean.
Keep the raw responses local.

```sh
evidence=$(mktemp -d)
attempt="repos/kitimark/mitos/actions/runs/$RUN/attempts/1"
gh api --method GET "$attempt" > "$evidence/run.json"
gh api --method GET "$attempt/jobs" > "$evidence/jobs.json"
lean --run tools/Bench/Hosted.lean "$PR" "$COMMENT" "$RUN" "$BASE" \
  "$evidence/run.json" "$evidence/jobs.json"
```

The offline command accepts only a successful first attempt for that
request and base, with exactly two successful matching jobs. It trusts
the saved responses. It cannot check a live PR, authenticate the files or
verify a result. Elapsed time runs from workflow creation through the
publisher's finish. The gaps before and between jobs include queue and
scheduling delays. Runner seconds sum only the two job durations. The
minute estimate rounds each job up separately. For example, 61 and 1
seconds give 62 runner seconds and 3 estimated minutes. This estimates
capacity use only. Check GitHub billing separately for actual charges.

Report run count, profile, job times, gaps, runner seconds and estimated
minutes. For repeated runs of the same pair give medians and ranges.
Identify a single observation as such. The 90 and 10 minute job limits
include the bounded comparison within measurement. A sample cannot
establish full-profile cost.

## Offline verification

Run from a clean committed checkout with the normal test dependencies.

```sh
lake test -- --jobs 1 --suite BenchTest.Suite.Hosted --suite BenchTest.Suite.Dispatch \
  --suite WorkflowPins --suite WorkflowNoCache
```

The replays use synthetic requests and artifacts. `WorkflowPins` refuses
an app token mint in the workflow, and `WorkflowNoCache` a Lake job that
may use the cache. Nothing else pins the workflow's text, so keep the
owner involved in any change to it, its scripts or the trusted harness.
