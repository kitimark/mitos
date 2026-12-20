# Requesting a sample benchmark

On an open, ready PR from this repository into `main`, the human owner
can post a new comment containing only `/bench`. Surrounding spaces,
tabs, CR and LF are allowed. Preview with `mitos-pr bench 42`. See
[the command client](land.md#preview-a-comment-in-the-terminal).

A run compares the current `main` with that PR head using the
[trusted sample harness](../tools/Bench/README.md#comparing-first-scans-locally).
The PR must include the current tip of `main`. Otherwise missing changes
from `main` could affect the comparison.
The request must be newer than both branch tips, even at one-second
resolution. A branch update, edit or deletion invalidates the request.
A new owner benchmark command supersedes it. Use a new comment for a
retry. Re-running an Actions job cannot repeat the measurement.
`/bench full` cannot start a measurement. Enabling full needs a separate
owner-reviewed change with hosted cost evidence.

Look for **Sample benchmark** in Actions. After authorization, the
publisher updates one bot comment on the PR with the two revisions, a
run link and either a comparison or a failure notice. A missing or
invalid artifact fails publication and gets a fixed notice when the
request is still current. Cancellation, lost job outputs, a stale
request or a failed API read can leave an earlier comment in place.
Check the SHAs and the linked run. Neither Land nor any required check
reads these results.

## When to rebase and retry

If the PR is behind, rebase it onto the latest `main` and push the updated
branch. Wait until both tips are stable, then post a **new** `/bench`
comment. Keep both branches unchanged until the bot reports. A new comment
alone cannot bring a branch up to date. The workflow never rebases, pushes
or retries on your behalf.

```mermaid
stateDiagram-v2
    [*] --> Check : New owner /bench
    Check --> Retry : Tip moved or head lacks current main
    Check --> Build : Authorized and current
    Build --> Recheck : Tools ready
    Build --> PublishCheck : Setup failed after authorization
    Recheck --> Measure : Same request and revisions
    Measure --> PublishCheck : Result or failure
    PublishCheck --> Report : Current and verified
    PublishCheck --> Notice : Current but no valid measurement
    Recheck --> Retry : A tip moved
    PublishCheck --> Retry : A tip moved
    Retry --> Check : Rebase if needed and post a new /bench
    Check --> Stop : Cannot verify request
    Recheck --> Stop : Request invalidated
    PublishCheck --> Stop : Request invalidated
    Stop --> [*]
    Report --> [*]
    Notice --> [*]
```

The dispatcher asks GitHub for the merge base of the two commit IDs.
It must equal the requested `main` SHA. This works with a shallow checkout
and with multiple commits on the PR. A branch already behind stops before
the expensive build. If a tip moves during a build or scan, the next check
stops the request. Look in the Actions summary for retry instructions.
The publisher checks again immediately before writing. If it detects a
stale request, it leaves any earlier result in place.

## Trust and cost

- Both jobs check out the event's default-branch SHA without persisting
  credentials. The dispatcher checks the live PR, both refs, repository
  activity, PR transitions, owner comment history and workflow deliveries
  before setup, again before comparison and on the publisher before
  reporting. Only the first run ID for a comment qualifies. An incomplete
  read fails closed. This includes 100 or more recent comments, more than
  100 matching owner runs since the request, or a request three hours old.
- Measurement and publication each have one queue, with one concurrent
  hosted runner apiece. Their job limits are 90 and 10 minutes. The
  comparison has a 60-minute wall bound. A new worker builds the trusted
  harness and dependencies from the pinned manifests without restoring
  or saving an Actions cache. It fetches the head by SHA without a token.
  Only the trusted checkout drives Lake outside Bubblewrap. The comparison
  sandboxes have no credentials or network, with private writable build
  and result directories. The normal per-file workers remain isolated.
- Only the publisher can write issue comments. It reads at most 16 KiB of
  benchmark archive and checks the digest from the worker. Only a single
  bounded receipt is allowed. Lean checks the exact request, schedule,
  metrics and report hashes and recomputes the result. The artifact expires
  after one day. No downloaded code or artifact prose is executed or posted.
- This trusts GitHub's API, the hosted runner, the reviewed workflow and
  harness on main, and the system isolation and pinned build dependencies.
  A candidate can replay known results or run slowly. Measurements remain
  advisory. GitHub provides no atomic check-and-comment operation. A new
  push or comment racing the last read can leave a result for the old pair.

## Offline verification

Run from a clean committed checkout with the normal test dependencies.

```sh
lake test -- --jobs 1 --suite BenchTest.Suite.Dispatch --suite WorkflowPins --suite WorkflowNoCache
```

The replays use synthetic requests and artifacts. The pin tests mutate
the decoded workflow's permissions, trigger, revision selection, job
limits, actions, workload and evidence path. Keep the owner involved in
any change to the workflow, its scripts or the trusted harness.
