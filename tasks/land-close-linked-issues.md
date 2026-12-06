# Close the issues a Land merge links

goal: When `/land` merges a PR, each open issue of this repository that GitHub lists as closed by that PR is closed too.
statement: none (tooling task)
touches: .github/scripts/land-command/land.py, .github/scripts/land-command/test_land.py, tasks/land-close-linked-issues.md, tasks/land-command-workflow.md, ops/runs/2026-12-06/land-close-linked-issues-builder-1.json
must_not_touch: .github/workflows/, the job's permissions and tokens, .github/scripts/land-command/report.py, gate/
checks: bash gate/land-command-test.sh, runlog, pre-PR review and PR CI.

## Context

PR #794's body opens with a closing reference to #662. Land run 47701353956 merged it as
`github-actions[bot]`, with `Issues: write` on the job, and #662 stayed open. The same happened on
every Land merge since 5 Dec (#804, #881, #882, #773, #884, #887, #885), and the owner closed those
issues by hand. GitHub does not process closing references for a merge made with the workflow's
`GITHUB_TOKEN`, and 2b8afda's `issues: write` did not change that. The owner asked for this fix
in chat. The job's permissions and the merge's token stay as they are.

## Design

- In `merge`, once the checks are green and before the final command and ref reads,
  `closing_issues` reads the PR's `closingIssuesReferences` over GraphQL with the job's
  `GH_TOKEN`, first 100. It keeps the open issues whose repository is this one, by id and by name.
  A failed call, an answer it cannot read, a state other than `OPEN` or `CLOSED`, a number that is
  not a positive integer, or a second page makes the whole list unreadable.
- `submit_checked` returns only on a confirmed merge: a 200 receipt with `merged` and a SHA, or
  `merged_or_open`'s readback of the merge on main. Every other outcome raises, so no close runs.
- After it returns, `close_linked` re-reads each issue over REST and skips one that is closed by
  then. It PATCHes each other one to `closed` with `state_reason` `completed`, under the API
  version that the merge PUT pins. The reply must name the same issue of this repository, not a
  pull request, closed as completed.
- A failed read or close never stops a confirmed land. Land prints a `::warning::` line and writes
  the same line to the step summary. The line names the issue, or the PR when the list could not
  be read, so the owner can close it by hand.
- library: none, Python only. `gate/MitosGate/LandCloses.lean` parsed the body for the retired
  `land.yml` and is not reused: this job builds no Lean, and GitHub's own list also covers sidebar
  links and every form GitHub reads, where that rule reads a subset.
- threat_model: in scope, a closed list:
  1. No close without a confirmed merge. A refused or unknown outcome, an invalid receipt, three
     transient errors, an unconfirmed readback, failed checks or a withdrawn command closes nothing.
  2. Only issues of `kitimark/mitos`. A reference whose repository id or name differs is never
     read or written.
  3. Only open issues. An issue closed at the read, or closed with any reason by the re-read, stays
     as it is.
  4. Only what GitHub lists. No number outside the PR's `closingIssuesReferences` at the read is
     written, and the re-read refuses a pull request.
  5. A failed read or close never fails a confirmed land and never posts the failure notice.
  6. No remote text in the log or the summary: the warning lines hold fixed text and validated
     numbers only.

  Out of scope, each with its reason:
  - Who can name an issue. The PR's author, a fork's included, and anyone who may edit the body or
    link issues can name any issue of this repository, as with GitHub's own closing on a merge by
    the owner. The owner reviews the PR before `/land`.
  - A body or link change between the read and the merge. They are seconds apart, and GitHub's own
    closing reads at merge time.
  - Closing references in commit messages, which `closingIssuesReferences` does not list.
  - The close event names `github-actions[bot]` and not the PR, because a REST close cannot link
    the PR.
  - An issue closed or reopened between the re-read and the PATCH.
  - More than 100 linked issues. The list counts as unreadable and the owner closes them by hand.
  - GitHub's availability, and the job's permissions and tokens, which stay unchanged.

## Proof needed from a real run

The tests use a stub `gh` and offline replies. A real run is the first `/land` after this merges
of a PR whose body closes an open issue: the Land log shows `Closed issue #N`, and the issue reads
closed as completed by `github-actions[bot]`. A run whose summary holds a warning instead names
what to close by hand.

## Done when
- [x] `bash gate/land-command-test.sh` passes locally
- [x] each new guard's one-line mutant fails a test
- [x] run-log record written (ops/runs/)
- [ ] a real Land merge closes its linked issue (above)
