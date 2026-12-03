# Collect and store PR-local review receipts (#818)

goal: Collect bounded GitHub evidence for the same-repository PR, append an exact-head receipt and confirm it from status history.
statement: Reuse the Lean publication and fold contract from #839, including `ReviewCli.boundCoordinates` and `Speech.headAtSound`.
touches: gate/MitosGate/ReviewCli.lean, gate/review_receipts.py, gate/test_review_receipts.py, tasks/818-review-receipt-writer.md, docs/process.md, ops/runs/2026-12-01/818-review-receipt-writer-builder-1.json, ops/runs/2026-12-01/818-review-receipt-writer-builder-2.json, ops/runs/2026-12-01/818-review-receipt-writer-builder-3.json
must_not_touch: #826 workflow and transport, live Land and admission, protected-path rules, #586, updater, dependency pins
checks: lake build mitos-gate, python3 -B -m unittest discover -s gate -p test_review_receipts.py, python3 -I gate/review-publication.test.py, .github/scripts/record-write.test.sh

## Design

library: Reuse Lean's Json field and array helpers, Ledger.position?, and the existing review
receipt decoder for scope classification. No new dependency.

`gate/review_receipts.py` implements the GitHub request sequence behind two injected transports.
`ReviewReceipts.read(opening_event)` returns the versioned Lean fold.
`ReviewReceipts.record(opening_event, creation_event, post_status)` records one original review
publication and returns the fold from GitHub status history. Both raise `EvidenceUnavailable` when
required data cannot be established. The module has no command-line, network or credential entry
point. Production integration must supply these inputs:

- A verified original GitHub `pull_request: opened` delivery and, for a write, a verified original
  `issue_comment: created` delivery. Obtain the exact delivered objects from trusted event capture
  before making them available to the writer. Bind them to the configured repository by name and
  numeric ID. Treat the event sender and comment author as the publisher account. The reviewer's
  identifier still comes from the publication.
- A trusted read callback for GitHub.com that returns the HTTP status, JSON response and complete
  `Link` header, without serving a stale cache. A transport reports a failed read or uncertain
  write as a non-success response or `EvidenceUnavailable`. The write callback issues a single
  request. After an uncertain response, a caller retries the full operation from a fresh listing.
  Supply the independently established numeric
  updater bot account ID as configuration. The adapter also resolves the bot login on GitHub and
  checks both values and the account type.
- For writes, a callback restricted to this repository's review-receipt status POST using the
  existing updater app's scoped status permission. Supply it only from trusted code. Serialize
  adapter writes across the repository through readback. The commit listing is shared across
  reviewer contexts, and a PR's fold budget is shared across heads. The Lean subprocess receives
  a minimal environment with the system executable path.

The collector reads an open same-repository PR and checks the opening PR ID, ref and original
creation time. It reads repository activity newest first using the REST cursor for the exact ref.
The chain from the current tip must reach a row strictly before PR opening with the opening SHA.
Activity in the opening second, branch deletion or recreation after opening, and a ref that
changed since opening all prevent a result. A review created in the opening second is also
ambiguous. The Lean witness resolves the head at the comment's creation and refuses activity
in that second. Statuses on every distinct head from opening through the current tip are read,
including heads whose review can no longer carry. Each status is bound to its commit endpoint.
The collector also reads every current conversation-comment page and verifies the pull coordinates
again before returning.

Completeness requires GitHub to supply consistent, retained activity for this PR ref and complete
status and comment listings with intact continuation headers. The path accepts GitHub's named
repository route and its numeric alias when parsing pagination links. It rejects unexpected
continuations, duplicate IDs and exhausted page bounds. It supports up to 20 activity pages, 100
pages per status or comment listing, and 64 distinct PR heads. The Lean input limit applies to
the assembled evidence. A valid chain and a stable head on the two PR reads cannot reveal
activity GitHub never exposes, including an unobserved round trip back to the same tip, or
establish an atomic snapshot across endpoints. The trusted production collector must establish
coverage and signal unavailable history or delivery. This includes any lifecycle change the
repository activity route does not expose. The module requires an opening delivery even when
the current status lists are empty.

The writer asks Lean to check the complete fold and render the sole permitted status from
the creation event. It tests for a prior authentic receipt for the same comment across the
entire PR history. An exact retry reuses the sole matching updater status. Two status IDs for one publication hold
capture, even when both describe the same result. A conflict or contradictory creation order
also prevents a write. The context can receive a new receipt below 900 existing rows,
counting all case-insensitive matches. Before a new write, reserve a slot in the reviewed head's
status listing and room in the compact UTF-8 fold input for the new receipt and its array separator.
Use the observed page count and terminal page size for the listing, including when earlier pages
were short. The fold receives the status fields it uses, with numeric status IDs bounded to
64 bits. The new receipt reserves the largest such ID, and additional GitHub status metadata
takes no fold space. On shared commits, Lean validates scope candidates in listing-sized batches.
The fold and its byte reservation omit receipts only after Lean verifies their updater identity,
canonical receipt and same-repository target for another PR. Unresolved targets and authenticated
other-PR rows with invalid or incomplete receipt contents stop the operation. Complete listings
still drive the page and per-context counts, exact retries and readback. Exact retries and reads can still use a full listing or fold. The headroom
check assumes stable pagination as the single new row is added to the observed snapshot.
Other changes between snapshots, including external status writes and comment changes, remain
subject to the collector's coverage and readback requirements.

The adapter calls the internal `mitos-gate review other-pull-status-ids REPO PR BOT_ID FILE`
with one `{head, statuses}` batch of projected status rows. The result is an array of GitHub
status IDs that matched authenticated canonical receipts for a different PR. The adapter uses
these IDs only within the corresponding commit bucket.

A new write requires exact fields and writer attribution
in GitHub's POST response and exactly one matching updater status in a fresh complete listing,
with the ID from the response. The new fold must
also retain the earlier receipt facts. Comment edits and deletions can remove the attached
publication body. The result, original head, publisher ID, reviewer and comment-ID order survive.
[Publish and check a review](818-unique-receipt-readback.md#publish-and-check-a-review).

The adapter reuses #826's status shape, existing-history read and capacity check. It routes this
namespace through its own callbacks and reuses the existing Lean witness and fold. The #826 event
workflow, owner words, legacy status publication and admission inputs keep their existing paths.

GitHub API references for the integration are the [repository activity endpoint](https://docs.github.com/en/rest/repos/repos#list-repository-activities),
[REST pagination](https://docs.github.com/en/rest/using-the-rest-api/using-pagination-in-the-rest-api)
and [commit status endpoints](https://docs.github.com/en/rest/commits/statuses).

## Before a consumer depends on this path

Confirm on an owner-authorized implementation that GitHub's actual event fields, API version and
pagination match the fixture contract. Verify delivery authentication, persisted opening and
creation events, branch lifetime and retained activity coverage, writer installation identity,
readback visibility and latency, and recovery from missed events and uncertain writes.
Demonstrate that real later listings still include accepted FAIL and HOLD on old heads after the
comments are changed or removed. Verify serialization, capacity and error signaling. Keep #818
open until there is this evidence.

#836 consumes the fold for review eligibility, standing and owner binding. #819 must inventory open
PRs and preserve still-standing legacy adverse results with their genuine identity, head and
order before switching the workflow, snapshot reader and hook together. For an existing PR whose
opening delivery or equivalent trusted history is unavailable, the inventory and future collector
must supply the missing evidence or hold the PR. Missing receipts, visible unreceipted publications
and unknown ingestion or collection coverage must reach the consumer as unresolved evidence. A
fold of empty live comments cannot establish that there were no earlier deliveries. This adapter
does not authorize a review, an owner command or a merge.
