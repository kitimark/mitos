# Exact-head review publication (#818)

goal: Render one versioned PR-local review and retain every accepted result in receipt order.
statement: Lean checks the repository, PR and creation-time head against the observed publication.
touches: gate/Main.lean, gate/MitosGate/Ledger.lean, gate/MitosGate/LedgerCli.lean, gate/MitosGate/ReviewCli.lean, gate/review-publication.test.py, tasks/818-review-publication.md, ops/runs/2026-12-01/818-review-publication-builder-1.json, ops/runs/2026-12-01/818-review-publication-builder-2.json
must_not_touch: Land, protected-path rules, active provenance and Actions workflows
checks: lake build mitos-gate, python3 -I gate/review-publication.test.py, .github/scripts/record-write.test.sh

## Design

library: Lean.Data.Json and Std.Data.TreeMap supply JSON and ordered indexes. Std.Time.Date.Unit.Year supplies Year.Offset.isLeap and imports Month.Ordinal.days for Gregorian date bounds. Reuse Ledger.position? and Speech.headAt, whose existing headAtSound theorem covers the historical lookup. No new dependency.

## Publication

`mitos-gate review render FILE` reads `{"pull": <saved GET /pulls/N object>, "publication": {...}}`.
The publication object has these exact keys.

| Key | Meaning |
| --- | --- |
| `v` | Number `1` |
| `repo`, `pr`, `head` | Base repository in GitHub's `owner/name` spelling, positive PR number and full lowercase reviewed commit SHA |
| `reviewer` | Stable reviewer identifier asserted by the publisher, 1–64 lowercase ASCII letters, digits, dots, underscores or hyphens |
| `result` | `pass`, `fail` or `hold` |
| `findings`, `evidence` | Each string must contain at least one character other than ASCII space, tab, carriage return or line feed. The renderer preserves the original text. Record findings or state there were none. Describe verification, point to evidence, and record any limits. |

The command checks the submitted coordinates against the saved PR and its head. It prints the
complete Markdown body for one PR conversation comment. The body is a `mitos-review` fence
containing canonical compact JSON, followed by the repository footer. The `body` field on
`POST /repos/<repo>/issues/<pr>/comments` takes those exact bytes.
A rendered body is limited to 16,000 UTF-8 bytes. Each CLI input file is limited to 16 MiB.
A new review uses a new comment. The publisher account and claimed reviewer identifier are separate.
Neither proves who performed the review or establishes independence.

## Receipt preview

`mitos-gate review witness FILE` reads `{"event": ..., "pull": ..., "activity": [...]}`.
`event` uses the original GitHub `issue_comment` creation envelope with the posting account ID.
The contract works when GitHub omits `performed_via_github_app`.
`pull` uses the same GitHub pull shape as render. `activity` holds GitHub repository activity in
newest-first order for the PR's same-repository head ref. The capture must cover the saved tip
through activity strictly before publication, including any activity in the publication's second.
Obtain those inputs from a trusted collector with complete pagination and evidence that the ref
was the PR's head ref from publication through capture.
The preview verifies the ref, tip and chain to the event and uses `Speech.headAt` to resolve the
creation-time head. A publication may therefore receive a receipt after the PR has advanced.
The current render and witness commands support same-repository heads. Fork heads require parser
and collector support for activity in the head repository.

The preview emits the existing status-write shape `{sha,context,description,state,target_url}`.
The context is `mitos/review/v1/<reviewer>`. The compact status description has `h` for the SHA-256
of the original comment body, `p` for the GitHub publishing account ID, `r` for the result, and `t`
for the creation time encoded as the 14-digit integer `YYYYMMDDhhmmss` in UTC. The witness and fold
require a valid Gregorian date with year 1000–9999, hour 00–23, and minute and second 00–59.
The target is `https://github.com/<repo>/pull/<pr>#issuecomment-<id>`. The status SHA is the reviewed commit.
The display states for PASS, FAIL and HOLD are `success`, `failure` and `error`, respectively.

## Interface for #836

`mitos-gate review fold REPO PR BOT_ID FILE` reads
`{"heads":[{"head": "<sha>", "statuses": [<raw GitHub status objects>]}], "comments": [<raw GitHub issue comments>]}`.
Collect complete status history for each relevant head and the PR's current comments from GitHub.
Provide the independently resolved updater bot account ID. The fold requires that ID and the
`mitos-pr-updater[bot]` login on receipt rows, validates their commit and canonical PR/comment
coordinates, coalesces identical receipts and refuses conflicts.

The versioned result is `{v,repo,pr,heads,reviews,unreceipted}`. Each `reviews` entry has
`{review_id,order,head,reviewer,result,created,publisher_id,body_sha256,url,publication}`.
`review_id` and `order` both use the positive GitHub issue-comment ID. Reviews are sorted in that
order, with nondecreasing creation times. Equal-second reviews remain distinct. `publication`
contains the decoded publication when the current comment matches the original bytes, publisher
ID and timestamp. It is null when that evidence is unavailable or changed. The receipt still
preserves the result. `unreceipted` lists visible comment IDs whose body starts with the
`~~~mitos-review` fence and newline and has no authentic receipt. The list includes malformed
publications with that opening line.

The fold supplies history and evidence. #836 decides review eligibility, standing and authorizes
owner binding. Missing required evidence holds at that layer. A deleted or edited PASS has no
current publication evidence. An accepted FAIL or HOLD remains visible in its original order
after an edit or deletion, including when another review follows it. A receipt is proof of
recording by the writer. Binding it to an owner command remains a separate action.

## Writer evidence before activation

This slice runs entirely offline. #826 supplies the status shape, canonical target and status
transport pattern. Its current event route ignores the review fence and its writer refuses the
new namespace before making an API request. Reuse its app-token separation, pagination, retry
deduplication and capacity checks when the review namespace and collector are wired in.
Before any consumer depends on real receipts, verify event-time capture and trustworthy history
coverage, the configured updater app's status write and API readback, and that an accepted adverse
receipt survives a comment edit or deletion. Confirm failed writes and incomplete histories surface
as missing required evidence. A preview or a published comment alone cannot establish durable
acceptance. Existing activation remains with #819. The schema is available to #836 now and the
deployed collector/writer remain dependencies for activation. #836's protected-path decision is
outside this interface.

The fixture suite exercises the public CLI against saved creation events, replayed status data and
comment listings. The scope covers exact coordinates, reviewer identity and result order, evidence
matching, adverse retention and refusal on incomplete or conflicting inputs. GitHub delivery,
independence, standing and owner binding require evidence beyond these fixtures.
