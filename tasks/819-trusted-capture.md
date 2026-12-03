# Capture trusted Land inputs (#819)

goal: Prepare the workflow step that records an exact-head review receipt and preserves the original owner action and creation evidence.
statement: Reuse the #842 receipt adapter and #839 v1 wire format. Supply observations for #841 and #845.
touches: gate/Main.lean, gate/MitosGate/ReviewCli.lean, gate/land_capture.py, gate/test_land_capture.py, tasks/819-trusted-capture.md, ops/runs/2026-12-01/819-trusted-capture-builder-1.json, ops/runs/2026-12-01/819-trusted-capture-builder-2.json
must_not_touch: running workflows, Land reader or hook, updater, protected-path policy, #586, FIFO, dependency pins, #845
checks: `lake build mitos-gate`, `python3 -B -m unittest discover -s gate -p test_review_receipts.py -v`, `python3 -B -m unittest discover -s gate -p test_land_capture.py -v`, `python3 -I gate/review-publication.test.py -v`

## Design

library: Reuse `ReviewReceipts` for historical scope, pagination, publication witnessing, the v1
fold and exact readback. Reuse the Lean review activity decoder and `Speech.headAt` for
creation-head resolution. Use the existing GitHub CLI and standard Python library for transport,
artifact digest verification and write-once files. Use the pinned upload-artifact action at
cutover.

The default-branch `record.yml` job calls `gate/land_capture.py created` for an original
first-attempt issue comment. The runner environment, executable path, output directory and
configuration are trusted job inputs. The individual capture commands are also available.

- `opening <dir>/opening.json` calls the same standalone producer that the opening job
  reads at its trusted workflow revision. The job signs the exact serialized bytes and uploads
  two members in `land-opening-<PR>`: `opening.json` (at most 2 MiB) and
  `opening.sigstore.json` (at most 256 KiB). The reader allows another 256 KiB for the ZIP container.
- `review <opening-artifact-id> <original-zip> <output.json>` authenticates the opening archive
  against the repository's Actions API and witnesses an original v1 review creation. The read
  transport uses the runner's existing `GH_TOKEN`. The one POST uses the existing scoped
  `RECORD_APP_TOKEN`. The #842 adapter checks the writer's independently configured GitHub bot
  ID (`LAND_RECEIPT_BOT_ID`), the POST response and fresh authenticated status history before
  releasing the checked fold. Serialize calls through readback when wiring the workflow.
- `owner <opening-artifact-id> <original-zip> <output.json>` accepts the original owner command
  from an already verified owner-only GitHub App channel. Trusted configuration pins the
  channel's slug and numeric ID in `LAND_OWNER_APP_SLUG` and `LAND_OWNER_APP_ID`. The script
  checks the runner's owner account, event actor, app attribution and exact REST copy. An
  unchanged account alone supplies no owner-channel evidence. The output keeps the original
  event and source run, original opening artifact ID, observed activity, and receipt fold.
  The Lean resolver checks the ref and recognized activity kinds across the listing and uses
  `Speech.headAt` to resolve the creation second. A favorable binding requires a resolved
  `head_at_creation`. If the resolver refuses, an authenticated `/hold` records a null head.
  Either `/land` form records a null head and `supersession_only: true` on the same refusal.
  Such a record retires earlier commands and retains observed adverse evidence. A new
  command with its own evidence is required to bind a review.
  Publish the output under the owner comment ID using the same pinned artifact mechanism.
  Archive IDs and verified digests bind later use to the source run.

The output is installed atomically. Repeating an identical write succeeds. Conflicting bytes
leave the first file in place and the workflow step fails. The receipt fold records the later
REST observation. `review_history_at_creation` is always null, so the output supplies no
completeness or independence assertion for the time of the owner action. A later fold must never
be used to fill that field. Missing, expired or conflicting artifacts hold the entry.

## Release blocker

Opening capture requires an original `pull_request_target: opened` delivery. Repository policy
19495 permits the record triggers. Confirm a fresh signed opening from the reviewed job before
relying on it for ordinary admission. [Opening source and hosted acceptance](https://github.com/kitimark/mitos/issues/855)

Verify the original opening and issue-comment deliveries and archived bytes on one ordinary
same-repository PR from an owner-approved, default-branch capture job before enabling favorable
ordinary admission in either consumer. Check the run and artifact head against the signed original PR branch
and head. Verify the certificate, run and attempt, and check the producer at the signed
default-branch workflow revision. Use a real independent review already needed for that PR. Compare the authenticated
writer ID, status ID, exact head and v1 payload with fresh authenticated readback. Observe one
real owner action through an existing channel with independently verified sole owner control
and consistent creation and REST attribution. Missing app attribution in the original
delivery holds until an independently verified source supplies it. Verify an immutable
creation-time prefix with
the original publication state and contributor-independent reviewer evidence for the exact
prior review. Keep the entry held if the channel, prefix, historical head or binding cannot
be established. Fixtures establish the step's behavior and provide no production observations.

For activation, verify retention for opening archives and pending authorizations. Validate
owner-capture artifact provenance on retrieval. PRs without an authenticated opening remain
held. The capture job serializes v1 writers. Verify capacity and fresh readback in the presence
of other commit-status writers, original event coverage and delivery gaps. Refresh and preserve
open adverse evidence before enabling favorable ordinary decisions in the workflow and hook. #845 owns selection and recheck. Existing protected-path
rules remain in force.

## Threat model

In scope are runner and repository binding, authenticated opening artifact metadata and bytes,
exact review coordinates, token separation and receipt readback through the existing adapter,
pinned owner-channel attribution, exact original comment and creation-head evidence, and local
write-once capture. Offline fixtures drive the same CLI with an isolated GitHub-shaped transport.

Deployment, availability and semantics of GitHub event and REST fields, proof of sole owner
control of the configured channel, complete creation-time review history, review independence,
artifact retention beyond a run, adverse migration and admission require production evidence
or coordinated integration. The script emits no frozen binding, core theorem or change to
protected-path policy.
