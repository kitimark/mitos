# Retire an older Land approval when a newer command cannot bind

goal: Preserve the ordering and adverse evidence of a captured owner command whose creation head the resolver refuses.
touches: README.md, gate/land_capture.py, gate/land_current_review.py, gate/test_land_capture.py, gate/test_land_current_review.py, gate/test_land_review_routes.py, tasks/819-trusted-capture.md, tasks/836-retain-unbound-owner-command.md, ops/runs/2026-12-03/836-retain-unbound-owner-command-builder-1.json
checks: `gate/review-evidence-test.sh`

## Design

library: Reuse the opening verifier, original owner and REST copy checks, Lean creation-head
resolver, receipt fold and the ordinary readers' shared owner-command ordering.

Both forms of `/land` require a known creation head for a favorable binding. If the resolver
refuses, capture records the original command, a null head, `supersession_only: true` and the
receipt evidence it observed. The reader counts this record when ordering actions and checking
adverse receipts. It cannot become the active owner approval. After comment deletion, the
older decision stays retired while the reader can still discover and verify the marked
archive. A later command with its own resolved head and unchanged original can be observed.
Its admission still requires all the existing checks. An older unmarked approval with a
missing head, a contradictory record or a detected gap in the listing retains an unknown
floor unless stronger adverse evidence stands.

#856 can recheck that the pinned decision is still current against these captured commands.
The production authority still needs an independently established human-only owner action,
complete ordered original history at command creation and evidence identifying the actual
reviewer and all contributors to the exact diff. #867 tracks complete archive discovery.
