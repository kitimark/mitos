# Retain an owner hold during a push

goal: Preserve an authenticated ordinary PR withdrawal when the original head is ambiguous.
touches: gate/land_capture.py, gate/land_current_review.py, gate/MitosGate/SnapshotCli.lean, gate/test_land_capture.py, gate/test_land_current_review.py, gate/test_land_review_routes.py, tasks/819-trusted-capture.md, tasks/836-owner-hold-during-push.md, ops/runs/2026-12-03/836-owner-hold-during-push-builder-1.json
checks: `gate/review-evidence-test.sh`

## Design

library: Reuse the original owner and exact REST-copy checks, the existing creation-head
resolver, the archived receipt fold and the shared snapshot and hook decision.

A push in the same second as a command can make its creation head unknowable. After the
opening, owner channel, original comment and REST copy have been verified, capture can
save a `/hold` with a null head and the receipt history it observed. A hold withdraws
authorization for the PR. Both ordinary readers honor it while visible and retain the
withdrawal from its verified archive if the original comment disappears. A known adverse
review still takes precedence. A later authenticated owner command must qualify under
the usual binding rules.

Bare and explicit approvals still require the verified creation head in the ordinary
entry points. Favorable admission also requires a complete original prefix, a review
independent of the contributors to the exact diff, and the selected publication's
unique receipt. The production authority and the merge handoff stay closed. #856 can
reject an older decision when this withdrawal is available on recheck. Atomicity at
the write remains with #856. An unread opening, unverifiable owner action or failed
receipt collection still prevents capture.
