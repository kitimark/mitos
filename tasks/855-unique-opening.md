# Require a unique original opening for capture

goal: Make explicit opening archive reads enforce the same PR-scoped uniqueness check as workflow capture.
touches: gate/land_capture.py, gate/test_land_capture.py, tasks/855-unique-opening.md, ops/runs/2026-12-03/855-unique-opening-builder-1.json
checks: `gate/review-evidence-test.sh`, `.claude/scripts/pre-pr-check.sh`

## Design

The original issue-comment event supplies the PR number. Look up the single active
`land-opening-<number>` artifact using the existing bounded GitHub listing. The explicit
`owner` and `review` modes then compare the caller's ID to the listed ID before reading
the local ZIP. The `created` mode downloads the listed ID. All three use the existing
provenance, archive digest and event checks before consuming an opening.

The offline cases cover missing and ambiguous listings, a different listed ID, a different
workflow or attempt, a conflicting archived revision, a reopened event and PR-head metadata
without an authenticated workflow revision. Existing fixtures cover substituted ZIP bytes
and successful reads of the unique synthetic archive.

## Release blocker

GitHub's real opening run reports the PR branch and original head. The signed-opening
reader checks that head against the original delivery and authenticates the main workflow
revision separately. A fresh, signed opening must still confirm the hosted certificate
and artifact shape. [Opening verification](https://github.com/kitimark/mitos/issues/855)
