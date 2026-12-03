# Route reviews after main advances

goal: Classify a pull request whose REST detail still reports an older main commit.
statement: none (REST reader)
touches: gate/MitosGate/SnapshotCli.lean, gate/snapshot-test.sh, .claude/hooks/pr-state.test.sh, gate/test_land_review_routes.py, tasks/819-ordinary-cutover.md, tasks/852-current-route-comparison.md, ops/runs/2026-12-02/852-current-route-comparison-builder-1.json, ops/runs/2026-12-03/852-current-route-comparison-builder-2.json
checks: `gate/snapshot-test.sh`, `gate/provenance-hook-test.sh`, `gate/review-evidence-test.sh`
budget: The issue specifies no iteration, wall-clock or token limit. Each local build has a 15-minute timeout or shorter.

## Design

library: Use the existing `Speech.isSha`, `SnapshotCli.comparison` and `SnapshotCli.localPathsAgree`.

The two reads of the open PR must agree on its reported base SHA, head ref, changed-file count and labels. Both must name the expected repository, PR number, main branch and head commit. The base reported by the PR may predate the separately read main tip. The route uses the comparison for that tip and the expected head. A contradictory response holds. An absent or capped response requires matching local Git paths for that pair.

The snapshot fixtures exercise the ordinary evidence hold and protection by label. The hook fixture runs the native binary against a protected file in a local repository. Each consumer has a case for a contradictory comparison and a case with no corroborating comparison. Issue #852 tracks the other items. [Issue #852](https://github.com/kitimark/mitos/issues/852)
