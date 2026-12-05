# Observe one positive owner command on Mitos

goal: Let the owner exercise one explicitly armed synthetic pull request and inspect the exact evidence available before a hosted merge.
touches: labs/land-smoke/preflight.py, labs/land-smoke/test_preflight.py, labs/land-smoke/README.md, gate/land-mitos-smoke-test.sh, tasks/land-mitos-smoke.md, ops/runs/2026-12-05/land-mitos-smoke-builder-1.json, ops/runs/2026-12-05/land-mitos-smoke-builder-2.json, ops/runs/2026-12-05/land-mitos-smoke-builder-3.json
checks: bash gate/land-mitos-smoke-test.sh, bash gate/land-worker-test.sh, live policy GET and local drift, pin and scope review.

## Design

modules: One local CLI reads current repository policy and arms only the named PR and immutable pins. It verifies a single known text addition against Git trees and reuses the merged worker's LocalGit replay. Tests call the operator entry point with fixture GETs and real temporary repositories. The existing gate test discovery runs the offline suite. The smoke runbook gives the owner's command sequence and cancellation cutoff.

authority: The observer has no remote write path, durable command or global queue. Only a freshly created visible native owner command counts. GitHub owns the required gate and merge policy. An independent target restriction, exact checkout evidence and well-defined base and cancellation semantics are prerequisites for any later writer. The owner requested a positive observation on Mitos. Failure scenarios are local fixtures.

library: Python's standard library, Git, GitHub CLI and the existing gate/land_local_git.py. No Lean change.
