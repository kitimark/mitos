# Run the graph suites alongside the root suites

goal: Unblock #1116 under #1121. Keep the same projection for both jobs, run the runner once and require both records.
touches: .github/scripts/ci-lane.sh, .github/scripts/ci-lane.test.sh, .github/scripts/ci-select.test.sh, .github/scripts/ci-select-mutants.test.py, .github/workflows/ci.yml, gate/MitosGate/Workflow/CiSelect.lean, gate/MitosGate/Workflow/CiShape.lean, gate-test/MitosGateTest/Suite/WorkflowCiShape.lean, gate-test/MitosGateTest/Suite/SuitesVerify.lean, tasks/P3-007-runner.md (lane names only), this file, ops/runs/2026-12-12/1121-pr-owner-1.json
must_not_touch: runner implementation, approval rules, Land, lane timeouts and suite discovery
checks: ci-lane.sh rules, lean-tests-0, run-tests-0 and prove. The owner reviews the workflow and gate changes.

The matrix uses its existing build artifact and one upload per lane. The two test lanes share the same row in the input table. Their separate suite inventories reject missing, duplicate, stale and failed records. The inventory of Git readers counts fixture reads only on the reviewed paths. A change to any count fails rules.

Completion requires a green integrated run including gate and the two job durations on #1121.
