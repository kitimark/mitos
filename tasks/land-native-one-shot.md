# Land one synthetic Mitos PR from a native owner comment

goal: On a fresh owner command for one explicitly armed fixture PR, publish a leased replay if needed, wait for normal required PR CI and submit one exact-head GitHub rebase merge.
touches: .github/workflows/land-one-shot.yml, .github/scripts/land-once/land.py, .github/scripts/land-once/test_land.py, gate/land-native-one-shot-test.sh, labs/land-native/README.md, tasks/land-native-one-shot.md, ops/runs/2026-12-05/land-native-one-shot-builder-1.json
checks: bash gate/land-native-one-shot-test.sh, bash gate/land-worker-test.sh, workflow pins, retirement and run-log checks, local drift/pin/scope review and PR CI.

## Design

modules: A created-comment workflow checks out the event's pinned main. One serial job validates the repository variable, original personal-owner command, retained run evidence, two branch tips, synthetic change and required check before one normal merge request. The tests use the workflow script entry point with a real local Git transport and fixture GitHub responses.

authority: The owner arms a single same-repository PR on a fixed source ref. GitHub enforces its current merge permissions and required rules. The experiment accepts the last-read cutoff for target, base and withdrawal. Retained run and comment evidence prevents automatic resubmission. The endpoint has no expected target/base or cancellation predicate. A lost response needs owner inspection.

library: Python standard library and the existing local Git replay helper. The test harness uses the repository's existing PyYAML dependency.
