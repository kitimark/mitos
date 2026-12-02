# Run the five review evidence suites in CI (#819)

goal: Give independent reviewers a hosted baseline for the review evidence already on main.
statement: An executable gate suite builds the native gate and both Lean fixture modules, then runs the existing comparison, publication, admission, capture and receipt-writer Python suites.
touches: gate/review-evidence-test.sh, tasks/819-review-evidence-ci.md, ops/runs/2026-12-02/819-review-evidence-ci-builder-1.json
checks: Run `gate/review-evidence-test.sh` from outside the repository. Confirm its exit and all five suites, then check the hosted shard record for the PR.

Design: n/a (test launcher). The existing gate-suite inventory assigns each executable to one shard. Its runner executes suites sequentially within a checkout. One incremental Lake build prepares all three targets before the Python commands start.
