#!/usr/bin/env bash
# A report, not a gate: which CI units the pull request leaves unchanged, and the test time they
# stand for (plan/ci-cache.md, Stages). The base commit's gate computes the keys from the files of both
# commits, and nothing is built from the pull request. The workflow, the setup action and this script
# are the pull request's own, so it can change what is printed here. That is enough for a report, and not
# for skipping a check. Neither prove nor gate waits for this job, and a
# failure here is a warning.
# Usage: units-report.sh   on a checkout of a pull request's merge commit and its first parent
set -euo pipefail
cd "$(dirname "$0")/../.."
work=${RUNNER_TEMP:?}/units-report
summary=${GITHUB_STEP_SUMMARY:-/dev/null}

report() {
  rm -rf "$work" && mkdir -p "$work" &&
    git worktree add --quiet --detach "$work/head" HEAD &&
    git checkout --quiet --detach HEAD^1 &&
    { [ -f gate/MitosGate/UnitsCli.lean ] || { echo "The base commit has no table of units."; return 1; }; } &&
    timeout 480 lake build --wfail mitos-gate &&
    timeout 300 .lake/build/bin/mitos-gate units report . "$work/head" > "$work/report.md" &&
    tee -a "$summary" < "$work/report.md"
}

report || echo "::warning::there is no report of the unchanged CI units; every check still runs"
