#!/usr/bin/env bash
# The parts of the CI unit check/oracles (gate/MitosGate/Workflow/Units.lean). The eval lane runs each
# through mitos-gate units run, in a folder that holds only the files that the unit declares, so what a
# part fetches or builds there is gone when it ends.
set -euo pipefail
cd "$(dirname "$0")/../.."
go_bin=${RUNNER_TEMP:?}/go-$(tr -d '[:space:]' < eval/diff/.go-version)/go/bin

case ${1:-} in
  diff)
    .github/scripts/install-go.sh
    eval/oracle/trace/fetch-pins.sh "$PWD/eval/oracle/testdata/upstream/GoMod"
    lake --dir eval/diff build --wfail
    lake --dir eval/diff exe mitos-diff pins eval/diff eval/oracle/testdata/upstream/GoMod
    PATH="$go_bin:$PATH" lake --dir eval/diff test --wfail
    ;;
  oracle)
    .github/scripts/install-go.sh
    PATH="$go_bin:$PATH" eval/oracle/test.sh
    ;;
  lean-imports)
    eval/oracle/trace/fetch-pins.sh "$PWD"/eval/oracle/{leanimport,leanimpact}/testdata/mitos
    lake --dir eval/score exe lean-imports compare eval/oracle/leanimport/testdata/{headers,workspace,mitos}
    lake --dir eval/score exe lean-imports admitted eval/oracle/leanimport/testdata/{headers,workspace,mitos}
    lake --dir eval/score exe lean-imports impact eval/oracle/leanimpact/testdata/{workspace,mitos}
    lake --dir eval/score exe lean-imports differential
    ;;
  trace-labels)
    eval/oracle/trace/fetch-pins.sh
    lake --dir eval/score exe trace-labels
    ;;
  *) echo "usage: oracles.sh diff | oracle | lean-imports | trace-labels" >&2; exit 2 ;;
esac
