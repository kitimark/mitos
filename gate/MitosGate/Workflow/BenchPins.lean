module

public import MitosGate.Yaml
public import MitosGate.Workflow.PinNode

public section

namespace MitosGate.Workflow.BenchPins

/- Pin the entire decoded workflow, including step order, token scope, time and
artifact bounds. The benchmark stays in the unprivileged mint inventory too. -/
private def expected := r#"name: Sample benchmark
run-name: Sample PR ${{ github.event.issue.number }} request ${{ github.event.comment.id }}
on:
  issue_comment:
    types: [created]
permissions: {}

jobs:
  measure:
    if: >-
      github.repository == 'kitimark/mitos' && github.repository_id == '1448527965' &&
      github.ref == 'refs/heads/main' && github.run_attempt == 1 &&
      github.actor_id == '31288625' && github.event.issue.pull_request &&
      !github.event.comment.performed_via_github_app && contains(github.event.comment.body, '/bench')
    concurrency:
      group: bench-sample
      queue: max
    runs-on: ubuntu-24.04
    timeout-minutes: 90
    permissions:
      contents: read
      pull-requests: read
      actions: read
    env:
      LAKE_NO_CACHE: '1'
    outputs:
      head: ${{ steps.request.outputs.head }}
      digest: ${{ steps.upload.outputs.artifact-digest }}
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0
        with:
          ref: ${{ github.sha }}
          persist-credentials: false
      - run: python3 -IB .github/scripts/bench/dispatch.py filter
        id: filter
      - if: steps.filter.outputs.sample == 'true'
        run: |
          .github/scripts/install-elan.sh
          .github/scripts/install-toolchains.sh
      - if: steps.filter.outputs.sample == 'true'
        id: request
        env:
          GH_TOKEN: ${{ github.token }}
        run: python3 -IB .github/scripts/bench/dispatch.py request
      - if: steps.request.outputs.head != ''
        env:
          BENCH_HEAD_SHA: ${{ steps.request.outputs.head }}
        run: |
          .github/scripts/install-bubblewrap.sh
          sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
          lake build --wfail mitos-gate mitos-bench
          lake -d run build --wfail mitos-run
          git -c fetch.fsckObjects=true fetch --no-tags --depth=1 https://github.com/kitimark/mitos.git "$BENCH_HEAD_SHA"
      - if: steps.request.outputs.head != ''
        env:
          GH_TOKEN: ${{ github.token }}
          BENCH_HEAD_SHA: ${{ steps.request.outputs.head }}
          BENCH_BASE: ${{ github.sha }}
        run: python3 -IB .github/scripts/bench/dispatch.py recheck
      - if: steps.request.outputs.head != ''
        env:
          BENCH_HEAD_SHA: ${{ steps.request.outputs.head }}
          BENCH_BASE: ${{ github.sha }}
        run: |
          env -i HOME="$HOME" PATH="$PATH" timeout -k 10s 60m .lake/build/bin/mitos-bench compare --base "$BENCH_BASE" --head "$BENCH_HEAD_SHA" --profile sample --out "$RUNNER_TEMP/compare" >/dev/null 2>&1 || {
            status=$?
            stage="startup"
            if [[ -f "$RUNNER_TEMP/compare/stage" ]]; then
              read -r stage < "$RUNNER_TEMP/compare/stage"
            fi
            echo "::error::Sample comparison exited $status. Last checkpoint: $stage"
            exit "$status"
          }
      - if: steps.request.outputs.head != ''
        env:
          BENCH_HEAD_SHA: ${{ steps.request.outputs.head }}
          BENCH_BASE: ${{ github.sha }}
        run: python3 -IB .github/scripts/bench/publish.py pack
      - if: steps.request.outputs.head != ''
        id: upload
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02 # v4.6.2
        with:
          name: bench-sample
          path: ${{ runner.temp }}/bench.json
          if-no-files-found: error
          retention-days: 1

  publish:
    needs: measure
    if: always() && !cancelled() && github.run_attempt == 1 && needs.measure.outputs.head != ''
    concurrency:
      group: bench-publish
      queue: max
    runs-on: ubuntu-24.04
    timeout-minutes: 10
    permissions:
      contents: read
      pull-requests: write
      actions: read
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0
        with:
          ref: ${{ github.sha }}
          persist-credentials: false
      - run: |
          .github/scripts/install-elan.sh
          .github/scripts/install-toolchains.sh
      - env:
          GH_TOKEN: ${{ github.token }}
          BENCH_HEAD_SHA: ${{ needs.measure.outputs.head }}
          BENCH_BASE: ${{ github.sha }}
          BENCH_RESULT: ${{ needs.measure.result }}
          BENCH_DIGEST: ${{ needs.measure.outputs.digest }}
        run: python3 -IB .github/scripts/bench/publish.py publish
"#

def holds (d : Yaml.Doc) : Bool :=
  match Yaml.read expected with
  | .ok pin => PinNode.same d.root pin.root
  | .error _ => false

end MitosGate.Workflow.BenchPins
