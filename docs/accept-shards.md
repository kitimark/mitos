# Shards of plugin acceptance

Set `accept_shards` and `accept_jobs` in
[`ci-lane.sh`](../.github/scripts/ci-lane.sh). These are the only two settings
for PR acceptance. Start with one shard and five jobs. For two runners with
at most two simultaneous judgments each, use `accept_shards=2` and
`accept_jobs=2`. Both counts must be positive. Each shard must have work,
so the shard count cannot exceed the number of plugins.

The selector generates `accept-0` through `accept-(n-1)`. Each worker discovers
the same ordered plugin inventory with `accept --all --list`, lints all plugins,
then judges the plugins at zero-based indices congruent to its shard index
modulo the shard count. Each judgment uses the prebuilt paranoid gate and a
fresh build directory. The gate writes nothing in the checkout. The worker
checks the checkout against Git before and after the batch.

The planner requires the full configured group whenever acceptance is selected.
After a successful matrix, `prove` requires one artifact per configured worker
and rejects any extra artifact. It computes the partition again from its own
checkout and checks exact files, digests, gate transcripts,
case order and key counts after triage. Each slot 0 manifest binds the shard
index and count, the plugin inventory, revision, tree, run and build attempt.
The job limit controls scheduling only. A failed shard can be retried with
the successful shards from that build. After a new build or expired artifacts,
rerun all jobs.

To exercise two shards locally on Linux with Bubblewrap, start in a clean
checkout with the pinned toolchain and use a fresh directory.

```sh
set -eu
export LAKE_NO_CACHE=1 GITHUB_RUN_ID=1 MITOS_BUILD_ATTEMPT=1
export GITHUB_SHA=$(git rev-parse HEAD)
lake build mitos-gate
gate=.lake/build/bin/mitos-gate
out=$(mktemp -d)
for k in 0 1; do
  "$gate" accept-ci run --shard "$k/2" --jobs 2 "$out/accept-$k"
done
"$gate" accept-ci verify --shards 2 success "$out"
```

### Serial control

Pushes to main and manual [CI runs](../.github/workflows/ci.yml) retain
the serial lane. Use it to investigate discrepancies. A serial success
cannot stand in for the required PR manifest.

The [evidence suite](../gate-test/MitosGateTest/Suite/AcceptanceEvidence.lean)
exercises a failed child, a changed record and stale or missing evidence.
A manifest cannot authenticate a producer that controls both a log and its
digest. CI still relies on the workflow, gate and hosted jobs. Changes to
admission need owner review.
