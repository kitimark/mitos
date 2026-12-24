# Engineering tool tests

From a checkout with the repository toolchain, run these offline correctness tests with

```sh
lake test -- --suite BenchTest.Suite.Compare --suite PRTest.Suite.Land
```

The [benchmark trial](Bench/README.md#correctness-tests) uses the real comparison
command and gate. A worker that reports a different result must fail even with a
faster time and a matching manifest. Elapsed time has no acceptance threshold.
The PR suite replays a synthetic owner event against Land, supplies a failed and
then a successful paginated read, and advances a fake clock. It checks the read
command, retry time, visible request and withdrawal without contacting GitHub.

## Adding a suite

Put a direct child in `tools/BenchTest/Suite/` or `tools/PRTest/Suite/`. Declare
one `@[mitos_suite]` with `module := this_module%`. Record meaningful checks with
`expect`. Give independent suites their own files. Add
the suite's row to `gate/MitosGate/Workflow/Units.lean`, with the files it reads. For a child process, check
its status and its expected output so skipping a test cannot count as success.
Place other fixtures outside these directories.

Use `TestSupport.tracked` to check external commands and inputs against the
checkout. `TestSupport.offline` runs a subprocess with a temporary home, the
toolchain paths and explicit fixture variables. It clears ambient credentials.
Supply fake network adapters separately. Link imported helpers through
`MitosGateTest.Main` so the driver calls compiled code. The import table excludes
test modules from production code.

## What CI verifies

The base selects lanes. A change to any tool or shared helper selects every
lane, including all four Lean shards. This also applies to the usage parity
input `.agents/scripts/pilot-usage.py`. The driver partitions one sorted list
of gate, benchmark and PR paths. `prove` reconstructs the three inventories
from Git and checks the run, commit, tree, shard and every suite's path,
source hash, status and log name. For each tool it checks that the log names
that suite and contains a nonempty set of passing checks with a matching
summary. These consistency checks trust the workflow and driver. A producer
that fabricates every record and log is outside their scope.

Main and nightly keep the full inventory. The native boundary checks keep
their own records. The required check remains `gate`.
