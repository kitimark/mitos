# tasks/P3-001-ci-first.md

phase: 3
goal: CI accepts each record of examples/acme/accepted in its own job outside checks, with no workflow line per plugin, and builds and tests the new run/ project, which is red when run/ requires examples/acme or reads it while it builds.
statement: none (tooling task)
touches: .github/workflows/ci.yml (jobs plugins, accept and run-project; the accept step leaves checks-eval, prove requires both new results), .github/actions/setup/action.yml (four split-cache hash lists and boolean cache and save input validation), gate/MitosGate/AcceptAll.lean and gate-test/MitosGateTest/Suite/AcceptAll.lean (they replaced .github/scripts/accept-plugins.sh and accept-plugins.test.sh, #1017), .github/scripts/bump-lean.sh and bump-lean.test.sh, .github/scripts/run-boundary.sh and run-boundary.test.sh (new; since #1018 gate/MitosGate/RunBoundary.lean holds the script's static checks and gate-test/MitosGateTest/Suite/RunBoundary.lean replaces the test), gate/MitosGate/Workflow/CacheKey.lean (the key and restore rules for the four central cache blocks), gate/MitosGate/Workflow/CiShape.lean (the job pins), .github/scripts/gate-tests.test.py (prove's needs and last step), gate/MitosGate/Workflow/NoCache.lean (`expectedJobs`), run/lakefile.toml, run/lean-toolchain, run/lake-manifest.json, run/Main.lean, run/test.sh, tasks/P3-001-ci-first.md, ops/runs/<UTC date>/P3-001-builder-<attempt>.json
must_not_touch: statements.lock, models.lock, eval/cheats/, examples/, eval/, core/, .github/workflows/nightly.yml, docs/process.md, plan/, the rest of gate/
checks: build, imports, lock, accept-toy (`lake exe mitos-gate accept --all --record`), cheats (no case changes); the script tests bump-lean, gate-tests.test.py; `lake test -- --suite AcceptAll`, `lake test -- --suite RunBoundary`, `lake test -- --suite WorkflowCacheKey`, `lake test -- --suite WorkflowCiShape`, `lake test -- --suite WorkflowPins`, gate/workflow-diff.sh, `lake test -- --suite WorkflowNoCache`, .github/scripts/land-retirement.test.sh; .github/scripts/run-boundary.sh; lake --dir run build && run/test.sh; shellcheck on each new or changed shell script; run-log check; the PR's own CI run
budget: 6 iterations · 5h wall · no prior token number (P2-012 is the nearest row)
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Superseded by the CI v2 PR (#902): the records and `run/` run in the `accept` and `core` lanes of
  `.github/scripts/ci-lane.sh`, and `test_prove_fails_unless_accept_and_run_project_succeeded`
  became `test_prove_fails_unless_every_job_succeeded`.
- The December 6 rebase note records the current four-block cache layout and the disposition
  of #809. Counts and paths in the design sketch and earlier run receipts refer to their named bases.
- Plan row P3-001 in `plan/phase-3.md:235`, issue #662. Class B: it touches `.github/` and
  `gate/`, so the owner merges it. Wave W2: it starts after this plan's merge (#616) and the
  Phase 2 review (#702). Its Paths row is `plan/phase-3.md:335`. The plan's reason for the row is
  "CI first" (`:103-114`). Exit criterion 7 (`:50`) reads the jobs this row makes.
- Later rows rely on it. P3-007 fills `run/` (`:341`, `:377`). The plugin rows P3-013 to P3-015
  add a record and touch no `.github/` file (`:114`). P3-016 changes the nightly jobs.
- The original design came from two independent candidates and a blind judge. The base is candidate 1.
  The root's synthesis added grafts from candidate 2 and changes that neither candidate had. This
  file is the merged design. Where the synthesis and the base differ, the synthesis wins.
- When the build may start: #702 is closed, and #696 and #690 merged on 2026-11-29, so the build
  may start once this design merges. The build PR is the owner's merge (`.github/`, `gate/`). It
  is trust-critical, so it gets two verifiers.

## Design
depth: build. The base sketch is the whole change before the grafts. Its script tests, the
workflow pins and the `run/` build ran on the sketch (see Evidence so far). The grafts below are
not in the sketch. `run-boundary.sh` and `run-boundary.test.sh` are given whole in this file, grafts
included (see "`run-boundary.sh`, as designed" and "`run-boundary.test.sh`, as designed"), and so
are the lines that round 3 adds to `accept-plugins.sh` and its test (see "`accept-plugins.sh`: the
lines of round 3"). The accept legs and the bubblewrap gates run only in CI.

revisit_when: re-check when `ci.yml`'s jobs, timeouts or cache blocks change on `main` before the
build PR opens. #690 and #696 have merged (see "The CI PRs that landed first"), and the file is
written for `main` at c452243.

modules: one topic per file. Line counts are the sketch's, except one budget and the two
`run-boundary` files. The budget counts the file after the grafts. The two `run-boundary` files
are given whole below, so their counts are exact. The sketch's own count follows each.
- `.github/scripts/accept-plugins.sh`: reading the record set, its match with `Plugins/`, and one
  accept per record. About 60 lines (the sketch: 57, and 60 with the lines of round 3); its own
  layout.
- `.github/scripts/accept-plugins.test.sh`: cases A1 to A26, 33 `ok` lines (A18, A22 and A25
  print three each, and A26 two). A budget of about 160 lines (the sketch: 130, and 154 with the
  lines of round 3, before the other grafts); its own layout.
- `.github/scripts/run-boundary.sh`: what `run/` may depend on, that it holds only regular files
  and directories, that `run/lakefile.toml` fits a closed schema, and its build with `examples/`
  moved aside. 126 lines as designed below (the sketch: 42); copies the `fail` and `::error::`
  layout of `accept-plugins.sh`.
- `.github/scripts/run-boundary.test.sh`: cases B1 to B42 on small Lake trees (B2 is B2a and B2b,
  so 43 cases, and B17, B18 and B27 print a control line too, so 46 `ok` lines). The case table
  below names each case's control, or why it has none. 227 lines as designed below (the sketch:
  95); copies the fresh-tree and check layout of `accept-plugins.test.sh`. Since #1018,
  `gate-test/MitosGateTest/Suite/RunBoundary.lean` replaces it, with a case under each label, and
  `mitos-gate run-boundary` (`gate/MitosGate/RunBoundary.lean`) makes the script's static checks.
- `.github/workflows/ci.yml`: jobs `plugins`, `accept`, `run-project`, and prove's funnel step.
  About 90 lines added and 3 removed; copies the job layout of `gate-tests`.
- `.github/actions/setup/action.yml`: the three modes of the `cache` input. About 25 lines added.
- `.github/scripts/bump-lean.sh`: the one workspace list. Net about −10 lines.
- `run/lakefile.toml`, `run/lean-toolchain`, `run/lake-manifest.json`: the runner package. Copies
  `eval/diff/lakefile.toml` and `examples/acme/lake-manifest.json`, one level up.
- `run/Main.lean`: the stub runner. 7 lines.
- `run/test.sh`: the runner's test. 10 lines; P3-007 replaces it.

types: none in Lean. The shell contract is in "The contract later rows rely on".

statements: none (tooling task). The fixtures below pin each rule.

reuse: `actions/cache/restore@v4` (as `checks`, `gate-tests` and `cheat-shard` use it), the setup
action (as nightly uses it), the stray-file checks that `accept-plugins.sh` already has, and jq
(already in every workflow image).

library: `run/Main.lean` defines only the scaffold entry point. It imports `Mitos.Core.Spec`
and `Mitos.Impl.Resolve` and uses `IO`, `UInt32` and `IO.eprintln` from Init. There is no
generic lemma, bridge theorem or new library dependency. This rebase changes no Lean gate file.
The runner inherits core's pinned Mathlib through its sole dependency at `../core`. The stub
introduces no theorem and its executable entry point needs only Init operations.

fixtures:
- `accept-plugins.test.sh` A1 to A22, as in the sketch, with stub lake. A10 also fails when a
  line of `accept-plugins.sh` assigns a `PLUGINS` array again
  (`grep -qE '^[[:space:]]*(declare[[:space:]]+-a[[:space:]]+)?PLUGINS=' ... && fail`).
- A23 to A26 (new), exactly as given in "`accept-plugins.sh`: the lines of round 3":
  - A23: `--list` sorts in the C locale. The case's tree holds only the records and plugins `Zed`
    and `alpha`, and `--list` must print `["Zed","alpha"]`. The case runs the script under the
    first locale that `locale -a` lists as `en_US.UTF-8` or `en_US.utf8` (matched without regard
    to case), where a glob sorts `alpha` first. On a machine with no such locale it runs under
    the caller's locale, which pins nothing there, and its `ok` line leaves out the locale.
  - A24: a record that is a symbolic link to a regular file outside `accepted/` is red before any
    accept, with "not a record". It pins the `! -type f` half of the `accepted/` stray check,
    which no sketch case pins: A6's temp file fails the name pattern too.
  - A25: a record of two JSON documents, the wrong model first, is red before any accept, in
    each of the three modes, with "is not one JSON document". `jq -e` keeps the last result, so
    without the new line the record passes.
  - A26: `--record ""` and `--no-record ""` are usage errors (exit 2). Without the new check an
    empty name accepts every record.
- `run-boundary.test.sh`, with real Lake, exactly as given in "`run-boundary.test.sh`, as
  designed". Since #1018 these are cases of `Suite.RunBoundary`, under the same labels. It keeps
  the sketch's B1 to B14, with the changes that section lists. Then:
  - B15 (new): `run/lean-toolchain` differs by one byte from the root `lean-toolchain` (one more
    newline). Red.
  - B16 (new): the lakefile gains a git require of a local repository (no network), and
    `run/lake-manifest.json` stays as committed. Red at the lakefile schema. Lake refuses it too,
    with `dependency 'evil' not in manifest`, which its `refuses` line checks.
  - B17 to B21 (new): the `defaultTargets` rule of the lakefile schema. B17 a `lean_lib` and B18 a
    `lean_exe` that `defaultTargets` leaves out, B19 no `defaultTargets`, B20
    `defaultTargets = []`, B21 a `lean_lib` that is not a table. Their messages and controls are
    in "The lakefile schema of `run-boundary.sh`".
  - B22 to B24 (new): the file-kind refusal of links. B22 a directory link under a glob of a listed
    library, which dangles once `examples/` is moved aside, B23 a link to a file inside `run/`,
    and B24 a `run/lean-toolchain` that links to the root one.
  - B25 (new): the manifest check after the build. B26 and B27 (new): the manifest allowlist
    compares each entry field for field, so a `configFile` that names another file is red.
  - B28 (new): a manifest that lists acme while the lakefile requires only core. It pins the
    allowlist's path entry, which B2a pinned before the schema stopped B2a first.
  - B29 to B37 (new): one case for each class of key or value outside the lakefile schema. B29 a
    `srcDir` outside `run/` whose glob follows a directory link there into `examples/`, B30 a
    `globs` inside `run/`, B31 a require of `mitos-core` at another path, B32 a second require,
    B33 a lakefile `packagesDir` in `examples/`, B34 a `buildDir`, B35 an `input_file`, B36 a key
    that Lake does not know, B37 a `roots` entry that is not a module name.
  - B38 (new): a fifo under `run/`. B39 (new): a file under `run/.lake` that git tracks. B40 (new):
    a manifest of two JSON documents. B41 (new): a build that makes a new `examples/`. B42 (new):
    a `defaultTargets` entry that names no target of `run/`.
  - B2a, B2b, B3, B4 and B16 now stop at the lakefile schema, which runs before the manifest
    allowlist and the build, so each expects the schema's message. Each keeps its control:
    `relist` or `builds`, or `refuses` for B2b and B16. Lake refuses B2b and B16 with
    `dependency '<name>' not in manifest` (read, not run: see "What Lake does, read in its
    source"). If real Lake builds either tree instead, its `refuses` line fails, and the builder
    reports that as a deviation from this design.
  - Each case states its control, or why it has none, in the case table. A control shows that the
    case is red for its stated reason.
  - `relist` must succeed: it deletes the manifest, then runs `builds`. The sketch ended it in
    `|| true`, which hid a failed relist.
- `bump-lean.test.sh`: "every tracked workspace is updated", tied to
  `git ls-files '*lake-manifest.json'`.
- `gate-tests.test.py`: `test_prove_fails_unless_accept_and_run_project_succeeded` runs prove's
  last step for each pair (`ACCEPT`, `RUN_PROJECT`) of statuses from `success`, `failure`,
  `cancelled`, `skipped`, `timed_out`, the empty string and the unknown value `bogus`. That is 49
  pairs. Only (`success`, `success`) exits 0, and it prints no `::error::` line. Every other pair
  exits 1 and prints exactly one `::error::` line: `::error::accept ended <ACCEPT>` when `ACCEPT`
  is not `success`, because the step exits there, and otherwise
  `::error::run-project ended <RUN_PROJECT>`. So a pair with both statuses bad prints only the
  accept line, and the empty status prints `::error::accept ended ` with nothing after it. Also
  the new mutations of the workflow shape, which are now cases of `Suite.WorkflowCiShape`.
- `gate/MitosGate/Workflow/CiShape.lean` and `lake test -- --suite WorkflowCiShape`, which replace
  `cheat-shard.test.sh`: the new job pins, 18 in all, written on `main`'s check. The sketch's hunk
  for this file was made on 2070951, and 5 of its 6 hunks do not apply at c452243 (see Evidence
  so far). So the builder carries every pin over by hand:
  - The four pins of c452243 that fail on the simulated `ci.yml`:
    - the checkout count becomes 9 and 9, which is 6 plus `plugins`, `accept` and `run-project`;
    - the timeout list gains `plugins 5`, `accept 20` and `run-project 20` after `cheat-shard 30`;
    - the job list, which is read from the timeout list, gains the three jobs;
    - prove's `needs` becomes `[checks, checks-eval, gate-tests, cheat-shard, accept, run-project]`.
  - prove's last step has `ACCEPT: ${{ needs.accept.result }}` and
    `RUN_PROJECT: ${{ needs.run-project.result }}`, and the two exit lines of "The CI graph".
  - `plugins` has the event rule of `checks`.
  - `accept` and `run-project` each have `needs: plugins` and no `if` of their own, and each passes
    `cache: restore` to the setup action.
  - The `accept` matrix is `plugin: ${{ fromJSON(needs.plugins.outputs.names) }}`, with
    `fail-fast: false`.
  - `plugins` runs `names=$(.github/scripts/accept-plugins.sh --list)` as a line of its own, so a
    failed `--list` stops the step before it writes the output.
  - The test's job loop also reads `plugins`, `accept` and `run-project`.

  With these pins ported onto `main`'s test, the test passes on the simulated `ci.yml`. Each pin
  fails on a tree that lacks its line.
- `gate/MitosGate/Workflow/CacheKey.lean` and `lake test -- --suite WorkflowCacheKey`, which replace
  `cache-key.test.sh` (8 blocks: 7 at c452243, plus the setup action's restore block): the same rules.
  `lake-no-cache-check.py`: `accept` and `run-project` in `EXPECTED_LAKE_JOBS`, 10 jobs and not
  `plugins`, and the one `LAKE_STEP_RE` line of "For later steps in the new jobs". Its run on the
  simulated `ci.yml` pins 10 jobs and rejects 33 mutations; at c452243 it pins 8 and rejects 29.

cut_line: ships the record-driven accept matrix, the prove funnel, the `run/` stub with its
boundary check and test, the split-cache keys, restore-only setup and one workspace list in
`bump-lean.sh`. P3-007 implements the runner. A rules PR owns the runner-specific check-matrix rows.

deferrals: the following were the design-time dispositions. #729 delivered the shared
restore-only setup before the December 1 rebase. The December 6 contract above the CI graph
describes the current cache behavior.
- From this row to a rules PR (`docs/process.md`, owner-kept): two "What runs where" rows.
  "`run/` requires only core and builds without `examples/`" (`.github/scripts/run-boundary.sh`),
  and "`run/` builds and passes its test" (`lake --dir run build && run/test.sh`).
- From this row to a follow-up issue (CI and toolchain): `gate-tests` and `cheat-shard` use the
  setup action with `cache: restore`, as #168 planned. It frees about 2.5 million of the YAML
  reader's line-work budget (measured on the sketch: 13721017 to 11264146). It edits
  `gate-test/MitosGateTest/Suite/WorkflowPins.lean` (the cache-logs cases), whose predecessor pins name
  `actions/cache/restore@v4`.
- From this row to a follow-up issue: a second `restore-keys` fallback (`lean-`), so that a key
  change restores the last cache instead of starting cold. It edits `CacheKey.lean` (its `keyPrefix`
  and the `WorkflowCacheKey` cases) and LandPins.
- To P3-007: all of `run/` but `run/lean-toolchain`, `run/test.sh`, and its CI use (see the
  contract).
- To P3-016: a canary build of `run/` on the candidate toolchain. `nightly.yml` is must-not-touch
  here.

owner_decisions:
- Settled by the plan (#616): one accept job per record, outside `checks`; `accept-plugins.sh`
  takes each plugin and model from `accepted/*.json`; the `PLUGINS` array goes, and the check that
  `Plugins/` and the records match stays; `run/` requires core, not `examples/acme`; the 6 cached
  paths stay, so `run/.lake` is not cached; `run/` points its packages at `core/.lake/packages`;
  the row is class B; after P3-001 a plugin PR touches no `.github/` file.
- The root's defaults, not owner rulings, are in "Plan lines this design changes" and "Root
  defaults" below. An owner answer replaces a default.

## Done when
- [ ] all `checks` pass locally (namespace-dependent checks are recorded below)
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)

## The contract later rows rely on

**For a plugin row (P3-013 to P3-015, P3-016).**
- A record is `examples/acme/accepted/<P>.json`. `<P>` matches `[A-Za-z][A-Za-z0-9_]*`. Its
  `.plugin` is `<P>`, and its `.model` is `Models.<P>.model`. `examples/acme/Plugins/<P>.lean`
  exists and is a regular file. Nothing else is in `accepted/` or `Plugins/`.
- Each `accept (<P>)` matrix leg has a 20-minute limit. After all records pass gates 0 and 1, it runs
  `lake exe mitos-gate accept --workspace examples/acme --plugin <P> --model Models.<P>.model --paranoid --record`.
  It fails unless the committed record is byte for byte what the gate wrote, and the gate left no
  other file. `prove`, and so `gate`, is red unless every leg passed. The PR touches no
  `.github/` file.
- `mitos-gate accept --all --list` prints the record names as one compact JSON array, one name per
  record, sorted in byte order (the C locale), such as `["GoMod","ToyRequire"]`, and runs nothing.
  `--lint-only` runs gates 0 and 1 for every record and takes no plugin argument. `--record [<P>]`
  and `--no-record [<P>]` run every record, or the one named (`AcceptAll.parseArgs`). Every mode
  first checks the records and `Plugins/` against each other before invoking the gate. Exit 0 means the selected operation
  succeeded. Record mode requires full acceptance. Lint mode ends after gate 1 and writes no
  records. Exit 1 means a failed check and exit 2 means a usage error.
- The error lines name the rule. Examples: "`Plugins/` holds [..] and `accepted/` holds records
  for [..]"; "`<record>` does not name the model Models.X.model, the one plugin X is judged
  against"; "`accepted/` holds no record …".

**For P3-007 (the runner).**
- `run/` is the Lake package `mitos-run`. It has `packagesDir = "../core/.lake/packages"`, one
  require (`mitos-core` at `../core`), `warningAsError = true`, and the `lean_exe` `mitos-run`
  with root `Main`. Its committed `run/lake-manifest.json` lists `«mitos-core»` at `../core` and
  core's git packages at core's revisions, and nothing else, each entry field for field as Lake
  writes it: the `«mitos-core»` entry is exactly the one in the allowlist of "`run-boundary.sh`,
  as designed" (its `configFile` is `lakefile.toml`), and each git entry equals core's entry in
  every field but `inherited`. The sketch's `run/lake-manifest.json`, which Lake wrote, passes
  this against `core/lake-manifest.json` at c452243, as at 25ddbd4. It is one JSON document. A
  new require, or a `lakefile.lean`, needs a `gate/` change (`gate/MitosGate/RunBoundary.lean`
  since #1018).
- `run/lakefile.toml` fits the closed schema of "The lakefile schema of `run-boundary.sh`". It
  has the top-level keys `name = "mitos-run"`, `defaultTargets`, `packagesDir =
  "../core/.lake/packages"`, the one require, an optional `[leanOptions]` table of the three
  boolean options `warningAsError`, `autoImplicit` and `relaxedAutoImplicit`, and its targets.
  Each `[[lean_lib]]` has a `name` and optional `roots`, and each `[[lean_exe]]` has a `name`, a
  `root` and an optional boolean `supportInterpreter`. So no target has a `srcDir` or `globs`,
  and a library lists its root modules in `roots`. A key or value outside the schema needs a
  `gate/` change, which the owner merges.
- `run/` holds only regular files and directories, outside `run/.lake` (which `run-boundary.sh`
  deletes before the build). This holds for a link that points into `examples/`, inside `run/`
  or anywhere else, and for `run/lean-toolchain`. A file that `run/` needs twice is copied, not
  linked. Git tracks no file under `run/.lake`.
- Every library and executable of `run/` is in `defaultTargets`: the `name` of each `[[lean_lib]]`
  and `[[lean_exe]]` is in it, it names nothing else, and it is not empty or missing. So the
  boundary's bare build reaches every target. This rule is part of the schema.
- `run/lean-toolchain` is byte-equal to the root `lean-toolchain`. P3-007 owns the rest of `run/`.
- The `run-project` job runs with `LAKE_NO_CACHE=1` and a 20-minute limit, in this order:
  1. the setup action with `save: "false"` (cache restored, elan, the toolchain, bubblewrap and
     the user-namespace sysctl);
  2. `lake build` at the root, so `.lake/build/bin/mitos-gate` exists for `mitos-gate extract`;
  3. `run-boundary.test.sh` (since #1018, `Suite.RunBoundary` in `lake test`);
  4. `run-boundary.sh`, which deletes `run/.lake` and builds `run/` with `examples/` moved aside;
  5. `run/test.sh` from the repository root, with `examples/` back in place.
  `run/test.sh` passes when it exits 0. P3-007 may rewrite it freely.
- `run-boundary.sh [<root>]` checks, in order: no leftover `.lake/run-boundary.*` folder;
  `examples/` and `run/` exist and are not symlinks; no `run/lakefile.lean`; `run/lakefile.toml`,
  `run/lake-manifest.json` and `core/lake-manifest.json` are regular files; nothing under `run/`
  outside `run/.lake` but regular files and directories; in a git work tree, no tracked file
  under `run/.lake`; `run/lean-toolchain` equals the root `lean-toolchain`; `run/lakefile.toml`
  fits the schema (`python3 -I` with `tomllib`, see below; Lake's own TOML reader since #1018);
  `run/lake-manifest.json` is one JSON document, and the manifest allowlist (jq: `packagesDir` is
  `../core/.lake/packages`; the only non-git package is `«mitos-core»` at `../core`, field for
  field; the git packages equal core's in every field but `inherited`). Then it deletes
  `run/.lake`, moves `examples/` to a hold folder `.lake/run-boundary.XXXXXX`, sets the traps,
  saves a copy of the manifest in the hold folder, and runs `lake --dir run build`. After the
  build, no new `examples/` exists, and the manifest must equal the saved copy (`cmp`; in CI this
  is the same as `git diff --exit-code run/lake-manifest.json`). An EXIT trap moves `examples/`
  back when no `examples/` is in its place, and HUP, INT and TERM exit through it
  (`trap 'exit 129' HUP`, `trap 'exit 130' INT`, `trap 'exit 143' TERM`). The lines are in
  "`run-boundary.sh`, as designed". Since #1018, `mitos-gate run-boundary` makes the checks from
  `examples/` and `run/` to the manifest allowlist, with Lean's JSON parser in place of jq, and
  `mitos-gate run-boundary --built` checks the public `main` after the build. The script keeps
  the rest.
- `run/.lake` is not cached, so each run builds the modules of `run/`. Core's builds come from
  the cache.
- `run/` gets Mathlib through core's require (see `library:`).

**For a toolchain bump and the canary.**
- `bump-lean.sh` has one list, `workspaces=(. examples/acme eval/score eval/mutants eval/diff run)`,
  in update order, after core. A new workspace with a tracked `lake-manifest.json` must join it,
  or `bump-lean.test.sh` ("every tracked workspace is updated") fails.

**For the cache.**
- All four Lean cache blocks are in `.github/actions/setup/action.yml`: a save and restore
  block for Elan, and a save and restore block for Lake. Elan hashes the installer and six
  toolchains (7 inputs). Lake hashes all 13 tracked toolchains and manifests. The runner
  toolchain contributes to both keys and its manifest contributes to the Lake key.
- Elan caches `~/.elan`. Lake caches `.lake`, `core/.lake`, `examples/acme/.lake`,
  `eval/score/.lake` and `eval/mutants/.lake`. Each runner boundary build starts from a clean
  `run/.lake`.
- Both new jobs set `save: "false"` on the setup action. Only CI's `checks` job can save these
  caches, on a push to `main`. The `read` and `capture` jobs in `record.yml` restore only.
  Cache hits and timings require observation on the head being measured.

**For later steps in the new jobs.**
- The setup action clears restored cheat and mutant logs. The jobs set no additional cleanup
  policy.
- `accept` and `run-project` set `LAKE_NO_CACHE: '1'` in the job env. `LAKE_STEP_RE` in
  `gate/lake-no-cache-check.py` matches the `--lint-only`, `--record` and `--no-record` entry
  points of `accept-plugins.sh`. It also matches `run-boundary.sh`, `run-boundary.test.sh` and
  `run/test.sh`. This keeps the environment check in place when P3-007 replaces the stub.
  The discovery job runs only `--list`, which sorts the record names without invoking Lake.
  `EXPECTED_LAKE_JOBS` includes both `accept` and `run-project`, as well as the existing
  `record.yml/read` and `record.yml/capture` jobs.

**For exit criterion 7.** The jobs it reads are `checks` and each `accept (<P>)`.

### The CI graph

```
plugins (5 min, no Lean) ──► accept (P) ×N (20 min each) ──┐
                         └─► run-project (20 min) ─────────┤
checks (30 min) ───────────────────────────────────────────┤
checks-eval (30 min) ──────────────────────────────────────┤
gate-tests ×3 (20 min) ────────────────────────────────────┼──► prove (10 min) ──► gate (45 min)
cheat-shard ×3 (30 min) ───────────────────────────────────┘
```

- `plugins`: 5 minutes, the same `if` as `checks` and `checks-eval`, output `names` from
  `accept-plugins.sh --list`. `--list` runs no Lake, so the job sets no `LAKE_NO_CACHE`, and the
  `LAKE_STEP_RE` line above does not match its step.
- `accept`: `needs: plugins`, no `if` of its own, 20 minutes, matrix
  `plugin: ${{ fromJSON(needs.plugins.outputs.names) }}`, `fail-fast: false`,
  `LAKE_NO_CACHE: '1'`. The setup action uses `save: "false"`. After the root `lake build`,
  the job runs `accept-plugins.sh --lint-only` across every record. The named
  `accept-plugins.sh --record "$PLUGIN"` step requires the lint step to succeed.
- `run-project`: `needs: plugins`, 20 minutes, the steps in the P3-007 contract above.
- `prove`: `needs: [checks, checks-eval, gate-tests, cheat-shard, accept, run-project]`. Its
  corpus step keeps its refusal of a `checks-eval` that did not succeed. Its last step is
  "Every record is accepted, and run/ builds and passes its test". It reads `ACCEPT` and
  `RUN_PROJECT` from `needs.<job>.result` and runs
  `[ "$ACCEPT" = success ] || { echo "::error::accept ended $ACCEPT"; exit 1; }`, and the same for
  `RUN_PROJECT`. A matrix job's result is `success` only when every leg succeeded, and a skipped
  job is `skipped`. So a red, cancelled or skipped leg fails `prove`. The step is last, so the
  corpus logs (`cheat-logs`) still upload when an accept leg is red.
- `gate` stays the only required check, and this row does not change it. Since #690 it has
  `needs: [prove]` and `if: always()`, and `ci-trust.sh aggregate` reads prove's result from
  `PROVE`; on a label run it still polls an earlier run's `prove`. So a red funnel step fails
  `gate` through `prove`.

### `accept-plugins.sh`: the lines of round 3

The sketch's `accept-plugins.sh` (57 lines) gains three changes, and its test (130 lines) gains
A23 to A26. That makes 60 and 154 lines. These lines ran with a stub `lake` only (see Evidence so
far).

**The script.** Each change, with its place in the sketch:
1. `export LC_ALL=C`, a line of its own right after `set -euo pipefail`. So the `accepted/*.json`
   glob, which sets the order of `--list`, and every `sort` run in the C locale.
2. The `--record|--no-record` arm of the mode `case` gains `[ $# -lt 2 ] || [ -n "$2" ] || usage;`
   before `only=${2:-}`. The arm becomes:

   ```bash
     --record|--no-record) [ $# -le 2 ] || usage; [ $# -lt 2 ] || [ -n "$2" ] || usage; only=${2:-} ;;
   ```

   Without it, `--record ""` sets `only` to the empty string, which the script reads as "every
   record".
3. In the loop over the records, after the two `jq -e` checks of `.plugin` and `.model`:

   ```bash
     jq -se 'length == 1' "$record" >/dev/null 2>&1 \
       || fail "$record is not one JSON document"
   ```

   `jq -e` exits by the last result of a file of many documents, so a record whose first document
   names another model passes the `.model` check when its last one is right. The new lines come
   after the two checks, so a record that is not JSON keeps the message that A20 expects,
   `does not name the plugin GoMod`.

**The test.** These lines go right before the test's last line, `echo "accept-plugins: done"`:

```bash
args=(--list)
fresh; rm "$work/repo/examples/acme/Plugins/"*.lean "$work/repo/examples/acme/accepted/"*.json
for p in Zed alpha; do : > "$work/repo/examples/acme/Plugins/$p.lean"; record "$p"; done
loc=$(locale -a 2>/dev/null | grep -ixE 'en_US\.utf-?8' | head -n 1 || true)
if [ -n "$loc" ]; then run env LC_ALL="$loc"; else run env; fi
expect 0 "A23 --list sorts in the C locale${loc:+, also under LC_ALL=$loc}"
[ "$(cat "$work/out")" = '["Zed","alpha"]' ] || fail "A23: --list printed $(cat "$work/out")"
args=(--record)
fresh; : > "$work/repo/examples/acme/Plugins/Evil.lean"; mkdir "$work/repo/elsewhere"
printf '{"plugin": "Evil", "model": "Models.Evil.model", "core": "c1"}\n' > "$work/repo/elsewhere/Evil.json"
ln -s ../../../elsewhere/Evil.json "$work/repo/examples/acme/accepted/Evil.json"; run env
expect 1 "A24 a record that is a symlink to a file outside accepted/ is red before any accept" "not a record"
no_accept A24
for a in "--record" "--no-record" "--list"; do
  args=("$a")
  fresh; printf '%s\n' '{"plugin": "GoMod", "model": "Models.ToyRequire.model", "core": "c1"}' '{"plugin": "GoMod", "model": "Models.GoMod.model", "core": "c1"}' > "$work/repo/examples/acme/accepted/GoMod.json"; run env
  expect 1 "A25 a record of two JSON documents is red before any accept ($a)" "is not one JSON document"
  no_accept A25
done
for a in "--record" "--no-record"; do
  args=("$a" "")
  fresh; run env; expect 2 "A26 an empty plugin name is a usage error ($a \"\")" "usage:"
  no_accept A26
done
```

They use the sketch's helpers `fresh`, `record`, `run`, `expect` and `no_accept`.
- **A23** removes every plugin and record of the fresh tree and writes only `Zed` and `alpha`. In
  the C locale, `Z` (0x5A) sorts before `a` (0x61). It runs the script under the first locale
  that `locale -a` lists as `en_US.UTF-8` or `en_US.utf8`, matched without regard to case. Under
  that locale a glob sorts `alpha` first, so without change 1 the case is red.
  - With no such locale, the case runs under the caller's locale. There it pins nothing, and its
    `ok` line names no locale.
  - Whether the `ubuntu-24.04` image lists such a locale was not read here. So the builder checks
    that A23's `ok` line in the PR's CI log ends with `also under LC_ALL=` and a locale. If it
    does not, the builder reports that the case pins nothing in CI.
- **A24** pins the `! -type f` half of the `accepted/` stray check. `Evil.json` is a link to a
  record outside `accepted/` whose name and fields are right, and `Plugins/Evil.lean` exists. So
  only `! -type f` refuses it before any accept. With that half taken out, the stub run accepts
  all three records, and only the untracked-file check after the accepts is red. No sketch case
  pins this half: A6's temp file also fails the name pattern.
- **A25** runs in each of the three modes. The first document names `Models.ToyRequire.model`,
  and the second the right model.
- **A26** runs `--record ""` and `--no-record ""`, each a usage error with exit 2.

### `run-boundary.sh`, as designed

Since #1018 the script calls `mitos-gate run-boundary` in place of its static checks, and the
Python and jq lines below are gone (see "The contract later rows rely on").

The whole script, as the build PR adds it. It is the sketch's script (42 lines, 32 kept byte for
byte) with these changes:
- the header comment;
- the message about a leftover hold folder quotes its path with `printf '%q'`, as the other
  messages that name a path do;
- the refusal of every entry under `run/` that is not a regular file or a directory, symbolic
  links included;
- the refusal of a tracked file under `run/.lake`;
- the toolchain tie;
- the lakefile schema, in Python;
- the manifest must be one JSON document;
- the manifest allowlist compares each entry field for field, and its message says so;
- the EXIT trap moves `examples/` back only when nothing is in its place;
- the HUP, INT and TERM traps;
- the check for a new `examples/` after the build;
- the saved copy of the manifest, and the check against it after the build.

These lines ran with a stub `lake` only (see Evidence so far).

```bash
#!/usr/bin/env bash
# usage: run-boundary.sh [<root>]
# run/ may require core and the git packages core pins, and nothing else. It
# holds only regular files and directories, and run/lakefile.toml uses only the
# keys and values of a closed schema, so every module of run/ is a file under
# run/ and defaultTargets names every library and executable. run/ builds from
# clean with examples/ moved aside, so no include_str that the build needs can
# reach a plugin. From clean, because Lake does not trace a file that
# include_str reads.
set -euo pipefail

[ $# -le 1 ] || { echo "usage: run-boundary.sh [<root>]" >&2; exit 2; }
root=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
cd "$root"
fail() { echo "::error::run-boundary.sh: $*" >&2; exit 1; }

left=$(find .lake -maxdepth 1 -name 'run-boundary.*' -print 2>/dev/null || true)
[ -z "$left" ] || fail "an earlier run left examples/ moved aside in $(printf '%q' "$left"); move it back, then run again"
for d in examples run; do
  [ -d "$d" ] && [ ! -L "$d" ] || fail "$d/ is missing or is a symlink"
done
[ ! -e run/lakefile.lean ] && [ ! -L run/lakefile.lean ] \
  || fail "run/lakefile.lean runs code when Lake loads it; run/ is configured by run/lakefile.toml only"
for f in run/lakefile.toml run/lake-manifest.json core/lake-manifest.json; do
  [ -f "$f" ] && [ ! -L "$f" ] || fail "$f is missing or is not a regular file"
done
odd=$(find run -path run/.lake -prune -o ! -type f ! -type d -print -quit) || fail "find could not read all of run/"
[ ! -L "$odd" ] || fail "$(printf '%q' "$odd") is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles once examples/ is moved aside"
[ -z "$odd" ] || fail "$(printf '%q' "$odd") is not a regular file or a directory; run/ holds only regular files and directories"
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  tracked=$(git ls-files -- run/.lake) || fail "git could not list the tracked files under run/.lake"
  [ -z "$tracked" ] || fail "git tracks $(printf '%q' "${tracked%%$'\n'*}") under run/.lake; run/.lake holds no tracked file, because every build of run/ reads it"
fi
cmp -s run/lean-toolchain lean-toolchain || fail "run/lean-toolchain differs from the root lean-toolchain"
why=$(python3 -I - run/lakefile.toml <<'PY'
import json, re, sys, tomllib

def refuse(why):
    print(why)
    sys.exit(1)

def shown(value):
    return json.dumps(value, default=str)

def outside(what):
    refuse(f"run/lakefile.toml has {what}, outside the schema that run-boundary.sh allows; a key or value outside it is a .github/ change")

def module(value):
    return isinstance(value, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", value) is not None

try:
    with open(sys.argv[1], "rb") as f:
        cfg = tomllib.load(f)
except (tomllib.TOMLDecodeError, UnicodeDecodeError) as err:
    refuse(f"run/lakefile.toml is not TOML that tomllib reads ({err})")
for key in cfg:
    if key not in ("name", "defaultTargets", "packagesDir", "leanOptions", "require", "lean_lib", "lean_exe"):
        outside(f"the key {shown(key)}")
for key, value in (("name", "mitos-run"), ("packagesDir", "../core/.lake/packages"), ("require", [{"name": "mitos-core", "path": "../core"}])):
    if cfg.get(key) != value:
        outside(f"{key} = {shown(cfg[key])}" if key in cfg else f"no {key}")
options = cfg.get("leanOptions", {})
if not isinstance(options, dict):
    outside(f"leanOptions = {shown(options)}")
for key, value in options.items():
    if key not in ("warningAsError", "autoImplicit", "relaxedAutoImplicit") or not isinstance(value, bool):
        outside(f"the Lean option {shown(key)} = {shown(value)}")
rules = {
    "lean_lib": {"name": module, "roots": lambda v: isinstance(v, list) and v != [] and all(module(r) for r in v)},
    "lean_exe": {"name": lambda v: isinstance(v, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", v) is not None,
                 "root": module, "supportInterpreter": lambda v: isinstance(v, bool)},
}
names = []
for kind, rule in rules.items():
    tables = cfg.get(kind, [])
    if not isinstance(tables, list) or not all(isinstance(t, dict) and isinstance(t.get("name"), str) for t in tables):
        refuse(f"run/lakefile.toml has a {kind} that is not a [[{kind}]] table with a string name")
    for t in tables:
        for key, value in t.items():
            if key not in rule:
                outside(f"the key {shown(key)} in the {kind} {shown(t['name'])}")
            if not rule[key](value):
                outside(f"{key} = {shown(value)} in the {kind} {shown(t['name'])}")
        if kind == "lean_exe" and "root" not in t:
            outside(f"the lean_exe {shown(t['name'])} with no root")
    names += [t["name"] for t in tables]
default = cfg.get("defaultTargets")
if not isinstance(default, list) or not default or not all(isinstance(n, str) for n in default):
    refuse("run/lakefile.toml has no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every lean_lib and lean_exe of run/ in defaultTargets")
missing = sorted(set(names) - set(default))
if missing:
    refuse(f"run/lakefile.toml leaves {json.dumps(missing)} out of defaultTargets, so the build with examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in defaultTargets")
for n in default:
    if n not in names:
        outside(f"the defaultTargets entry {shown(n)}, which names no lean_lib or lean_exe of run/")
PY
) || fail "${why:-python3 3.11 or later could not check the targets of run/lakefile.toml}"

jq -se 'length == 1' run/lake-manifest.json >/dev/null 2>&1 \
  || fail "run/lake-manifest.json is not one JSON document"
jq -e --slurpfile core core/lake-manifest.json '
  def git: [.packages[] | select(.type == "git") | del(.inherited)] | sort;
  .packagesDir == "../core/.lake/packages"
  and ([.packages[] | select(.type != "git")]
       == [{type: "path", scope: "", name: "«mitos-core»", manifestFile: "lake-manifest.json", inherited: false, dir: "../core", copy: false, configFile: "lakefile.toml"}])
  and git == ($core[0] | git)
' run/lake-manifest.json >/dev/null \
  || fail "run/lake-manifest.json may list only «mitos-core» at ../core, the git packages core/lake-manifest.json pins, and packagesDir ../core/.lake/packages, each entry field for field as Lake writes it"

rm -rf run/.lake
mkdir -p .lake
hold=$(mktemp -d "$root/.lake/run-boundary.XXXXXX")
mv examples "$hold/examples"
trap 'if [ ! -e "$root/examples" ] && [ ! -L "$root/examples" ]; then mv "$hold/examples" "$root/examples" && rm -rf "$hold"; fi' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
cp run/lake-manifest.json "$hold/lake-manifest.json"
status=0
lake --dir run build || status=$?
[ "$status" -eq 0 ] || fail "run/ does not build with examples/ moved aside (exit $status)"
[ ! -e examples ] && [ ! -L examples ] \
  || fail "the build made a new examples/ while the real one was moved aside; the real one stays in $hold"
cmp -s "$hold/lake-manifest.json" run/lake-manifest.json \
  || fail "the build changed run/lake-manifest.json, so run/lakefile.toml requires more than the manifest lists"
echo "ok   run/ requires only core, and it builds with examples/ moved aside"
```

The checks, in the order they run, with the cases that each one stops (the case table below
gives each case's text):
1. At most one argument, else exit 2 (B14).
2. No hold folder left by an earlier run (B11).
3. `examples/` and `run/` are directories, not links (B13).
4. No `run/lakefile.lean` (B6).
5. `run/lakefile.toml`, `run/lake-manifest.json` and `core/lake-manifest.json` are regular files
   (B12).
6. Under `run/`, outside `run/.lake`, only regular files and directories. That refuses a symbolic
   link (B5, B22, B23, B24) and every other kind of entry, such as a fifo (B38).
7. In a git work tree, no tracked file under `run/.lake` (B39).
8. `run/lean-toolchain` equals the root one (B15).
9. `run/lakefile.toml` fits the lakefile schema (B2a, B2b, B3, B4, B16, B17 to B21, B29 to B37,
   B42).
10. `run/lake-manifest.json` is one JSON document (B40), and the manifest allowlist (B7, B10, B26,
    B27, B28).
11. The build from clean with `examples/` moved aside (B8, B9, and the controls of B17 and B18).
12. No new `examples/` after the build (B41).
13. The manifest after the build equals the saved copy (B25).

**The file-kind refusal** is these three lines, the sixth check:

```bash
odd=$(find run -path run/.lake -prune -o ! -type f ! -type d -print -quit) || fail "find could not read all of run/"
[ ! -L "$odd" ] || fail "$(printf '%q' "$odd") is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles once examples/ is moved aside"
[ -z "$odd" ] || fail "$(printf '%q' "$odd") is not a regular file or a directory; run/ holds only regular files and directories"
```

- **What it prints.** One line, about the first entry that `find` meets.
  - For a link: `::error::run-boundary.sh: run/Plug.lean is a symbolic link; run/ holds no
    symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles
    once examples/ is moved aside`.
  - For any other entry that is neither a regular file nor a directory, such as a fifo, a socket
    or a device: `run/pipe is not a regular file or a directory; run/ holds only regular files and
    directories`.
  - `printf '%q'` keeps a name with a newline on one line.
- **What it matches.** `! -type f ! -type d` matches every link: to a file or a directory, inside
  `run/` or outside it, and a dangling one. It matches every other kind of entry too.
  - `find` does not follow links, so it lists the link itself.
  - With nothing found, `odd` is empty, and both tests hold.
  - A `find` that cannot read a directory exits non-zero, and the script refuses with
    `find could not read all of run/`.
- **Hard links.** A hard link is a regular file. Git stores it as a plain copy, so a checkout has
  none. A plain copy of plugin source is out of scope (see the threat model).
- **It leaves out `run/.lake`,** because the script deletes it before the build. `rm -rf run/.lake`
  takes no trailing slash, so a `run/.lake` that is itself a link is deleted, and its target is
  not. No case pins the prune, because taking it out only makes the check refuse more (see
  Build notes).
- **Place**: after the regular-file checks, before the toolchain tie.
  - It needs `run/` to be a directory and not a link, which the third check settles, so `find`
    walks the tree and not a link to one.
  - It runs before the toolchain tie, so a `run/lean-toolchain` that links to the root file,
    which `cmp` would accept, is refused (B24).
  - It runs before the lakefile schema and the manifest allowlist, so a tree with a link gets
    this one message, whatever else it has.
  - It runs before anything is deleted or moved.
- **Why the build does not do it.** Lake follows a link to a module file. So a file link into
  `examples/` dangles once `examples/` is moved aside, and the build fails (B5's tree, with the
  refusal taken out, stops at the build in the stub run).
  - A library glob is different. It walks a directory with `readDir`, and it skips with no error
    an entry that is neither a directory nor a `.lean` file. A dangling directory link is such an
    entry (B22).
  - So with `examples/` in place, the glob follows the link and builds the plugin. With it moved
    aside, the bare build exits 0.
  - The schema refuses `globs` too, so B22's tree is refused twice.

**A tracked file under `run/.lake`.** The script deletes `run/.lake` before its build, so nothing
in it reaches the boundary's build. Every other build of `run/` reads it, though:
- Lake reads `run/.lake/package-overrides.json` and lets its entries replace the manifest's
  (`Config/Workspace.lean:212-213`, `Load/Resolve.lean:603-605`).
- A build reuses the outputs it finds in `run/.lake/build`.

So git may track nothing there.
- **In a git work tree** (`git rev-parse --is-inside-work-tree`), `git ls-files -- run/.lake` must
  print nothing. The message names the first tracked path: `git tracks
  run/.lake/package-overrides.json under run/.lake; run/.lake holds no tracked file, because every
  build of run/ reads it`.
- **Outside git**, as in the test's trees, the check is skipped, because only git can say what is
  tracked. A PR's tree in CI is a checkout, so the check runs there.
- **Cases.** B39 pins it, in a tree that it makes a git repository. A tracked `run/.lake` that is
  itself a link is refused the same way, and so is a tracked link inside it (the review's trees
  S3 and S4, tracked).

**The manifest, one document.** `jq -e` reads every JSON document of a file and exits by the last
result. So a manifest of two documents passes the allowlist when the first one lists acme and the
second is the committed one (the review's jq run).
- `jq -se 'length == 1'` reads the file as one array of its documents. It refuses a file that
  holds more or fewer than one, and a file that is not JSON.
- The allowlist then reads that one document.
- B40 pins it.

**The manifest, field for field.** Lake loads a dependency's configuration from the file that the
manifest entry's `configFile` names, relative to the package's directory. A `.lean` name is
loaded as Lean, which runs code.
- So a `«mitos-core»` entry with `configFile` set to `../run/Evil.lean`, or a git entry such as
  mathlib's with `configFile` set to `../../../../run/Evil.lean`, would run `run/Evil.lean` when
  Lake loads the workspace. That is in-scope item 6 without a file named `run/lakefile.lean`.
- The sketch's allowlist compared only `{type, name, dir}` and `{name, url, rev, subDir}`. A jq
  run of it accepts both redirects on the sketch's own `run/lake-manifest.json` against
  `core/lake-manifest.json` at c452243, which is the same as at 25ddbd4.
- The allowlist above compares the whole `«mitos-core»` entry, and every field of each git entry
  but `inherited`. That field is `false` in core's manifest for mathlib, and `true` in `run/`'s
  for every git package. This allowlist accepts the sketch's manifest and refuses both redirects
  (jq, run).
- B26 and B27 pin it. B27's control shows that `inherited` alone does not make a case red.

**The manifest after the build.** `lake build` writes the manifest only when there is none. With a
manifest, it resolves each require from the manifest and refuses one that the manifest does not
list (see "What Lake does, read in its source").
- So with Lake v4.35.0, no tree reaches this check. The schema stops B2b and B16 before the
  build, and Lake refuses them too.
- The check stays for a Lake that would resolve and write instead.
- B25 pins it: a wrapper around Lake appends a newline to the manifest after the build.

**A new `examples/` after the build.** While the real `examples/` is in the hold folder, the build
may make a directory named `examples`. A `buildDir` into `examples/` would do that, and so could
an elaboration-time write. The schema refuses a `buildDir` (B34); the write is out of scope.
- An EXIT trap that moves the real one back with no check would then nest it at
  `examples/examples`, and exit 0 (the review's run).
- So the script checks after the build that nothing is at `examples`, and the trap moves the real
  one back only when nothing is there.
- Otherwise the hold folder stays, the script fails with `the build made a new examples/ while the
  real one was moved aside; the real one stays in <hold folder>`, and the next run stops at the
  second check.
- B41 pins it, with a wrapper around Lake that makes `examples/acme/.lake/build`.

### The lakefile schema of `run-boundary.sh`

Since #1018 `mitos-gate run-boundary` (`gate/MitosGate/RunBoundary.lean`) checks this schema. It
reads the lakefile with Lake's own TOML reader, shows a value as TOML, not JSON, and its message
ends `outside the schema that mitos-gate run-boundary allows; a key or value outside it is a gate/
change`.

The boundary builds with a bare `lake --dir run build`, which in Lake v4.35.0 builds only the root
package's `defaultTargets`. With none, it builds nothing, warns and exits 0.

Lake reads many keys of a `lakefile.toml` that take a path, or that change what Lake reads or
runs. Some are `srcDir`, `globs`, `buildDir`, `packagesDir`, `input_file`, `moreLeanArgs`,
`plugins`, and a require's `path` or `git` (`Config/PackageConfig.lean`, `Config/LeanConfig.lean`,
`Config/LeanLibConfig.lean`, `Config/LeanExeConfig.lean`, `Load/Toml.lean:289-332`). It also
ignores a key that it does not know (`Load/Toml.lean:363-370`).

Two attack passes and two verdicts each found one more spelling of a lakefile line that reaches
plugin source. So this check is an allowlist:
- It accepts `run/lakefile.toml` only when every key and value is one that the schema names.
- It refuses the first other one, with one message that names it.
- The `defaultTargets` rule of round 2 is part of it.

**The schema.**

| Where | Key | Value |
|---|---|---|
| top level | `name` | required; exactly `"mitos-run"` |
| top level | `defaultTargets` | required; a non-empty list of strings that names every `lean_lib` and `lean_exe`, and nothing else |
| top level | `packagesDir` | required; exactly `"../core/.lake/packages"` |
| top level | `require` | required; exactly one table, `{name = "mitos-core", path = "../core"}`, with no other key |
| top level | `leanOptions` | optional; a table whose keys are among `warningAsError`, `autoImplicit` and `relaxedAutoImplicit`, each a boolean |
| top level | `lean_lib`, `lean_exe` | optional; each an array of tables |
| each `[[lean_lib]]` | `name` | required; a module name |
| each `[[lean_lib]]` | `roots` | optional; a non-empty list of module names |
| each `[[lean_exe]]` | `name` | required; a letter, then letters, digits, `_` and `-` |
| each `[[lean_exe]]` | `root` | required; a module name |
| each `[[lean_exe]]` | `supportInterpreter` | optional; a boolean |

A module name is dotted ASCII identifiers, `[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*`. So
no name, root or `roots` entry holds a `/`, a `..`, a guillemet or an empty part.

Every other key, at the top level or in a target, is refused. Examples are `srcDir`, `globs`,
`buildDir` and the other directory keys, `input_file`, `input_dir`, `extern_lib`, `moreLeanArgs`,
`plugins`, `dynlibs`, `needs`, `defaultFacets`, `enableArtifactCache`, and every key that Lake
does not know.

**Why each part.** The Lake claims here were read in its source, not run.
- **No `srcDir` and no `globs`.** Without them, every module of `run/` is a regular file under
  `run/`, with the sixth check.
  - A library builds its `roots`, by default its name, and an executable its `root`, from files
    under the target's directory. Lake sets a library's globs to its roots when it has no `globs`
    (`Load/Toml.lean:276-283`, `Config/LeanLibConfig.lean:36`, `:46`).
  - A target's `srcDir` defaults to `.` (`LeanLibConfig.lean:28`, `LeanExeConfig.lean:25`), and so
    does the package's (`Config/PackageConfig.lean:57`).
  - A module name with no `/` and no `..` keeps the module's file under that directory.
  - This closes T1 of the review (B29): a `srcDir` outside `run/` whose glob follows a link there.
- **`require` and `packagesDir` are exact.** With a manifest, Lake takes a require's source from
  the manifest entry of its name (`Load/Resolve.lean:611-613`), and the packages directory from
  the manifest (`:598`). So these lakefile lines do not reach the boundary's build.
  - But `lake update` writes them into the manifest.
  - And Lake reuses a workspace package for a require of its name, the root's own name included,
    before it looks in the manifest (`:212-214`).
- **`name` is exact,** the contract's package name. A root package named like its dependency would
  be reused for that require (`:212-214`).
- **`leanOptions`.** The three options are booleans of the elaborator, and none takes a path.
  - Lake reads a `[leanOptions]` table key by key, and a nested table as a dotted option name
    (`Load/Toml.lean:156-170`). The schema refuses a nested table.
  - P3-007 can ask for another option in a `.github/` PR.
- **`lean_exe` names.** The stub's executable is `mitos-run`, which Lake reads as one simple name
  (`stringToLegalOrSimpleName`, `Util/Name.lean:24-25`).
  - An executable's root defaults to its name (`LeanExeConfig.lean:37`). The schema requires
    `root`, so the name never becomes a module path.
  - The binary's name comes from the target's name (`LeanExeConfig.lean:43`), and a name with no
    `/` keeps the binary in the build directory.
- **`supportInterpreter`** changes how the executable links, and takes no path
  (`LeanExeConfig.lean:68`).
- **An unknown key is harmless to Lake today,** because Lake ignores it. It is refused so that a
  later Lake that reads it cannot widen `run/` without a `.github/` change.

**How it runs.**
- **Place.** After the file-kind refusal, the tracked-file check and the toolchain tie, and before
  the manifest allowlist. So it runs before anything is deleted or moved.
- **Tool.** `python3 -I` with `tomllib`, which is in the standard library from Python 3.11.
  - The ubuntu-24.04 image's `python3` is 3.12, the one `gate-tests` already runs with
    `python3 -I`.
  - `-I` keeps the current directory, the script's directory and the `PYTHON*` variables out. So a
    `tomllib.py` that a PR puts at the root or in `run/` is not imported.
  - A missing `python3`, or one without `tomllib`, prints nothing on stdout and exits non-zero, so
    the fallback message refuses it.
- **The lines** are those of the script above, from `why=$(python3 -I - run/lakefile.toml <<'PY'`
  to `) || fail "${why:-python3 3.11 or later could not check the targets of run/lakefile.toml}"`.
  - They replace the 26 lines of round 2.
  - They keep round 2's three messages for `defaultTargets` and the target tables byte for byte,
    and its fallback.
  - The `except` also catches `UnicodeDecodeError`.
- **Order inside the lines.**
  1. The TOML read.
  2. The top-level keys.
  3. `name`, `packagesDir` and `require`.
  4. `leanOptions`.
  5. Each `lean_lib`, then each `lean_exe`: the table's shape (B21's message), its keys, their
     values, and an executable's `root`.
  6. `defaultTargets`: missing or empty (B19, B20), then a target left out (B17, B18), then an
     entry that names no target.

Each refusal is one `::error::run-boundary.sh: <message>` line, through `fail`, then exit 1:
- **A key or value outside the schema:** `run/lakefile.toml has <what>, outside the schema that
  run-boundary.sh allows; a key or value outside it is a .github/ change`. `<what>` names the
  first one. Examples:
  - `the key "srcDir" in the lean_lib "Plugins"`;
  - `require = [...]`, with the whole value as JSON;
  - `packagesDir = "../examples/acme/.lake/packages"`;
  - `the Lean option "maxHeartbeats" = 0`;
  - `no packagesDir`;
  - `the lean_exe "mitos-run" with no root`;
  - `the defaultTargets entry "@mitos-core/Core", which names no lean_lib or lean_exe of run/`.

  Keys and values print as JSON, so a name with a newline stays on one line, and a TOML date
  prints as text.
- **No `defaultTargets`,** an empty one, or one that is not a list of strings: `run/lakefile.toml
  has no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every
  lean_lib and lean_exe of run/ in defaultTargets`.
- **A target left out:** `run/lakefile.toml leaves ["Sneak"] out of defaultTargets, so the build
  with examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in
  defaultTargets`. The array is every left-out name, sorted by code point, as JSON.
- **A target table of the wrong shape:** `run/lakefile.toml has a lean_lib that is not a
  [[lean_lib]] table with a string name`, and the same for `lean_exe`.
- **Not TOML:** `run/lakefile.toml is not TOML that tomllib reads (<tomllib's message>)`. A file
  that is not UTF-8 gets the same, with Python's message, such as `('utf-8' codec can't decode
  byte 0xff in position 11: invalid start byte)`. Lake cannot load such a file either, so it has
  no case.
- **No reason printed:** `python3 3.11 or later could not check the targets of
  run/lakefile.toml`, when Python printed none.

**The stub passes.** The stub `run/lakefile.toml` fits the schema. It has one `lean_exe`, no
`lean_lib`, and names the executable in `defaultTargets`:

```toml
name = "mitos-run"
defaultTargets = ["mitos-run"]
packagesDir = "../core/.lake/packages"

[leanOptions]
warningAsError = true

[[require]]
name = "mitos-core"
path = "../core"

[[lean_exe]]
name = "mitos-run"
root = "Main"
```

**The cases of the `defaultTargets` rule** are B17 to B21 of the test below, with its helpers
`sneak`, `aside` and `reads`. Their 31 non-blank lines are those of round 2 byte for byte, in the
same order. The controls:
- B17 and B18: the left-out target builds with `examples/` in place, so it is a real target that
  reads `examples/`. `aside` exits 0, so the bare build does not reach it, and only the check
  stops the case. Listed in `defaultTargets`, the same tree is red with "does not build".
- B19 and B20: `mitos-run` builds with `examples/` in place. `aside` exits 0: with no
  `defaultTargets` the bare build builds nothing, though `run/Main.lean` reads `examples/`. B8 is
  the same `run/Main.lean` with `defaultTargets = ["mitos-run"]`, and it is red with "does not
  build".
- B21 has no tree to build.

B42 is a `defaultTargets` entry that names no target. The cases of the other parts of the schema
are B2a, B2b, B3, B4, B16, and B29 to B37 (see the
case table).

### `run-boundary.test.sh`, as designed

Since #1018 `gate-test/MitosGateTest/Suite/RunBoundary.lean` replaces this test, with a Lean case
under each label below.

The whole test, as the build PR adds it. It runs real Lake on small trees in a temporary folder.
It is the sketch's test (95 lines, 86 kept byte for byte) with these changes:
- `relist` must succeed, and takes the case;
- the comment of `builds` says what it shows;
- the new helper `refuses`;
- B2a and B3 pass their case to `relist`;
- B2b gets its `refuses` control;
- B2a, B2b, B3, B4 and B16 expect the lakefile schema's message;
- B4 and B5 name their library in `defaultTargets`, with one `sed` line each;
- B5 expects the file-kind refusal's message for a link;
- B7 and B10 get their `builds` control;
- B15 to B42 are new.

These lines ran with a stub `lake` only (see Evidence so far).

```bash
#!/usr/bin/env bash
# Builds small trees with real Lake. Each case gives run/ one way to reach
# examples/ or a package core does not pin, and run-boundary.sh must refuse it.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
script=$root/.github/scripts/run-boundary.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { printf 'FAIL %s\n' "$*" >&2; exit 1; }
ok() { printf 'ok   %s\n' "$*"; }
b=$work/base
t=$work/tree

package() { # package <dir> <name> <default target> <packagesDir> [<require name> <require path>]
  mkdir -p "$1"
  cp "$root/lean-toolchain" "$1/lean-toolchain"
  printf 'name = "%s"\ndefaultTargets = ["%s"]\npackagesDir = "%s"\n' "$2" "$3" "$4" > "$1/lakefile.toml"
  [ $# -lt 6 ] || printf '\n[[require]]\nname = "%s"\npath = "%s"\n' "$5" "$6" >> "$1/lakefile.toml"
}
mkdir -p "$b"
cp "$root/lean-toolchain" "$b/lean-toolchain"
package "$b/core" mitos-core Core .lake/packages
printf '\n[[lean_lib]]\nname = "Core"\n' >> "$b/core/lakefile.toml"
echo 'def core : Nat := 1' > "$b/core/Core.lean"
package "$b/examples/acme" acme Plugins ../../core/.lake/packages mitos-core ../../core
printf '\n[[lean_lib]]\nname = "Plugins"\nglobs = ["Plugins.+"]\n' >> "$b/examples/acme/lakefile.toml"
mkdir -p "$b/examples/acme/Plugins"
echo 'def plugin : Nat := 7' > "$b/examples/acme/Plugins/P.lean"
package "$b/eval/x" x X ../../core/.lake/packages acme ../../examples/acme
printf '\n[[lean_lib]]\nname = "X"\n' >> "$b/eval/x/lakefile.toml"
printf 'import Plugins.P\n\ndef x : Nat := plugin\n' > "$b/eval/x/X.lean"
package "$b/run" mitos-run mitos-run ../core/.lake/packages mitos-core ../core
printf '\n[[lean_exe]]\nname = "mitos-run"\nroot = "Main"\n' >> "$b/run/lakefile.toml"
printf 'import Core\n\ndef main : IO UInt32 := return 0\n' > "$b/run/Main.lean"
lake --dir "$b/core" build >/dev/null
lake --dir "$b/run" build >/dev/null
[ -f "$b/run/lake-manifest.json" ] || fail "Lake wrote no run/lake-manifest.json for the honest fixture"

fresh() { rm -rf "$t"; cp -a "$b" "$t"; }
check() { # check <exit> <case> [<text in the output>]
  status=0
  "$script" "$t" > "$work/out" 2>&1 || status=$?
  [ "$status" = "$1" ] || { cat "$work/out" >&2; fail "$2: exit $status, wanted $1"; }
  [ -z "${3:-}" ] || grep -qF -- "$3" "$work/out" || { cat "$work/out" >&2; fail "$2: no '$3'"; }
  [ -f "$t/examples/acme/Plugins/P.lean" ] || fail "$2: examples/ was not put back"
  [ -z "$(find "$t/.lake" -maxdepth 1 -name 'run-boundary.*' 2>/dev/null)" ] || fail "$2: a hold folder is left"
  ok "$2"
}
require() { printf '\n[[require]]\nname = "%s"\npath = "%s"\n' "$1" "$2" >> "$t/run/lakefile.toml"; }
relist() { rm "$t/run/lake-manifest.json"; builds "$1"; }
manifest() { jq "$1" "$b/run/lake-manifest.json" > "$t/run/lake-manifest.json"; }
builds() { # builds <case>: the variant builds while examples/ is in place, so what stops it is the check its case names
  lake --dir "$t/run" build > "$work/variant.log" 2>&1 || { cat "$work/variant.log" >&2; fail "$1: the variant does not build with examples/ in place"; }
}
refuses() { # refuses <case> <text>: Lake refuses the variant with <text> while examples/ is in place, so the move is not what stops it
  if lake --dir "$t/run" build > "$work/variant.log" 2>&1; then fail "$1: the variant builds with examples/ in place"; fi
  grep -qF -- "$2" "$work/variant.log" || { cat "$work/variant.log" >&2; fail "$1: Lake did not print '$2'"; }
}

fresh; cp "$t/run/lake-manifest.json" "$work/before"; check 0 "B1 an honest run/ passes, and examples/ is put back"
cmp -s "$work/before" "$t/run/lake-manifest.json" || fail "B1: the manifest changed"
fresh; require acme ../examples/acme; relist B2a
grep -q '"acme"' "$t/run/lake-manifest.json" || fail "B2a: Lake did not list acme"
check 1 "B2a a require of acme that the manifest lists is red" 'has require = [{"name": "mitos-core", "path": "../core"}, {"name": "acme", "path": "../examples/acme"}]'
fresh; require acme ../examples/acme; refuses B2b "dependency 'acme' not in manifest"
check 1 "B2b a require of acme that the manifest leaves out is red, and Lake refuses it too" 'has require = [{"name": "mitos-core", "path": "../core"}, {"name": "acme", "path": "../examples/acme"}]'
fresh; require x ../eval/x; relist B3; check 1 "B3 a package that requires acme is red" 'has require = [{"name": "mitos-core", "path": "../core"}, {"name": "x", "path": "../eval/x"}]'
fresh; printf '\n[[lean_lib]]\nname = "Plugins"\nsrcDir = "../examples/acme"\nroots = ["Plugins.P"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Plugins"]/' "$t/run/lakefile.toml"
printf 'import Core\nimport Plugins.P\n\ndef main : IO UInt32 := return 0\n' > "$t/run/Main.lean"
builds B4
check 1 "B4 a srcDir in examples/ is red" 'has the key "srcDir" in the lean_lib "Plugins"'
fresh; ln -s ../examples/acme/Plugins/P.lean "$t/run/Plug.lean"
printf '\n[[lean_lib]]\nname = "Plug"\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Plug"]/' "$t/run/lakefile.toml"
printf 'import Core\nimport Plug\n\ndef main : IO UInt32 := return 0\n' > "$t/run/Main.lean"
builds B5
check 1 "B5 a symlink into examples/ is red" "run/Plug.lean is a symbolic link; run/ holds no symbolic link"
fresh; cp "$t/run/lakefile.toml" "$t/run/lakefile.lean"; check 1 "B6 a run/lakefile.lean is red" "run/lakefile.lean runs code"
fresh; manifest '.packages += [{type: "git", name: "evil", url: "https://example.invalid/evil", rev: "0000000000000000000000000000000000000000", subDir: null, scope: "", manifestFile: "lake-manifest.json", inputRev: "main", inherited: false, configFile: "lakefile.toml"}]'
builds B7
check 1 "B7 a git package core does not pin is red" "the git packages core/lake-manifest.json pins"
fresh; printf 'import Core\n\ndef plugin : String := include_str "../examples/acme/Plugins/P.lean"\n\ndef main : IO UInt32 := return 0\n' > "$t/run/Main.lean"
builds B8
check 1 "B8 an include_str of a file in examples/ is red" "does not build"
fresh; printf 'import Core\n\ndef main : IO UInt32 := return "no"\n' > "$t/run/Main.lean"
check 1 "B9 a run/ that does not build for another reason is red" "does not build"
fresh; manifest '.packagesDir = "../examples/acme/.lake/packages"'; builds B10; check 1 "B10 another packagesDir is red" "packagesDir ../core/.lake/packages"
fresh; mkdir -p "$t/.lake/run-boundary.left/examples"; status=0; "$script" "$t" > "$work/out" 2>&1 || status=$?
if [ "$status" != 1 ] || ! grep -qF 'an earlier run left examples/ moved aside' "$work/out"; then
  cat "$work/out" >&2; fail "B11: exit $status, wanted 1 and the leftover named"
fi
if [ ! -d "$t/.lake/run-boundary.left/examples" ] || [ ! -f "$t/examples/acme/Plugins/P.lean" ]; then
  fail "B11: the script moved something"
fi
ok "B11 examples/ left aside by an earlier run is red, and nothing moves"
fresh; rm "$t/run/lake-manifest.json"; check 1 "B12 a missing run/lake-manifest.json is red" "run/lake-manifest.json is missing"
fresh; mv "$t/run" "$t/eval/run"; ln -s eval/run "$t/run"; check 1 "B13 a symlinked run/ is red" "run/ is missing or is a symlink"
status=0; "$script" "$t" extra > "$work/out" 2>&1 || status=$?
[ "$status" = 2 ] || fail "B14: an extra argument exited $status, wanted 2"
ok "B14 an extra argument is a usage error"
fresh; printf '\n' >> "$t/run/lean-toolchain"; builds B15
check 1 "B15 a run/lean-toolchain that differs from the root one is red" "run/lean-toolchain differs from the root lean-toolchain"
fresh; git init -q "$t/evil"; printf '\n[[require]]\nname = "evil"\ngit = "../evil"\nrev = "main"\n' >> "$t/run/lakefile.toml"
refuses B16 "dependency 'evil' not in manifest"
check 1 "B16 a git require that the manifest leaves out is red, and Lake refuses it too" 'has require = [{"name": "mitos-core", "path": "../core"}, {"name": "evil", "git": "../evil", "rev": "main"}]'

sneak() { # sneak [<more>]: run/Sneak.lean reads a plugin's source while it elaborates
  printf 'import Core\n\ndef plugin : String := include_str "../examples/acme/Plugins/P.lean"\n%s' "${1:-}" > "$t/run/Sneak.lean"
}
aside() { # aside <case>: with examples/ moved aside, the bare build still exits 0, so only the check stops the case
  mv "$t/examples" "$work/examples.aside"
  status=0; lake --dir "$t/run" build > "$work/aside.log" 2>&1 || status=$?
  mv "$work/examples.aside" "$t/examples"
  [ "$status" = 0 ] || { cat "$work/aside.log" >&2; fail "$1: the bare build with examples/ moved aside exited $status, wanted 0"; }
}
reads() { # reads <case>: run/Main.lean is B8's, which reads a plugin's source, and mitos-run builds with examples/ in place
  printf 'import Core\n\ndef plugin : String := include_str "../examples/acme/Plugins/P.lean"\n\ndef main : IO UInt32 := return 0\n' > "$t/run/Main.lean"
  lake --dir "$t/run" build mitos-run > "$work/variant.log" 2>&1 || { cat "$work/variant.log" >&2; fail "$1: mitos-run does not build with examples/ in place"; }
}

fresh; printf '\n[[lean_lib]]\nname = "Sneak"\n' >> "$t/run/lakefile.toml"; sneak
lake --dir "$t/run" build Sneak > "$work/variant.log" 2>&1 || { cat "$work/variant.log" >&2; fail "B17: Sneak does not build with examples/ in place"; }
aside B17
check 1 "B17 a lean_lib that defaultTargets leaves out is red" 'leaves ["Sneak"] out of defaultTargets'
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Sneak"]/' "$t/run/lakefile.toml"
check 1 "B17 control: listed, Sneak is reached with examples/ moved aside" "does not build"
fresh; printf '\n[[lean_exe]]\nname = "sneak"\nroot = "Sneak"\n' >> "$t/run/lakefile.toml"; sneak $'\ndef main : IO UInt32 := return 0\n'
lake --dir "$t/run" build sneak > "$work/variant.log" 2>&1 || { cat "$work/variant.log" >&2; fail "B18: sneak does not build with examples/ in place"; }
aside B18
check 1 "B18 a lean_exe that defaultTargets leaves out is red" 'leaves ["sneak"] out of defaultTargets'
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "sneak"]/' "$t/run/lakefile.toml"
check 1 "B18 control: listed, sneak is reached with examples/ moved aside" "does not build"
fresh; sed -i '/^defaultTargets = /d' "$t/run/lakefile.toml"; reads B19; aside B19
check 1 "B19 a run/lakefile.toml with no defaultTargets is red" "has no defaultTargets, or an empty one"
fresh; sed -i 's/^defaultTargets = .*/defaultTargets = []/' "$t/run/lakefile.toml"; reads B20; aside B20
check 1 "B20 an empty defaultTargets is red" "has no defaultTargets, or an empty one"
fresh; sed -i '1a lean_lib = "Sneak"' "$t/run/lakefile.toml"
check 1 "B21 a lean_lib that is not a table is red" "has a lean_lib that is not a [[lean_lib]] table with a string name"

fresh; mkdir -p "$t/run/Extra"; echo 'def extra : Nat := 1' > "$t/run/Extra/Real.lean"; ln -s ../../examples/acme/Plugins "$t/run/Extra/Plug"
printf '\n[[lean_lib]]\nname = "Extra"\nglobs = ["Extra.+"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Extra"]/' "$t/run/lakefile.toml"
builds B22
[ -f "$t/run/.lake/build/lib/lean/Extra/Plug/P.olean" ] || fail "B22: the build with examples/ in place did not build Extra.Plug.P through the link"
aside B22
check 1 "B22 a directory symlink under a glob, which Lake skips once it dangles, is red" "run/Extra/Plug is a symbolic link; run/ holds no symbolic link"
fresh; ln -s Main.lean "$t/run/Alias.lean"; aside B23
check 1 "B23 a symlink to a file inside run/ is red" "run/Alias.lean is a symbolic link; run/ holds no symbolic link"
fresh; ln -sf ../lean-toolchain "$t/run/lean-toolchain"
cmp -s "$t/run/lean-toolchain" "$t/lean-toolchain" || fail "B24: the linked run/lean-toolchain differs from the root one"
aside B24
check 1 "B24 a run/lean-toolchain that links to the root one is red" "run/lean-toolchain is a symbolic link; run/ holds no symbolic link"
real_lake=$(command -v lake)
mkdir -p "$work/shim"
cat > "$work/shim/lake" <<EOF
#!/usr/bin/env bash
"$real_lake" "\$@" || exit
echo >> run/lake-manifest.json
EOF
chmod +x "$work/shim/lake"
fresh; PATH="$work/shim:$PATH" check 1 "B25 a build that changes run/lake-manifest.json is red" "the build changed run/lake-manifest.json"
fresh; manifest '(.packages[] | select(.type == "path") | .configFile) = "../run/Evil.lean"'
check 1 "B26 a «mitos-core» entry that names another configFile is red" "each entry field for field as Lake writes it"
dep='{type: "git", name: "dep", url: "https://example.invalid/dep", rev: "0000000000000000000000000000000000000000", subDir: null, scope: "", manifestFile: "lake-manifest.json", inputRev: "main", configFile: "lakefile.toml"}'
fresh; jq ".packages += [$dep + {inherited: false}]" "$b/core/lake-manifest.json" > "$t/core/lake-manifest.json"
manifest ".packages += [$dep + {inherited: true}]"
check 0 "B27 control: a git package that both manifests list passes, whatever its inherited field"
fresh; jq ".packages += [$dep + {inherited: false}]" "$b/core/lake-manifest.json" > "$t/core/lake-manifest.json"
manifest ".packages += [$dep + {inherited: true, configFile: \"../../../../run/Evil.lean\"}]"
check 1 "B27 a git package whose configFile differs from core's is red" "each entry field for field as Lake writes it"
fresh; require acme ../examples/acme; relist B28; cp "$b/run/lakefile.toml" "$t/run/lakefile.toml"; builds B28
check 1 "B28 a manifest that lists acme is red, though the lakefile requires only core" "may list only «mitos-core» at ../core"
fresh; mkdir -p "$t/tasks/x/Top"; echo 'def extra : Nat := 1' > "$t/tasks/x/Top/Real.lean"; ln -s ../../../examples/acme/Plugins "$t/tasks/x/Top/Plug"
printf '\n[[lean_lib]]\nname = "Top"\nsrcDir = "../tasks/x"\nglobs = ["Top.+"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Top"]/' "$t/run/lakefile.toml"
builds B29
[ -f "$t/run/.lake/build/lib/lean/Top/Plug/P.olean" ] || fail "B29: the build with examples/ in place did not build Top.Plug.P through the link"
aside B29
check 1 "B29 a srcDir outside run/, whose glob follows a link there into examples/, is red" 'has the key "srcDir" in the lean_lib "Top"'
fresh; mkdir -p "$t/run/Extra"; echo 'def extra : Nat := 1' > "$t/run/Extra/Real.lean"
printf '\n[[lean_lib]]\nname = "Extra"\nglobs = ["Extra.+"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Extra"]/' "$t/run/lakefile.toml"
builds B30
check 1 "B30 a glob is red, even one inside run/" 'has the key "globs" in the lean_lib "Extra"'
fresh; sed -i 's|^path = "../core"|path = "../examples/acme"|' "$t/run/lakefile.toml"; builds B31
check 1 "B31 a require of mitos-core at another path is red" 'has require = [{"name": "mitos-core", "path": "../examples/acme"}]'
fresh; require mitos-core ../examples/acme; builds B32
check 1 "B32 a second require is red" 'has require = [{"name": "mitos-core", "path": "../core"}, {"name": "mitos-core", "path": "../examples/acme"}]'
fresh; sed -i 's|^packagesDir = .*|packagesDir = "../examples/acme/.lake/packages"|' "$t/run/lakefile.toml"; builds B33
check 1 "B33 a lakefile packagesDir in examples/ is red" 'has packagesDir = "../examples/acme/.lake/packages"'
fresh; sed -i '1a buildDir = "../examples/acme/.lake/build"' "$t/run/lakefile.toml"; builds B34
check 1 "B34 a buildDir is red" 'has the key "buildDir"'
fresh; printf '\n[[input_file]]\nname = "plug"\npath = "../examples/acme/Plugins/P.lean"\n' >> "$t/run/lakefile.toml"; builds B35
check 1 "B35 an input_file is red" 'has the key "input_file"'
fresh; sed -i '1a notLakeKey = true' "$t/run/lakefile.toml"; builds B36
check 1 "B36 a key that Lake does not know is red" 'has the key "notLakeKey"'
fresh; printf '\n[[lean_lib]]\nname = "Up"\nroots = ["../examples/acme/Plugins/P"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Up"]/' "$t/run/lakefile.toml"
check 1 "B37 a root that is not a module name is red" 'has roots = ["../examples/acme/Plugins/P"] in the lean_lib "Up"'
fresh; mkfifo "$t/run/pipe"; check 1 "B38 a fifo under run/ is red" "run/pipe is not a regular file or a directory"
fresh; mkdir -p "$t/run/.lake"; printf '{"version": "1.3.0", "packages": []}\n' > "$t/run/.lake/package-overrides.json"
git init -q "$t"; git -C "$t" add -f run/.lake/package-overrides.json
check 1 "B39 a tracked file under run/.lake is red" "git tracks run/.lake/package-overrides.json under run/.lake"
fresh; jq -c '.packages += [{type: "path", scope: "", name: "acme", manifestFile: "lake-manifest.json", inherited: false, dir: "../examples/acme", copy: false, configFile: "lakefile.toml"}]' "$b/run/lake-manifest.json" > "$t/run/lake-manifest.json"
cat "$b/run/lake-manifest.json" >> "$t/run/lake-manifest.json"
check 1 "B40 a manifest of two JSON documents is red" "run/lake-manifest.json is not one JSON document"
mkdir -p "$work/maker"
cat > "$work/maker/lake" <<EOF
#!/usr/bin/env bash
"$real_lake" "\$@" || exit
mkdir -p examples/acme/.lake/build
EOF
chmod +x "$work/maker/lake"
fresh; status=0; PATH="$work/maker:$PATH" "$script" "$t" > "$work/out" 2>&1 || status=$?
if [ "$status" != 1 ] || ! grep -qF 'the build made a new examples/ while the real one was moved aside' "$work/out"; then
  cat "$work/out" >&2; fail "B41: exit $status, wanted 1 and the new examples/ named"
fi
held=$(find "$t/.lake" -maxdepth 1 -name 'run-boundary.*')
if [ ! -f "$held/examples/acme/Plugins/P.lean" ] || [ -e "$t/examples/acme/Plugins" ]; then
  fail "B41: the real examples/ is not left in the hold folder, or it was moved into the new one"
fi
ok "B41 a build that makes examples/ is red, and the real examples/ stays in the hold folder"
fresh; sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Ghost"]/' "$t/run/lakefile.toml"
check 1 "B42 a defaultTargets entry that names no target is red" 'has the defaultTargets entry "Ghost", which names no lean_lib or lean_exe of run/'
echo "run-boundary: done"
```

**The case table.** For each case, the table gives:
- what its tree has;
- the check that stops it, numbered as in "`run-boundary.sh`, as designed";
- the text it expects;
- its control. A control shows that the case is red for its stated reason.

Every tree that declares a `[[lean_lib]]` or `[[lean_exe]]` names it in `defaultTargets`, except
B17 to B21, which are about `defaultTargets`. "The schema's message" is `run/lakefile.toml has
<what>, outside the schema that run-boundary.sh allows`; the table gives each case's `<what>`.

| Case | Tree | Stopped by | Expected text | Control |
|---|---|---|---|---|
| B1 | the honest tree | none, exit 0 | the manifest is unchanged after | it is the green tree; it is the control of B25 and B26 |
| B2a | a require of acme, relisted | 9, schema | the schema's, `require = [` core's and acme's `]` | `relist` builds with `examples/` in place, and Lake lists acme |
| B2b | a require of acme, the manifest as committed | 9, schema | the schema's, as B2a | `refuses`: Lake refuses it with `dependency 'acme' not in manifest`, with `examples/` in place too |
| B3 | a require of `eval/x`, which requires acme, relisted | 9, schema | the schema's, `require = [` core's and `x`'s `]` | `relist` builds |
| B4 | a `lean_lib` with `srcDir = "../examples/acme"`, listed | 9, schema | the schema's, `the key "srcDir" in the lean_lib "Plugins"` | `builds`: the key is a way in |
| B5 | `run/Plug.lean` links to a plugin, the `lean_lib` `Plug` listed | 6, file kinds | `run/Plug.lean is a symbolic link; run/ holds no symbolic link` | `builds`: the link is a way in |
| B6 | a `run/lakefile.lean` | 4, `lakefile.lean` | `run/lakefile.lean runs code` | none: Lake would load the `.lean` file, which holds TOML text, so the tree does not load; the text is that check's own |
| B7 | a git manifest entry core does not pin | 10, allowlist | `the git packages core/lake-manifest.json pins` | `builds`: Lake ignores an entry no require names |
| B8 | `include_str` of a plugin in `run/Main.lean` | 11, the build | `does not build` | `builds` |
| B9 | `run/Main.lean` has a type error | 11, the build | `does not build` | none: the tree is meant not to build |
| B10 | the manifest's `packagesDir` in `examples/` | 10, allowlist | `packagesDir ../core/.lake/packages` | `builds`: Lake warns and goes on |
| B11 | a leftover hold folder | 2 | `an earlier run left examples/ moved aside`, and nothing moves | none: no tree to build |
| B12 | no `run/lake-manifest.json` | 5 | `run/lake-manifest.json is missing` | none: no tree to build |
| B13 | `run/` is a link | 3 | `run/ is missing or is a symlink` | none: no tree to build |
| B14 | an extra argument | 1 | exit 2 | none: no tree to build |
| B15 | `run/lean-toolchain` has one more newline | 8, the tie | `run/lean-toolchain differs from the root lean-toolchain` | `builds` |
| B16 | a git require of a local repository, the manifest as committed | 9, schema | the schema's, `require = [` core's and `evil`'s `]` | `refuses`: Lake refuses it with `dependency 'evil' not in manifest` |
| B17 | a `lean_lib` that `defaultTargets` leaves out | 9, schema | `leaves ["Sneak"] out of defaultTargets` | it builds by name; `aside`; listed, it is red at 11 with `does not build` |
| B18 | a `lean_exe` that `defaultTargets` leaves out | 9, schema | `leaves ["sneak"] out of defaultTargets` | the same as B17 |
| B19 | no `defaultTargets` | 9, schema | `has no defaultTargets, or an empty one` | `reads`; `aside` |
| B20 | `defaultTargets = []` | 9, schema | `has no defaultTargets, or an empty one` | `reads`; `aside` |
| B21 | `lean_lib` is a string | 9, schema | `has a lean_lib that is not a [[lean_lib]] table with a string name` | none: no tree to build |
| B22 | `run/Extra/Plug` links to `examples/acme/Plugins`, under the glob `Extra.+` of the listed `lean_lib` `Extra` | 6, file kinds | `run/Extra/Plug is a symbolic link; run/ holds no symbolic link` | `builds`, and `Extra/Plug/P.olean` exists, so the glob reached the plugin; `aside`: the link dangles and the bare build exits 0 |
| B23 | `run/Alias.lean` links to `Main.lean` | 6, file kinds | `run/Alias.lean is a symbolic link; run/ holds no symbolic link` | `aside` |
| B24 | `run/lean-toolchain` links to the root one | 6, file kinds | `run/lean-toolchain is a symbolic link; run/ holds no symbolic link` | `cmp` equal, so the tie alone accepts it; `aside` |
| B25 | the honest tree, built through a wrapper that appends to the manifest | 13 | `the build changed run/lake-manifest.json` | B1: the same tree with plain Lake passes |
| B26 | the `«mitos-core»` entry's `configFile` is `../run/Evil.lean` | 10, allowlist | `each entry field for field as Lake writes it` | B1: the entry as Lake writes it passes |
| B27 | a git entry in both manifests, `run/`'s with another `configFile` | 10, allowlist | `each entry field for field as Lake writes it` | in the case: the same entry with core's fields passes, exit 0 |
| B28 | the manifest lists acme (relisted), the lakefile as committed | 10, allowlist | `may list only «mitos-core» at ../core` | `relist` builds, then `builds`: Lake ignores an entry no require names |
| B29 | the listed `lean_lib` `Top` with `srcDir = "../tasks/x"` and `globs = ["Top.+"]`, and `tasks/x/Top/Plug` links to `examples/acme/Plugins` (the review's T1) | 9, schema | the schema's, `the key "srcDir" in the lean_lib "Top"` | `builds`, and `Top/Plug/P.olean` exists; `aside`: the link dangles and the bare build exits 0. So without the schema the boundary passed it |
| B30 | the listed `lean_lib` `Extra` with `globs = ["Extra.+"]`, all under `run/` | 9, schema | the schema's, `the key "globs" in the lean_lib "Extra"` | `builds`: the key loads, so only the schema stops it |
| B31 | the require of `mitos-core` at `../examples/acme`, the manifest as committed (the review's X1) | 9, schema | the schema's, `require = [` `mitos-core` at `../examples/acme` `]` | `builds`: Lake takes the path from the manifest |
| B32 | a second require of `mitos-core`, at `../examples/acme` (the review's X2) | 9, schema | the schema's, `require = [` both `]` | `builds` |
| B33 | the lakefile's `packagesDir` in `examples/`, the manifest as committed (the review's X3) | 9, schema | the schema's, `packagesDir = "../examples/acme/.lake/packages"` | `builds`: Lake reads the manifest's |
| B34 | `buildDir = "../examples/acme/.lake/build"` | 9, schema | the schema's, `the key "buildDir"` | `builds` |
| B35 | an `[[input_file]]` whose path is a plugin | 9, schema | the schema's, `the key "input_file"` | `builds`: the target is not built |
| B36 | `notLakeKey = true` at the top level | 9, schema | the schema's, `the key "notLakeKey"` | `builds`: Lake ignores a key it does not know |
| B37 | the listed `lean_lib` `Up` with `roots = ["../examples/acme/Plugins/P"]` | 9, schema | the schema's, `roots = ["../examples/acme/Plugins/P"] in the lean_lib "Up"` | none: the schema refuses the value, whatever Lake makes of it |
| B38 | a fifo `run/pipe` | 6, file kinds | `run/pipe is not a regular file or a directory` | none: git cannot store a fifo, and Lake reads no module from one; the text is that check's own |
| B39 | git tracks `run/.lake/package-overrides.json` | 7, tracked | `git tracks run/.lake/package-overrides.json under run/.lake` | none: the script deletes `run/.lake` before its build; the text is that check's own |
| B40 | the manifest is two JSON documents, the first with acme and the second the committed one | 10, one document | `run/lake-manifest.json is not one JSON document` | none: the text is that check's own. Without the check, `jq -e` reads the second document |
| B41 | the honest tree, built through a wrapper that makes `examples/acme/.lake/build` | 12 | `the build made a new examples/ while the real one was moved aside`; the real `examples/` is in the hold folder, and nothing moved into the new one | B1: the same tree with plain Lake passes |
| B42 | `defaultTargets = ["mitos-run", "Ghost"]`, and no target `Ghost` | 9, schema | the schema's, `the defaultTargets entry "Ghost", which names no lean_lib or lean_exe of run/` | none: the text is that rule's own, and the rule closes no way in. Lake builds the module of a target of `run/` that such an entry names, and refuses any other name with `package 'mitos-run' has no target 'Ghost'` |

**What Lake does, read in its source.** These are read in the source of the installed
`leanprover/lean4:v4.35.0` toolchain, not run. Paths are under `src/lean/lake/Lake/`, except
`Lean/` and `Init/`, which are under `src/lean/`. The stub `lake` of the evidence models some of
them (see Build notes). The builder's run with real Lake checks them through the controls above.
- **No default targets.** A bare `lake build` with none warns and exits 0, and exits 1 only with
  `--wfail` (`CLI/Main.lean:969-974`).
- **A `defaultTargets` entry** names a target of the root package, or else one of its modules: an
  executable's root or a library's module. Any other name is refused with
  `package '<package>' has no target '<name>'` (`CLI/Build.lean:105-118`,
  `Config/LeanExe.lean:133-135`, `CLI/Error.lean:79`).
- **Requires and the manifest.**
  - With a manifest, `lake build` resolves each require from it, and refuses one it does not list
    with ``dependency '<name>' not in manifest; use `lake update <name>` to add it``
    (`Load/Workspace.lean:66-67`, `Load/Resolve.lean:611-625`).
  - The source of a require is the manifest entry of its name, whatever path the lakefile gives
    (`Load/Resolve.lean:611-613`).
  - A require whose name is already a workspace package, the root's own name included, reuses that
    package before the manifest is read (`Load/Resolve.lean:212-214`).
  - Only `lake update`, or a build with no manifest, writes the manifest
    (`Load/Resolve.lean:551-558`, the one caller of `writeManifest`).
  - An entry that no require names is not materialized.
- **`packagesDir`.** A manifest whose `packagesDir` differs from the lakefile's gets a warning,
  `manifest out of date: packages directory changed`, and the build goes on with the manifest's
  directory (`Load/Resolve.lean:593-598`).
- **Package overrides.** Lake reads `.lake/package-overrides.json` of the workspace, and its
  entries replace the manifest's (`Config/Workspace.lean:212-213`, `Load/Resolve.lean:603-605`).
- **A dependency's configuration** is the file that its manifest entry's `configFile` names,
  relative to its directory, and a `.lean` name is loaded as Lean (`Load/Materialize.lean:149-150`,
  `Load/Resolve.lean:33-47`, `Load/Package.lean:93-107`). With both `lakefile.lean` and
  `lakefile.toml`, Lake loads the `.lean` one (`Load/Package.lean:112-115`).
- **The TOML loader.**
  - It reads the package's keys, then the target tables `lean_lib`, `lean_exe`, `input_file` and
    `input_dir`, then `defaultTargets` and `require` (`Load/Toml.lean:425-438`, `:483-500`).
  - It ignores a key that no configuration field names (`Load/Toml.lean:363-370`).
  - A library with `roots` and no `globs` gets its roots as its globs (`Load/Toml.lean:276-283`).
  - Target names go through `stringToLegalOrSimpleName` (`Load/Toml.lean:447`, `:498`,
    `Util/Name.lean:24-25`).
  - It reads a `lakefile.toml` with `IO.FS.readFile`, which throws on a file that is not UTF-8
    (`Load/Toml.lean:483-484`, `Init/System/IO.lean:1229-1233`).
- **Globs.** A glob such as `Extra.+` walks its directory with `readDir`, follows an entry that
  `isDir` reports, and skips one that is neither a directory nor a `.lean` file. `isDir` follows
  links and is false for a dangling one (`Config/Glob.lean:53-59`, `Lean/Util/Path.lean:33-40`,
  `Init/System/IO.lean:1162-1165`).
- **Build outputs.** A module's `.olean` is under `.lake/build/lib/lean/`, by its name
  (`Config/Defaults.lean:38-41`, `Config/Module.lean:96-102`).
- **`lean-toolchain`.** Lake reads it in `updateToolchain`, which runs only on the path that
  writes the manifest (`Load/Resolve.lean:369-376`, `:472-486`), and in `lake init`. So with the
  manifest in place, Lake's build does not read B15's extra newline.

## Threat model

These two closed lists go in the build PR's body before its first review, as written here.

### The record-driven accept

The adversary is an agent-merged plugin PR, or any PR, that edits `examples/acme/` so that a
plugin escapes acceptance, or is judged against a weaker model than its own.

In scope:
1. A record whose `model` is not `Models.<P>.model`, such as another plugin's model.
2. A record whose `plugin` field is not its file name.
3. A record that is not JSON, has no `plugin` or `model` field, or holds more than one JSON
   document, such as a wrong one first and a right one last (A25).
4. A plugin with no record, and a record with no plugin.
5. A temp file, symlink, directory or other non-record entry in `accepted/`, a symlink to a
   record outside `accepted/` included (A24), and a symlink, directory or nested file in
   `Plugins/`.
6. No record at all. An empty matrix would pass nothing and fail nothing.
7. A committed record that is not what `accept --record` writes for the tree (stale hashes).
8. A plugin named on the command line that has no record, and an empty name, which would select
   every record (A26).
9. A leg that fails, times out, is cancelled or is skipped, and a skipped `accept` or
   `run-project` job.

Out of scope:
- A record field other than `plugin` and `model` in `--no-record` mode. `--record` compares
  every byte.
- Duplicate JSON keys. jq reads the last one. `--record` compares the bytes the gate writes,
  which have one of each.
- A model module that is weak but correctly named. That is gate 8, the owner's review.
- Edits to `.github/`, which the owner merges.

### The run/ boundary

Since #1018, `mitos-gate run-boundary` reads the lakefile with Lake's own TOML reader, so the
`tomllib`/Lake item below no longer applies.

The adversary is an agent-merged PR under `run/` (P3-007 and later) that links plugin or model
code into the runner at build time, so that a plugin runs without the record check of
`mitos-gate extract`.

In scope:
1. A key or value of `run/lakefile.toml` outside the closed schema of "The lakefile schema of
   `run-boundary.sh`", at the top level or in a target. It covers each way in that this list
   named one by one before the schema:
   - a path require of `examples/acme`, under any name, with or without a manifest entry (B2a,
     B2b, B31);
   - a require of a package that requires `examples/acme`, such as `eval/score` or `eval/diff`
     (B3);
   - a path require of anything but core at `../core`, such as the repository's root package at
     `..`, and a second require (B31, B32);
   - a git require of any package (B16);
   - a lakefile `packagesDir` other than `../core/.lake/packages` (B33);
   - a `srcDir`, `globs`, `roots` or `root` that reaches out of `run/`, or that follows a link
     out of it (B4, B29, B30, B37);
   - a `buildDir`, an `input_file`, and a key that Lake does not know (B34, B35, B36).
2. A `lean_lib` or `lean_exe` of `run/` that `defaultTargets` leaves out, a missing or empty
   `defaultTargets`, a target table of the wrong shape, and a `defaultTargets` entry that names no
   target. The bare build with `examples/` moved aside would not reach a left-out target, so item
   7 would pass for it (B17 to B21, B42).
3. A `run/lake-manifest.json` that lists more than `«mitos-core»` at `../core` and the git
   packages core pins, each entry field for field, that has another `packagesDir`, or that is not
   one JSON document (B7, B10, B28, B40).
4. Any entry under `run/`, outside `run/.lake` (which the script deletes before the build), that
   is not a regular file or a directory, and `run/` or `examples/` itself as a symbolic link. A
   symbolic link into `examples/` is a way in, and a directory link under a glob dangles once
   `examples/` is moved aside, which Lake skips with no error, so the build alone would not stop
   it. A link inside `run/` or anywhere else, a fifo, a socket and a device are refused too (B5,
   B13, B22 to B24, B38).
5. A file under `run/.lake` that git tracks, such as `package-overrides.json`, which every build
   of `run/` but the boundary's reads (B39).
6. `run/lakefile.lean`, which runs code when Lake loads it, and a manifest entry whose
   `configFile` names another file, which Lake loads as that package's configuration (B6, B26,
   B27).
7. An elaboration-time read of a file under `examples/` that the build needs, so that the build
   fails when the file is missing: `include_str`, or a read whose error is not caught. Also when
   an earlier build left outputs in `run/.lake` (B8, and the controls of B17 and B18).
8. A missing manifest, and a leftover hold folder from a killed run, red with nothing moved (B11,
   B12).
9. A build that changes the manifest, as a Lake that resolved a require the manifest does not
   list would (B25), and a build that makes a new `examples/` while the real one is moved aside
   (B41). Lake v4.35.0 refuses such a require itself, as in B2b and B16.
10. A `run/lean-toolchain` that differs from the root's (B15, and B24 for a link).

Out of scope:
- Plugin or model source copied into `run/` as plain files, hard links included: git stores a
  hard link as a plain copy. With the schema, every module of `run/` is a regular file under
  `run/`, so such a copy is the one way left for plugin source to reach the build as a module.
  The verifier of the `run/` PR reads every file of `run/`.
- What `run/test.sh` itself builds or reads at test time beyond what the boundary's build of
  `defaultTargets` built, such as `lake build +<module>` of a module that no root imports, a facet
  that is not a target's default, `lake env lean <file>`, or a read of a file under `examples/`.
  The verifier of the `run/` PR reads it.
- A `run/lakefile.toml` that `tomllib` and Lake read differently. Both read TOML 1.0, and the
  verifier of the `run/` PR reads the lakefile.
- An elaboration-time read of `examples/` that tolerates a missing file: it tests `pathExists`,
  or catches the error. It builds green with `examples/` moved aside, and its output differs with
  `examples/` in place. The verifier of the `run/` PR reads it. Closing it needs a second build
  and a compare, or a sandboxed build, which this row does not take.
- Elaboration-time IO that reads plugin bytes from outside `examples/`: git objects in `.git`,
  the network, another copy in the tree, or the hold folder `.lake/run-boundary.*`, where
  `examples/` sits during the build. Also every elaboration-time write but a new `examples/`
  (in-scope item 9). Closing it needs a sandboxed build, which this row does not take (see Plan
  lines, "Not taken").
- An entry under `run/.lake` that git does not track. A PR cannot add one: CI's checkout holds
  only tracked files, and the script deletes `run/.lake` before its build, keeping a link's
  target (the review's S3, S4 and S13, untracked, exit 0; tracked, in-scope item 5 refuses them).
- What the runner reads or runs at run time. The plan routes every plugin run through
  `mitos-gate extract`, which checks the record.
- `core/`, whose changes need `spec-approved`, and the CI steps, which the owner merges.

### Checks the row adds, and where they run

| Check | Command | Job |
|---|---|---|
| The records name their plugin and `Models.<P>.model`, and match `Plugins/` | `mitos-gate accept --all --list` | `plugins` |
| One record is accepted with `--paranoid`, and its record is what the gate writes | `mitos-gate accept --all --record` | `accept` lane |
| `run/` depends on core only, holds only regular files and directories and no tracked file under `run/.lake`, keeps the root toolchain, fits the lakefile schema, and builds with `examples/` moved aside without changing its manifest or making a new `examples/` | `run-boundary.sh` | `run-project` |
| The boundary refuses each way out, and each control holds | `lake test -- --suite RunBoundary` (was `run-boundary.test.sh`, #1018) | `lean-tests` lane |
| `run/` builds and its test passes | `run/test.sh` | `run-project` |
| `prove` fails unless `accept` and `run-project` succeeded | prove's last step | `prove` |
| The three jobs keep their shape: the 18 pins of fixtures (counts and lists, prove's `ACCEPT` and `RUN_PROJECT` lines, the event rule, `needs: plugins` with no `if`, `save: "false"`, the `fromJSON` matrix, `fail-fast: false`, the `--list` line) | `gate/MitosGate/Workflow/CiShape.lean` | `checks` |

## Commit order in the original design

Each commit is green on its own.

1. `accept-plugins.sh` reads the records. `--list` and `[<plugin>]` are added, with the lines of
   round 3 (the C locale, the empty name, one JSON document). Its test gets A1 to A26, with A10's
   `PLUGINS` guard; A10's workflow lines stay as on `main` and change in commit 3. `checks-eval`
   still calls `--record`, which still accepts every record.
2. The `run/` package, and `run-boundary.sh` and its test as designed above (B1 to B42 with their
   controls: the file-kind refusal, the tracked-file check, the toolchain tie, the lakefile
   schema, one JSON document, the allowlist field for field, the checks after the build, the
   signal traps), the hash list in all 7 blocks and in LandPins, and `bump-lean.sh`'s one list
   with its test. The key changes here, together with the files it hashes, so `cache-key.test.sh`
   stays green. CI does not run the boundary yet.
3. The setup action's restore mode and the three jobs, prove's needs and funnel step, the accept
   step out of `checks-eval`, `cache-key.test.sh` at 8, A10's workflow lines, the pins in
   `cheat-shard.test.sh` (all 18 of fixtures, written on `main`'s test), `gate-tests.test.py`
   (49 status pairs) and `lake-no-cache-check.py` (the two jobs, 10 in all and 33 mutations, and
   the one `LAKE_STEP_RE` line, which names `accept-plugins.sh` only with `--record` or
   `--no-record`). The commit is not done while any of the 18 is missing.

### The CI PRs that landed first

Both open CI PRs of round 2 merged on 2026-11-29, and this design takes their layout. The rows
above are written for `main` at c452243.
- **#690** (merged at 07:11 UTC, head 2a1b1f5): `checks` and `checks-eval`, an inline cache
  block in `checks-eval`, `gate` with `needs: [prove]` and `if: always()`, and prove's corpus step
  refusing a `CHECKS_EVAL` that did not succeed. It also edited `gate/cache-logs-mutations.py`,
  `gate/cache-logs-test.sh`, `cache-key.test.sh` (6 to 7) and `lake-no-cache-check.py`. So:
  - the accept step leaves `checks-eval`;
  - there are 8 blocks with this row's restore block;
  - prove needs `[checks, checks-eval, gate-tests, cheat-shard, accept, run-project]`, and the
    funnel step stays prove's last;
  - the no-cleanup contract pins four jobs;
  - `EXPECTED_LAKE_JOBS` goes from 8 to 10.
- **#696** (merged at 08:13 UTC, head 137fec8): `checks` 30 minutes, `checks-eval` 30, `gate` 45,
  `WAIT_SECONDS` 2400, and the timeout pin of `cheat-shard.test.sh`. The new jobs keep 5, 20 and
  20 minutes, and the pin gains them after `cheat-shard 30`.
- If the line-work budget below is over at the builder's rebase, the setup-action follow-up goes
  first, as its own PR.

**YAML budget.** The gate's YAML reader refuses a workflow over 65536 bytes, 1024 openers, 2048
structural characters or 16777216 bytes of cumulative line work (`gate/MitosGate/Yaml.lean:17-20`).
Line work is the binding limit. Measured with the reader's rules for bytes, structural
characters and line work (`Yaml.lean:17-28`, read, not run); openers are not measured here:

| `ci.yml` | bytes | structural | line work |
|---|---|---|---|
| base 2070951 | 30234 | 1292 | 10853429 (65%) |
| the sketch | 33183 | 1459 | 13721017 (82%) |
| `main` at c452243, after #690 and #696 | 33035 | 1434 | 12955181 (77%) |
| `main` at c452243 and the sketch, simulated | 36080 | 1609 | 16136994 (96.2%) |

The simulated row takes `main`'s `ci.yml` and applies the sketch's changes: the two `run/` files
in each of the 10 hash lists, the renamed step, the accept step dropped, the three jobs and the
funnel step as in the sketch, and prove's wider `needs`. The first two rows equal those of round
2, so the measure reproduces them.

**CI time.** All numbers are from runs of this repository, before this row.
- `checks` on 10 runs of `main` (2026-11-28 20:22 to 11-29 00:06, all green): 529 to 884 s,
  median about 650 s. Its accept step took 137 to 187 s for both plugins. This row moves that
  step out. Cache restore took 21 to 35 s, and `Build core and gate` 2 to 35 s on a cache hit.
- `checks` on the 12 newest `main` runs: 529 to 884 s, median 628. Accept step 135 to 187 s,
  median 146.
- 40 PR runs: `checks` min 328, median 642, p90 1001, max 1103 s. Accept step median 152, p90
  189, max 199 s. `gate-tests` median 354 s (p90 708). `cheat-shard` median 387 s (p90 694).
- 100 pushes: whole run median 9.4 minutes, p90 14.9, max 29.0.
- A cold core build took 345 to 466 s in 7 of the 40 PR runs. Two cold-key runs had `checks` at
  1122 and 1163 s, against a limit of 1200. One more cold run (after the Mathlib pin) took 498 s
  for `Build core and gate` and 1055 s for `checks`. #695 was cut at the 20-minute limit, with
  `Build core and gate` at 7:44.
- Stated, not measured in CI: a warm accept leg takes 3 to 4 minutes, and a cold one 9 to 12. A
  warm `run/` build took 8 s, one measurement. The new steps of `run-project` took, once each,
  with core built: `run-boundary.test.sh` 7.0 s, `run-boundary.sh` 6.5 s, `run/test.sh` 1.5 s.
  That test was the sketch's, with 14 cases; the designed test has B1 to B42 (43 cases) and runs
  more builds, so its time is not measured.
- After #690 split `checks`, on the 12 pushes to `main` from 6c4f382 to c452243 (2026-11-29
  07:11 to 19:12 UTC, all green, read over REST): `checks` 293 to 786 s, median 384.5;
  `checks-eval` 300 to 766 s, median 361; its accept step 125 to 156 s, median 143, which this
  row moves out of `checks-eval`. The slowest leg of `gate-tests` took 302 to 734 s (median 407),
  and of `cheat-shard` 302 to 887 s (median 355.5). The slowest of the four jobs that `prove`
  needs today took 328 to 887 s in each run.
- `prove` waits for the slowest of its needs. So the new jobs make `gate` later only in a run
  where one of them ends after all four of today's. In the fastest such run above, the slowest
  took 328 s. `plugins` and a warm accept leg (3 to 4 minutes, stated) come close to that, and
  `run-project` with the designed test is not measured. The builder reads the job times in the
  PR's run and in the second `main` run.

## Evidence so far

- The base sketch was made at 2070951. On it: the accept-plugins test gave 26 ok lines (A1 to
  A22, stub lake); bump-lean 8 passed, and 2 fail with `run` dropped; cache-key 7 blocks, 13
  files, 6 paths; cheat-shard ok; `gate-tests.test.py` 12 OK; lake-no-cache 9 jobs and 31
  mutations (without #690); the sketch's B1 to B14 ok with real Lake v4.35.0, against the
  sketch's script; `run-boundary.sh` and `run/test.sh` ok on the
  real tree; shellcheck clean; LandPins exit 0 on the sketch and exit 1 on the base;
  `workflow-pins-test.sh` 325 checks; `workflow-diff.sh` 7 files, 0 differences.
- Text runs for round 2 of #708, with no Lean. `gate/lake-no-cache-check.py` from 25ddbd4, with
  the two jobs and the `LAKE_STEP_RE` line above, ran on the workflows of 25ddbd4 plus the
  sketch's `ci.yml` hunk: clean, `lake-no-cache: 9 Lake jobs pinned, 31 mutations rejected`. With
  the first round's line (a bare `accept-plugins\.sh`), the same run fails with
  `ci.yml/plugins/steps[1]: LAKE_NO_CACHE is None, want '1'`. With the `lake build` step and the
  job env taken out of `accept` and `run-project`, the line flags all four script steps, and the
  pattern of 25ddbd4 flags none (only "expected Lake jobs not checked"). The `defaultTargets`
  lines, run with Python 3.13 on the lakefiles of the stub, B1 and B17 to B21, give the exits and
  messages above; B17 and B18 pass the check once listed; a `tomllib.py` put at the root and in
  `run/` is not imported; with no `python3` on `PATH`, the fallback message refuses. B17 to B21
  need real Lake and have not run.
- Text runs for round 3, with no Lean and no real Lake, on this file as it stands, rebased on
  c452243. The saved outputs are named in Build notes.
  - **The cut.** `run-boundary.sh` (126 lines) and `run-boundary.test.sh` (227 lines) were cut
    byte for byte from this file's two code blocks. The lines of "`accept-plugins.sh`: the lines
    of round 3" were cut from this file and applied to the sketch's two files, which then have 60
    and 154 lines.
  - **The stub.** The test ran with a stub `lake`: a small Python model of Lake v4.35.0 for what
    the cases need, each rule taken from "What Lake does, read in its source". It models requires
    against the manifest, the path and `configFile` of a manifest entry, `defaultTargets` and the
    no-target warning, globs that follow a directory link and skip a dangling one, module files,
    `include_str`, imports of local modules, B9's type error, and `.olean` files.
  - **The whole test** printed its 46 `ok` lines and `run-boundary: done`, and exited 0.
  - **Each case on its own**: 44 runs (the 43 cases, B17's and B18's controls in their case's run,
    and B27's control as a run of its own), all 44 green.
  - **Each check taken out.** The cases that pin it go red, and the rest stay green:
    - the lakefile schema replaced by round 3's `defaultTargets` lines: B2a, B2b, B3, B4, B16, B29
      to B37 and B42 (29 green). Each then stops at a later check or exits 0, with another text;
    - the whole Python check taken out: those and B17 to B21 (24 green);
    - the `defaultTargets` rule: B17 to B20 and B42 (39 green). B21's message is the table check's;
    - only the rule for an entry that names no target: B42 (43 green). B42 then stops at the build;
    - the file-kind refusal narrowed to links: B38 (43 green);
    - the file-kind refusal taken out: B5, B22, B23, B24 and B38 (39 green). B5 then stops at the
      build, and B22 at the schema;
    - the prune of `run/.lake` taken out: none (44 green). Taking it out only makes the check
      refuse more (see Build notes);
    - the tracked-file check: B39; one JSON document: B40, which then stops at the build; the
      check for a new `examples/`, with the trap moving the real one back unchecked: B41, which
      then exits 0; the manifest check after the build: B25; the toolchain tie: B15. Each has
      43 green;
    - the sketch's allowlist in place of the new one: B26 and B27 (42 green).
  - **The Python check on the case lakefiles.** It ran as written, with `python3 -I` (Python
    3.13), on the lakefile of each of the 34 runs that reach it in the cases. It exits 0 on 14:
    B1, B7 to B10, B17's and B18's controls, B25 to B28 with B27's control, B40 and B41. It
    refuses the other 20, with the messages above: B2a, B2b, B3, B4, B16, B17 to B21, B29 to B37
    and B42.
  - **The Python check on other lakefiles.**
    - The sketch's `run/lakefile.toml` passes, also with a `tomllib.py` planted at the root and in
      `run/`.
    - Of the review's lakefiles F1, F2 and F5 to F25, all are refused but F9, whose
      `defaultTargets` names `mitos-run` twice, which fits the schema. F1 is not UTF-8 and gets
      the "not TOML" message.
    - Of twelve more, G1 (the three options), G7 (`supportInterpreter = true`) and G9 (dotted
      `roots`, listed) pass. G2 to G6, G8 and G10 to G12 are refused: another option, a
      non-boolean one, a nested option table, an executable with no root, an executable name with
      a dot, a non-boolean `supportInterpreter`, the name `mitos-core`, a date key and a date
      name.
    - With no `python3` on `PATH`, the fallback refuses.
  - **The review's trees**, run with the stub against the script as cut:
    - at the schema, check 9: X1 to X5, P1 to P4 (P2 because `mitos-run` is not a module name),
      T1 to T4 and N1;
    - at the file kinds, check 6: S1, S2, S5, S10, S11 and T5;
    - S12 stops at check 3, S8 and S9 at check 4, and S7 at check 5;
    - at the tracked-file check, check 7: S3, S4 and S13 with their entry tracked by git, as in
      a PR's checkout;
    - S3, S4 and S13 untracked exit 0. The script deletes `run/.lake` before its build and keeps
      a link's target. Out of scope: "An entry under `run/.lake` that git does not track";
    - S6, a hard link, exits 0. Out of scope: "Plugin or model source copied into `run/` as
      plain files, hard links included";
    - N2 stops at check 12, and `examples/` is not nested.
  - **The accept lines.** The accept test printed 33 `ok` lines and exited 0 twice: in the C
    locale, and with an `en_US.UTF-8` locale built with `localedef` in scratch (this machine's
    `locale -a` lists only `C`, `C.utf8` and `POSIX`). With that locale and one change taken out,
    its case goes red:
    - without `LC_ALL=C`, A23 (`--list` prints `["alpha","Zed"]`);
    - without `! -type f`, A24 (the run accepts all three records, and the untracked-file check
      is red after them);
    - without the one-document read, A25;
    - without the empty-name check, A26.
  - **Lints.** shellcheck 0.11.0 is clean on the four files, and
    `.claude/scripts/plan-tasks.test.sh` exits 0 on the branch.
  - **The allowlist.** It accepts the sketch's `run/lake-manifest.json` against
    `core/lake-manifest.json`, which is the same at c452243 as at 25ddbd4. It refuses the manifest
    with the `«mitos-core»` entry's `configFile` set to `../run/Evil.lean`, or mathlib's set to
    `../../../../run/Evil.lean`. The sketch's allowlist accepts all three.
- Re-read and re-run for `main` at c452243, with no Lean:
  - **What was re-read.**
    - The 89 files that
      `git diff --stat 25ddbd4 c452243 -- .github/ gate/ run/ examples/acme/accepted/` lists;
      none is under `run/` or `examples/acme/accepted/`. Of them, closely: `ci.yml`,
      `land.yml`, `cheat-shard.test.sh`, `cache-key.test.sh`, `ci-trust.sh`, `gate-tests.test.py`,
      `gate/lake-no-cache-check.py`, `gate/cache-logs-mutations.py`, `gate/cache-logs-test.sh`,
      `gate/workflow-pins-check.py` and `LandPins.lean`.
    - Also `gate/MitosGate/Imports.lean` and `gate/MitosGate/Yaml.lean`, unchanged.
    - `docs/process.md` (Libraries, the check matrix), `tasks/TEMPLATE.md`, and
      `.claude/scripts/plan-tasks.test.sh`.
    - #690 and #696 over REST, both merged.
    - `plan/`, `core/lake-manifest.json` and every tracked `lean-toolchain` and
      `lake-manifest.json` are unchanged: still 11 files.
  - **What changed in this file.**
    - The accept step leaves `checks-eval`.
    - 5 Lean cache blocks in `ci.yml`, and 7 in all (8 with this row).
    - prove's `needs`, `gate`'s `needs: [prove]`, and the timeouts.
    - The four-job no-cleanup pin, and 10 Lake jobs with 33 mutations.
    - The YAML budget, the CI times, and the `library:` field.
  - **`gate/lake-no-cache-check.py` of c452243** pins 8 jobs and rejects 29 mutations on `main`.
    It was then run with the two jobs and the `LAKE_STEP_RE` line above, on `main`'s workflows
    with `ci.yml` replaced by the simulated one of "YAML budget":
    - it is clean: `lake-no-cache: 10 Lake jobs pinned, 33 mutations rejected`;
    - with a bare `accept-plugins\.sh`, it fails with `ci.yml/plugins/steps[1]: LAKE_NO_CACHE is
      None, want '1'`;
    - unchanged, it fails because it finds `accept` and `run-project` outside
      `EXPECTED_LAKE_JOBS`.
  - **`cheat-shard.test.sh` of c452243** ran with `fail` made non-fatal, so every broken pin
    prints. Each tree held `gate/MitosGate/CheatsShard.lean`, which the test reads. On `main`'s
    `ci.yml` it has 0 FAIL lines. On the simulated one it has exactly 4, the four pins named in
    fixtures.
  - **The 18 pins of fixtures**, ported onto `main`'s test, ran on three trees:
    - on the simulated `ci.yml`, the test passes as written (exit 0, no FAIL line);
    - on `main`'s `ci.yml`, 16 pins fail. The other two are the "no `if` of their own" pins,
      which need the two jobs;
    - on the simulated `ci.yml` with `if: always()` added to `accept` and `run-project`, those
      two fail.
  - **The sketch's patch, dry-run on c452243** (`patch --dry-run`, one run per file section):
    15 of its 19 sections apply and 4 fail. The four are `ci.yml` (3 of 8 hunks fail),
    `cheat-shard.test.sh` (5 of 6), `gate-tests.test.py` (2 of 3) and `cache-key.test.sh`. That
    file's one hunk, 6 to 7, is already on `main`, so patch skips it as applied.
  - **`gate-tests.test.py`** of c452243 runs 11 tests, OK.
  - **Not re-run here**: `bump-lean.test.sh`, `cache-key.test.sh`, LandPins, `workflow-pins-test.sh`
    and `workflow-diff.sh`, which need the sketch's files rebuilt on `main`, or Lean.
- Red-path evidence without a red push: CI run 46169501210 at fc77263 (2026-11-28) shows one
  failed matrix leg (`gate-tests (0)`) making the needs result `failure`, then `prove` failure,
  then `gate` failure. The funnel step's logic is covered by the 49 local status pairs. If the
  owner wants a red run, one draft push is enough (`.coderabbit.yaml` has `drafts: false`, so a
  draft gets no bot review): one changed byte in `ToyRequire.json` and a `run/` that requires
  `examples/acme`.
- Since 2070951, `main` moved to c452243. #690 and #696 merged, and `ci.yml`, `land.yml`,
  `LandPins.lean` (the land outputs, not `cachePrefix`) and the CI pins changed with them. So the
  sketch's patch does not apply as it is. Four of its 19 file sections fail on c452243: `ci.yml`,
  `cheat-shard.test.sh`, `gate-tests.test.py` and `cache-key.test.sh` (see the dry run above).
  The builder writes `ci.yml` on `main`'s layout, as the simulated `ci.yml` of "YAML budget" does.
  The other 15 sections apply: `land.yml` at an offset of 1 line, `lake-no-cache-check.py` with
  fuzz 1, and the rest as they are. `run/`, `examples/acme/accepted/`, `bump-lean.sh`,
  `accept-plugins.sh` and the hashed files did not change. The builder must still:
  - take `run-boundary.sh` and `run-boundary.test.sh` as designed above, and run the test with
    real Lake;
  - write the other grafts: the lines of round 3 for `accept-plugins.sh`, the A10 guard, the 49
    pairs and the `LAKE_STEP_RE` line;
  - redo the `cheat-shard.test.sh` pins, all 18 of fixtures, now in `CiShape.lean`;
  - in `gate-tests.test.py`, the sketch's first hunk applies, but it is the 25-pair test that the
    49 pairs replace. Rewrite the other two hunks on `main`'s test: prove's `needs` assertion,
    and the mutations `needs`, `accept needs`, `constant accept`, `constant run-project`,
    `accept own rule` and `accept saves`, each on prove's new `needs` list (now cases of
    `Suite.WorkflowCiShape`);
  - make `cache-key.test.sh` go from 7 to 8;
  - re-measure the YAML budget at the rebase.
- Only CI can show: the accept legs (gates 2 to 6 run under bubblewrap), the cold-key times, the
  matrix from `fromJSON`, and the setup action's restore mode. The builder reads, in the PR's CI
  run: the job list (`plugins`, `accept (GoMod)`, `accept (ToyRequire)`, `run-project`), each
  leg's log with `VERDICT: ACCEPTED` and the record check, the steps of `run-project`, prove's
  last step, and the time of each job.

## Plan lines this design changes

Each is a line for the next plan PR, which the owner lands. The default is what the build
follows until he answers. The rule that leaves each to the owner is "Agent rules and plans"
(`plan/` is his), unless the line says more.

1. **"The 6 cache blocks"** (`plan/phase-3.md:105`, `:235`) becomes 8. #690 made them 7, and a
   job that must not save needs a restore-only block in the setup action. Default: 8.
2. **P3-001's Paths row** (`:335`): Owns gains `.github/scripts/cache-key.test.sh` (now under
   Reads), `cheat-shard.test.sh`, `gate-tests.test.py`, `gate/lake-no-cache-check.py` (now inside
   "the rest of `gate/`"), and the new `.github/scripts/run-boundary.sh` and its test. Default:
   yes. The pins are red without them, and #690 edited the same four for the same reason.
3. **The pre-push line** (`:410`), `lake --dir run build && run/test.sh`, passes for a `run/` that
   requires `examples/acme`. It gains `.github/scripts/run-boundary.sh`. Default: yes.
4. **What P3-007 may add to `run/`** (`:341`, `:377`). With the manifest allowlist, a new require
   in `run/` needs a `.github/` change, which P3-007 cannot make. With the lakefile schema, so does
   a key or value of `run/lakefile.toml` outside it, such as a `srcDir`, a `globs`, another Lean
   option or another target kind (see "The lakefile schema of `run-boundary.sh`"). Default: keep
   the allowlist and the schema. A new dependency of the runner, or a lakefile key outside the
   schema, is then the owner's merge. Also by "Trust infrastructure".
5. **The naming rule**: a record's model is `Models.<P>.model`. The row text ("takes each plugin
   and model from `accepted/*.json`") stays true. Default: keep the rule. It keeps the
   plugin-to-model binding out of agent-written data, where the `PLUGINS` array in `.github/`
   kept it before. All three planned pilots (GoImport, GhaUses, GoEnv) fit it. Also by "Trust
   infrastructure", because it is what CI trusts.

Not taken: naming `run-project` in exit criterion 7 (`:50`), because `prove` already enforces its
limit; and a bubblewrap sandbox around the `run/` build, because it cannot be tested where agents
work. The threat model puts it out of scope.

## Root defaults

These are the root's calls. No rule leaves them to the owner, and none is an owner ruling. The
naming rule is not one of them: plan line 5 leaves it to the owner.
- The job names and limits: `plugins` 5, `accept` 20, `run-project` 20 minutes. They fit the
  measured warm and cold times above.
- Checkout v4.4.0 and upload-artifact v4.6.2, with the version comment, in `checks`, `gate-tests` and `cheat-shard`. Download-artifact v4.3.0, with the version comment, is on `prove` and `scorecard-comment`. `plugins`, `accept` and `run-project` check out at v4.4.0 with the version comment. `checks-eval` pins its checkout
  and cache by commit since #690; the builder follows whichever form `ci.yml` uses for most jobs
  at the rebase, and `CiShape.lean` counts both forms of checkout.
- `accept` and `run-project` take the event rule from `plugins` through `needs`, not by a copy of
  the `if`. It is one rule in one place, and it saves 340 bytes of the line-work budget.
- `run-project` runs the root build, so P3-007's test can call `mitos-gate extract` without a
  `.github/` change. P3-007 cannot edit `.github/` (`plan/phase-3.md:378`).
- Three commits, in the order above.
- No `docs/process.md` row in this PR. The two rows go to the next rules batch (see deferrals).
- #696 has merged, so a cold `checks` has 30 minutes. Every run of the build PR is cold.

## Build notes

The sketch is not in the repository; the builder's brief names where it is.

- **What ran, and what did not.**
  - `run-boundary.test.sh` ran against `run-boundary.sh`, both cut from this file, but only with a
    stub `lake`, a small model of Lake (see Evidence so far). No real Lake and no Lean ran in
    round 3.
  - jq, `python3 -I`, shellcheck and the accept test with its stub ran on the lines as written.
  - No signal reached the traps, and no case makes `find` fail.
  - No case pins the `-prune` of `run/.lake` in the file-kind `find`, and none can show a
    weakening there. The prune only spares entries that the script deletes before its build.
    Taken out, the check refuses more trees, never fewer. With the stub:
    - the base build leaves no entry under `run/.lake` that is not a regular file or a
      directory;
    - with the prune taken out, all 44 runs of the cases stay green;
    - a link or a fifo under an untracked `run/.lake` passes the designed script, which then
      deletes it, and is refused once the prune is taken out.

    With real Lake, a local run after a build would also be refused if Lake left such an entry
    in `run/.lake`.
  - The claims in "What Lake does, read in its source" were read in Lake's source, not run.
- **Saved outputs.** The runs of Evidence so far are saved in the PR owner's scratch folder,
  which the owner's report to the root names, each next to the script that made it:
  - the re-cut and the byte compare: `compare2.final.out` (`extract.py`, `compare2.py`);
  - the whole test: `run-boundary-test.final.out` (`run.sh`);
  - each case alone, and each check taken out: `harness2.final.out` (`harness2.py`);
  - the Python check on the case lakefiles: `frag2-cases.final.out` and `frag2-cases.final.log`,
    one line per run (`frag2-cases.py`);
  - the Python check on the sketch's lakefile, F1 to F25 and G1 to G12: `frag2-run.final.out`
    (`frag2-run.sh`);
  - the review's trees: `atk-mine/attacks.final.out` (`atk-mine/run-attacks.sh`);
  - the accept lines: `acc/recut.final.out`, `acc/accept-C.final.out`,
    `acc/accept-en_US.final.out` and `acc/mutants.final.out` (`acc/recut.sh`);
  - shellcheck: `shellcheck.final.out` (`final-cut.sh`);
  - `plan-tasks.test.sh`: `plan-tasks.final.out`;
  - the prune of `run/.lake`: `prune-demo.out` (`prune-demo.sh`), and the `no-prune` line of
    `harness2.final.out`;
  - the runs for `main` at c452243, each from the `.sh` of the same name:
    - `main2/measure.out`, `main2/lnc.out` and `main2/jobtimes.out`;
    - `main2/shard-pins.out`, in trees that hold `gate/MitosGate/CheatsShard.lean`;
    - `main2/port-pins.out`, the 18 pins ported (`port-pins.py`);
    - `main2/dry.out`, the sketch's patch dry-run;
    - and `gate-tests-main.out`.
- **What the stub cannot show.** It models only what its header lists.
  - It builds every module each time and reuses no output from `run/.lake`. So it cannot show
    that the script's `rm -rf run/.lake` matters. The controls of B17 and B18 show that with real
    Lake.
  - It refuses the review's X4, a require named like the root package, with `not in manifest`.
    Lake would reuse the root package for it instead (`Load/Resolve.lean:212-214`,
    `Load/Workspace.lean:46`). The schema refuses X4 first either way.
  - It does not read guillemets in a lakefile name.
  - It models no `buildDir`, `input_file`, lakefile `packagesDir`, second require of one name,
    package overrides, or git require without a manifest. So the `builds` controls of B32 to B35
    pass in the stub run without a model of what Lake does with those keys. Only real Lake checks
    them.
- **What still needs real Lake.** The whole test, with Lake v4.35.0. Its controls check the Lake
  claims it rests on:
  - Lake refuses B2b and B16 with `not in manifest` while `examples/` is in place;
  - `relist` builds B2a, B3 and B28;
  - B4, B5, B7, B8, B10, B15, B22, B28 and B29 to B36 build with `examples/` in place;
  - the globs of B22 and B29 build `Extra.Plug.P` and `Top.Plug.P` through the link, and their
    bare builds exit 0 once the link dangles;
  - `Sneak` and `sneak` build by name, and `reads` builds `mitos-run` (B17 to B20);
  - the bare builds of `aside` exit 0 (B17 to B20, B22 to B24, B29);
  - B27's control passes, B25's and B41's wrappers run real Lake, and B39's `git init` and
    `git add -f` run in the runner image.

  A control that fails is a deviation from this design, which the builder reports. The builder
  does not change the case to make it pass.
- **Calls of round 3** (the PR owner's, not owner rulings).
  - The root's decisions on #708 set the symbolic-link refusal and the narrower item 7 (an
    elaboration-time read), and then the closed lakefile schema. Within the schema:
    - `leanOptions` takes only the three boolean options;
    - an executable's name may hold `-`, and it needs a `root`;
    - `name` is pinned to `mitos-run`;
    - a `defaultTargets` entry must name a target, pinned by B42. Lake refuses an unknown name
      itself, so the rule closes no way in.
  - The manifest allowlist compares each entry field for field, because a `configFile` in the
    manifest gets past item 6 (see "The manifest, field for field").
  - The file-kind refusal covers every entry that is not a regular file or a directory, not only
    links.
  - The tracked-file check runs only in a git work tree, because only git can say what is
    tracked.
  - The one-document check is its own `jq` line, before the allowlist. In `accept-plugins.sh` it
    comes after the two field checks, so A20 keeps its text.
  - B2b and B16 name Lake's message, because Lake's source shows it refuses them. B25 and B41 wrap
    Lake, because no tree reaches those checks with Lake v4.35.0.
  - B23 and B24 cover a link inside `run/` and one out of it. B28 keeps the allowlist's path entry
    pinned, now that the schema stops B2a first.
  - The out-of-scope line about a `srcDir` that walks the hold folder is gone, because the schema
    refuses `srcDir`. One out-of-scope line still names the hold folder, where the plugin bytes
    are during the build.
  - The review's X4 and X5 stay review trees, not cases. The schema refuses them as it refuses
    B31 and B32.

## Implementation on main at bf4ccf8

- #690 and #696 had merged. Acceptance moved out of `checks-eval`; `checks` has a 30-minute
  timeout, and the two new Lean jobs each have 20 minutes. The seven existing Lean cache blocks
  gain the two `run/` hash inputs. The setup action adds an eighth, restore-only block. The six
  cached paths exclude `run/.lake`. Nightly `full` and `canary` use the setup default
  `true`; nightly `diff` explicitly passes `false`.
- #721, #729 and #730 were still open at the start of implementation. They own lint ordering,
  split cache policy and repository-wide action pins, respectively. The new checkout and restore
  steps use the revisions already present on the base. The base also includes the CI check for
  tracked files under any `.lake` directory. The runner boundary checks its own package when
  called directly.
- The runner toolchain matches the root at `leanprover/lean4:v4.36.0`; its manifest takes the
  current package pins from core. The design evidence above used v4.35.0. The stub's two imports
  and Init operations need no library lemma.
- At the base, the normal accept suite had cases A1 through A13. #553 remains the owner of
  the staged-record regression. #557 owns the corrections to the older P2-012 task file.
- CI directly invokes `.github/scripts/run-boundary.test.sh` and `run/test.sh`. The former
  belongs to the `.github/scripts/*.test.sh` suites covered by the check matrix. The two proposed
  runner-specific check-matrix rows belong to the rules change in this design's deferrals.
- The normal accept suite adds A27–A29 to the designed cases. These exercise absent record
  directories (Git omits empty directories), a symlinked record directory, and a regular file
  outside the plugin filename rule. The full set is validated before selection, including when
  the caller names just one plugin. Pin review added A30 and A31 for each side's filename
  grammar, A32 for the two record fields' types and presence, and an exact three-call check
  with a new `Docs_2` record in A15.
- The runner boundary takes a nonblocking lock while a tree is being checked. Its cleanup
  handles interruption while the example tree is held. The normal boundary suite adds the seven
  schema cases requested on #662 (B43–B49), malformed options and TOML, a linked examples root,
  overlapping runs, and interruption. It uses small local packages and checks individual policy
  refusals directly. B2b and B16 check Lake's refusal of an unlisted dependency. B8 builds
  once with a required example input present. B15 builds with the extra toolchain newline.
  B17 and B18 also build with the target listed. B27 uses a real local git package. B4, B5,
  B7, B10, B19, B20, B22–B24 and B29–B36 use the valid core-only baseline and assert the
  individual refusal. The extra positive builds or directory-link controls in those design
  sketches are outside the fixture suite. B43–B55 extend its coverage. Pin review added B56 for empty and scalar library roots.
- Five isolated script-command fixtures exercise the addition to the Lake command matcher.
  `gate/lake-no-cache-test.sh` pinned 10 jobs and rejected 38 mutations on this implementation.
  The workflow test also requires exactly the plugin axis and excludes the old serial call
  in `checks-eval`.

### Implementation verification

Built on Lean v4.36.0. The checkout was rebased onto `fb07512` (#768). The root build completed
1,407 jobs and core completed 1,063 jobs. The runner built 1,565 jobs with the checkout's
`examples/` held aside, restored the original directory, and passed `run/test.sh`. The two
normal suites printed 48 `ok` lines for acceptance fixtures and 61 for the boundary fixtures.
The discovery step returned `names=["GoMod","ToyRequire"]`. The check of the statement lock
covered 262 declarations and 12 spec modules with an empty lock diff. Imports reported zero
violations. The workflow pin tests passed 333 checks.

In this checkout, bubblewrap reported `setting up uid map: Read-only file system`.
Core's `lake check` and `lake comparator --paranoid` exited 1. The named acceptance commands
for GoMod and ToyRequire each passed gates 0 and 1 and stopped at gate 2 with no judgment.
The all-record command also exited 1. The lint-test executable passed 263 of 269 cases, and all
57 cheat rows reported NO-VERDICT with the namespace unavailable. The PR body carries the
invocations and outcomes. CI is needed for independent kernels and the hosted job times.

Codex (GPT-6) performed the drift, pin, scope and no-comments reviews at `86df4e0`.
Ten distinct findings were fixed, with zero new follow-up issues and zero comment deletions.
The local review is an input to the independent trust-critical review at the published head.

## Rebase onto d259132 on 2026-12-01

#729 split the caches and moved CI setup into the shared action. Six cache blocks across setup
and land cover two keys. Elan hashes its installer and the six toolchain files. Lake hashes all
13 manifests and toolchain files. The runner adds a toolchain to both keys and a manifest to
Lake's. Land pins both strings. The cached paths are `~/.elan` for Elan and the five existing
build directories for Lake. Both setup inputs accept the literal values `true` and `false`.
The two new jobs use `save: "false"` to restore both caches.

The acceptance suite retains #793's staged-record case. The two records on the new base include
the model corpus lock. #792 owns the historical P2-012 document change. #809 tracks the four
minor findings of the previous independent review. The hosted measurements and Opus xhigh PASS
on the previous published head `1ad5f6c` belong to that head. The present round's evidence is
recorded in the PR body and the December 1 builder log.

Local verification on Lean 4.36.0 built the root (1,413 jobs), core (1,063 jobs) and the runner
(1,565 jobs). The normal suites passed 49 acceptance checks, including A2-staged, and 61 boundary
checks. The runner smoke test passed after restoring the examples directory. All 336 workflow
pins passed. The local cache check confirmed 6 blocks, 13 Lake inputs and 7 Elan inputs.
Both named acceptance commands and all-record mode stopped at gate 2 because bubblewrap could
not set up a uid map. Gates 0 and 1 passed. Core's `lake check` and `lake comparator --paranoid`
met the same host limitation.


## Rebase onto 17499fa on 2026-12-01

ML-C8e added a lint pass before judged builds. The checks-eval job keeps that pass and its
conditions on the example, differential and scorecard steps. Each acceptance matrix leg also
runs the full lint pass before it accepts its named record. The scheduled nightly workflow
matches main. The recorded results for this rebase are in the December 1 builder attempt 3.

## Rebase onto 53899b6 on 2026-12-06

Main retired the hosted `land.yml` writer and `LandPins.lean`. Their previous cache strings
and tests are historical. The active cache contract is the four blocks in the shared setup
action. The two new jobs use that action; the record workflow retains its `read` and `capture`
jobs. Nightly and the record workflow have no diff. The landed lint-before-judgment behavior
and #793's staged-record regression remain in the normal paths. #557 owns the historical
P2-012 documentation.

| #809 finding | December 6 disposition |
| --- | --- |
| 1. Required configuration files | The boundary suite checks a symlink and a directory separately at each of `run/lakefile.toml`, `run/lake-manifest.json` and `core/lake-manifest.json`. Each must stop at the required-file check. |
| 2. Runner manifest in the bump check | The bump suite exercises a stale runner dependency during `--lock` and checks that the diagnostic names the runner manifest. |
| 3. Extra positive-build and directory-link controls | B4, B5, B7, B10, B19, B20, B22–B24 and B29–B36 continue to assert their specific refusal. The additional controls from the #752 design remain tracked in #809. |
| 4. Condensed threat-model wording | The published PR body condensed the #752 lists. This local rebase leaves that editorial item in #809. |
| Notes on untracked records and TERM | The acceptance suite checks an untracked record that matches the gate's output, alongside the staged-record case. The explicit TERM trap gives the caller exit status 143 and the EXIT handler restores the examples directory. B55 checks both results. |
