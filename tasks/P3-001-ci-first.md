# tasks/P3-001-ci-first.md

phase: 3
goal: CI accepts each record of examples/acme/accepted in its own job outside checks, with no workflow line per plugin, and builds and tests the new run/ project, which is red when run/ requires examples/acme or reads it while it builds.
statement: none (tooling task)
touches: .github/workflows/ci.yml (jobs plugins, accept and run-project; prove's needs and last step; the accept step leaves checks; the hash list of its 4 Lean cache blocks; one step name), .github/workflows/land.yml (the hash list of its cache block), .github/actions/setup/action.yml (cache: restore, the input check, the hash list), .github/scripts/accept-plugins.sh and accept-plugins.test.sh, .github/scripts/bump-lean.sh and bump-lean.test.sh, .github/scripts/run-boundary.sh and run-boundary.test.sh (new), .github/scripts/cache-key.test.sh (6 blocks to 7), .github/scripts/cheat-shard.test.sh (the job pins), .github/scripts/gate-tests.test.py (prove's needs and last step), gate/MitosGate/Workflow/LandPins.lean (the hash list of cachePrefix), gate/lake-no-cache-check.py (EXPECTED_LAKE_JOBS, and one LAKE_STEP_RE line), run/lakefile.toml, run/lean-toolchain, run/lake-manifest.json, run/Main.lean, run/test.sh, tasks/P3-001-ci-first.md, ops/runs/<UTC date>/P3-001-builder-<attempt>.json
must_not_touch: statements.lock, models.lock, eval/cheats/, examples/, eval/, core/, .github/workflows/nightly.yml, docs/process.md, plan/, the rest of gate/ (gate/cache-logs-mutations.py and gate/cache-logs-test.sh included)
checks: build, imports, lock, accept-toy (.github/scripts/accept-plugins.sh --record), cheats (no case changes); the script tests accept-plugins, bump-lean, cache-key, cheat-shard, gate-tests.test.py, run-boundary; gate/workflow-pins-test.sh, gate/workflow-diff.sh, gate/lake-no-cache-test.sh, gate/cache-logs-test.sh; .github/scripts/run-boundary.sh; lake --dir run build && run/test.sh; shellcheck on each new or changed shell script; run-log check; the PR's own CI run
budget: 6 iterations · 5h wall · no prior token number (P2-012 is the nearest row)
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-001 in `plan/phase-3.md:235`, issue #662. Class B: it touches `.github/` and
  `gate/`, so the owner merges it. Wave W2: it starts after this plan's merge (#616) and the
  Phase 2 review (#702). Its Paths row is `plan/phase-3.md:335`. The plan's reason for the row is
  "CI first" (`:103-114`). Exit criterion 7 (`:50`) reads the jobs this row makes.
- Later rows rely on it. P3-007 fills `run/` (`:341`, `:377`). The plugin rows P3-013 to P3-015
  add a record and touch no `.github/` file (`:114`). P3-016 changes the nightly jobs.
- The design came from two independent candidates and a blind judge. The base is candidate 1.
  The root's synthesis added grafts from candidate 2 and changes that neither candidate had. This
  file is the merged design. Where the synthesis and the base differ, the synthesis wins.
- When the build may start: after #702 and after #696 merges. The build PR is the owner's merge
  (`.github/`, `gate/`). It is trust-critical, so it gets two verifiers.

## Design
depth: build. The base sketch is the whole change before the grafts. Its script tests, the
workflow pins and the `run/` build ran on the sketch (see Evidence so far). The grafts below are
not in the sketch. The accept legs and the bubblewrap gates run only in CI.

revisit_when: re-check after #690 merges, and after #696 merges (see "Order with the open CI
PRs"). The PR opens after #696 merges, because each of its own runs starts with a cold cache.

modules: one topic per file. Line counts are the sketch's, except the three marked as budgets. A
budget counts the file after the grafts (and, for the two `run-boundary` files, the
`defaultTargets` check). The sketch's own count follows it.
- `.github/scripts/accept-plugins.sh`: reading the record set, its match with `Plugins/`, and one
  accept per record. About 60 lines; its own layout.
- `.github/scripts/accept-plugins.test.sh`: cases A1 to A23. A budget of about 140 lines (the
  sketch: 130); its own layout.
- `.github/scripts/run-boundary.sh`: what `run/` may depend on, that `defaultTargets` names each
  of its targets, and its build with `examples/` moved aside. A budget of about 85 lines (the
  sketch: 42); copies the `fail` and `::error::` layout of `accept-plugins.sh`.
- `.github/scripts/run-boundary.test.sh`: cases B1 to B21 on small Lake trees, each with a
  control. A budget of about 175 lines (the sketch: 95); copies the fresh-tree and check layout of
  `accept-plugins.test.sh`.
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

fixtures:
- `accept-plugins.test.sh` A1 to A22, as in the sketch, with stub lake. A10 also fails when a
  line of `accept-plugins.sh` assigns a `PLUGINS` array again
  (`grep -qE '^[[:space:]]*(declare[[:space:]]+-a[[:space:]]+)?PLUGINS=' ... && fail`).
- A23 (new): `--list` sorts in the C locale. Records `Zed` and `alpha` print `["Zed","alpha"]`,
  also when the caller sets `LC_ALL=en_US.UTF-8` (the case sets it only when `locale -a` lists it).
  The script sets `LC_ALL=C` for its own sort and globs.
- `run-boundary.test.sh` B1 to B14, as in the sketch, with real Lake. Then:
  - B15 (new): `run/lean-toolchain` differs by one byte from the root `lean-toolchain`. Red.
  - B16 (new): the lakefile gains a git require of a local repository (no network), and
    `run/lake-manifest.json` stays as committed. Red, either because Lake refuses or because the
    build changed the manifest. The case records which one, in its `ok` line.
  - B17 to B21 (new): the `defaultTargets` check. B17 a `lean_lib` and B18 a `lean_exe` that
    `defaultTargets` leaves out, B19 no `defaultTargets`, B20 `defaultTargets = []`, B21 a
    `lean_lib` that is not a table. Their trees, messages and controls are in "The
    `defaultTargets` check of `run-boundary.sh`".
  - B2b gets a control: `examples/` in place, and the manifest without acme. If Lake builds, the
    claim "Lake refuses a require that the manifest does not list" is dropped from the design,
    and B2b is red through the manifest check after the build. If Lake refuses, B2b names Lake's
    message. The builder records which one.
  - Each case whose variant is a Lake tree (B2a to B10, B15, B16) has a control. The control is
    the same tree with `examples/` in place and only `lake --dir run build`. It must build, so the
    red case is red for its stated reason. B1 is the green tree, B17 to B20 have the controls
    given with them, and B11 to B14 and B21 have no tree to build.
  - `relist` must succeed. The sketch ended it in `|| true`, which hid a failed relist.
- `bump-lean.test.sh`: "every tracked workspace is updated", tied to
  `git ls-files '*lake-manifest.json'`.
- `gate-tests.test.py`: `test_prove_fails_unless_accept_and_run_project_succeeded` runs prove's
  last step for each pair of statuses from `success`, `failure`, `cancelled`, `skipped`,
  `timed_out`, the empty string and one unknown value. That is 49 pairs. Only
  (`success`, `success`) exits 0. Each red pair prints the `::error::` line that names the job
  and its status. Also the new mutations of `test_workflow_shape_and_contract_mutations`.
- `cheat-shard.test.sh`: the new job pins. `cache-key.test.sh`: 7 blocks.
  `lake-no-cache-check.py`: `accept` and `run-project` in `EXPECTED_LAKE_JOBS`, 9 jobs and not
  `plugins`, and the one `LAKE_STEP_RE` line of "For later steps in the new jobs". Its own run
  then pins 9 jobs and rejects 31 mutations.

cut_line: ships the record-driven accept matrix, the prove funnel, the `run/` stub with its
boundary check and test, the 13-file cache key, the setup action's restore mode and one workspace
list in `bump-lean.sh`. It leaves the runner itself to P3-007, the check-matrix rows to a rules
PR, and the inline cache steps of `gate-tests` and `cheat-shard` to a follow-up.

deferrals:
- From this row to a rules PR (`docs/process.md`, owner-kept): two "What runs where" rows.
  "`run/` requires only core and builds without `examples/`" (`.github/scripts/run-boundary.sh`),
  and "`run/` builds and passes its test" (`lake --dir run build && run/test.sh`).
- From this row to a follow-up issue (CI and toolchain): `gate-tests` and `cheat-shard` use the
  setup action with `cache: restore`, as #168 planned. It frees about 2.5 million of the YAML
  reader's line-work budget (measured on the sketch: 13721017 to 11264146). It edits
  `gate/cache-logs-test.sh` and `gate/cache-logs-mutations.py`, whose predecessor pins name
  `actions/cache/restore@v4`.
- From this row to a follow-up issue: a second `restore-keys` fallback (`lean-`), so that a key
  change restores the last cache instead of starting cold. It edits `cache-key.test.sh` and
  LandPins.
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

mathlib: none applies to new statements. The row adds no Lean statement. `run/Main.lean` is a
stub with no proof. `gate/MitosGate/Workflow/LandPins.lean` changes one string, under the import
rule of `gate/` (Init, Std, Lean and MitosGate only, `plan/phase-3.md:206`). `run/` gets Mathlib
through core's require, at the same tag. So P3-007 may import the Mathlib modules that core
already imports, and it needs no new package.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (ops/runs/)

## The contract later rows rely on

**For a plugin row (P3-013 to P3-015, P3-016).**
- A record is `examples/acme/accepted/<P>.json`. `<P>` matches `[A-Za-z][A-Za-z0-9_]*`. Its
  `.plugin` is `<P>`, and its `.model` is `Models.<P>.model`. `examples/acme/Plugins/<P>.lean`
  exists and is a regular file. Nothing else is in `accepted/` or `Plugins/`.
- CI then runs, in a leg named `accept (<P>)` with a 20-minute limit,
  `lake exe mitos-gate accept --workspace examples/acme --plugin <P> --model Models.<P>.model --paranoid --record`.
  It fails unless the committed record is byte for byte what the gate wrote, and the gate left no
  other file. `prove`, and so `gate`, is red unless every leg passed. The PR touches no
  `.github/` file.
- `accept-plugins.sh --list` prints the record names as one compact JSON array, one name per
  record, sorted in the C locale, such as `["GoMod","ToyRequire"]`. `--record [<P>]` and
  `--no-record [<P>]` run every record, or one. Every mode first checks the records and
  `Plugins/` against each other, before any accept. Exit 0 is all accepted, 1 is red, 2 is a
  usage error.
- The error lines name the rule. Examples: "`Plugins/` holds [..] and `accepted/` holds records
  for [..]"; "`<record>` does not name the model Models.X.model, the one plugin X is judged
  against"; "`accepted/` holds no record …".

**For P3-007 (the runner).**
- `run/` is the Lake package `mitos-run`. It has `packagesDir = "../core/.lake/packages"`, one
  require (`mitos-core` at `../core`), `warningAsError = true`, and the `lean_exe` `mitos-run`
  with root `Main`. Its committed `run/lake-manifest.json` lists `«mitos-core»` at `../core` and
  core's git packages at core's revisions, and nothing else. A new require, or a `lakefile.lean`,
  needs a `.github/` change.
- Every library and executable of `run/` is in `defaultTargets`: the `name` of each `[[lean_lib]]`
  and `[[lean_exe]]` is in it, and it is not empty or missing. So the boundary's bare build
  reaches every target. `run-boundary.sh` refuses a `run/lakefile.toml` that breaks this (see
  "The `defaultTargets` check of `run-boundary.sh`").
- `run/lean-toolchain` is byte-equal to the root `lean-toolchain`. P3-007 owns the rest of `run/`.
- The `run-project` job runs with `LAKE_NO_CACHE=1` and a 20-minute limit, in this order:
  1. the setup action with `cache: restore` (cache restored, elan, the toolchain, bubblewrap and
     the user-namespace sysctl);
  2. `lake build` at the root, so `.lake/build/bin/mitos-gate` exists for `mitos-gate extract`;
  3. `run-boundary.test.sh`;
  4. `run-boundary.sh`, which deletes `run/.lake` and builds `run/` with `examples/` moved aside;
  5. `run/test.sh` from the repository root, with `examples/` back in place.
  `run/test.sh` passes when it exits 0. P3-007 may rewrite it freely.
- `run-boundary.sh [<root>]` checks, in order: no leftover `.lake/run-boundary.*` folder;
  `examples/` and `run/` exist and are not symlinks; no `run/lakefile.lean`; `run/lakefile.toml`,
  `run/lake-manifest.json` and `core/lake-manifest.json` are regular files; `run/lean-toolchain`
  equals the root `lean-toolchain`; `defaultTargets` names every `lean_lib` and `lean_exe` of
  `run/` (`python3 -I` with `tomllib`, see below); the manifest allowlist (jq: `packagesDir` is
  `../core/.lake/packages`; the only non-git package is `«mitos-core»` at `../core`; the git
  packages equal core's). Then it saves a copy of the manifest, deletes `run/.lake`, moves
  `examples/` to a hold folder under `.lake/run-boundary.XXXXXX`, and runs `lake --dir run build`.
  After the build, the manifest must equal the saved copy (`cmp`; in CI this is the same as
  `git diff --exit-code run/lake-manifest.json`). An EXIT trap moves `examples/` back, and HUP,
  INT and TERM exit through it (`trap 'exit 129' HUP`, `trap 'exit 130' INT`,
  `trap 'exit 143' TERM`).
- `run/.lake` is not cached, so each run builds the modules of `run/`. Core's builds come from
  the cache.
- `run/` gets Mathlib through core's require (see `mathlib:`).

**For a toolchain bump and the canary.**
- `bump-lean.sh` has one list, `workspaces=(. examples/acme eval/score eval/mutants eval/diff run)`,
  in update order, after core. A new workspace with a tracked `lake-manifest.json` must join it,
  or `bump-lean.test.sh` ("every tracked workspace is updated") fails.

**For the cache.**
- The key hashes the 13 tracked toolchains and manifests (11 at 25ddbd4, plus the two of `run/`),
  in `git ls-files` order. The cached paths stay the 6 of today.
- A job that restores without saving uses `./.github/actions/setup` with `cache: restore`.
- Inside `ci.yml`, only `checks` saves, on a push to `main`. Nightly's `full` and `canary` jobs
  use the setup action with the default `cache: true`, so they may save too.
- A new key shows a cache hit only after the merge. Every run of the PR is cold, and so is the
  first push to `main`. The builder reads the hit and the warm times on the second `main` run.

**For later steps in the new jobs.**
- `accept` and `run-project` read no cheat or mutant logs. So they have no "Drop restored cheat
  and mutant logs" step, and `gate/cache-logs-mutations.py` pins exactly three jobs in `ci.yml` at
  25ddbd4 (`checks`, `gate-tests`, `cheat-shard`; its line 13 also pins nightly's `full`). A later
  step that reads those logs in a new job adds the cleanup and edits that pin.
- `accept` and `run-project` set `LAKE_NO_CACHE: '1'` in the job env. `LAKE_STEP_RE` in
  `gate/lake-no-cache-check.py` does not see that `accept-plugins.sh --record`,
  `run-boundary.sh`, `run-boundary.test.sh` and `run/test.sh` run Lake. The jobs' own `lake build`
  steps put them in the checked set anyway. The builder adds the scripts to the pattern in one
  line, so a step that runs only a script is checked too:
  `r"|accept-plugins\.sh\s+--(?:no-)?record|run-boundary(?:\.test)?\.sh|run/test\.sh"`.
  It names `accept-plugins.sh` only with `--record` or `--no-record`, because `--list` runs no
  Lake. The `plugins` job runs `--list` and sets no `LAKE_NO_CACHE`, so a bare
  `accept-plugins\.sh` would match its step and fail the check
  (`ci.yml/plugins/steps[1]: LAKE_NO_CACHE is None, want '1'`). The line also matches nightly
  `full`'s `accept-plugins.sh --record` step, whose job already sets `LAKE_NO_CACHE: '1'`; the
  canary's `--no-record` step matched already. `EXPECTED_LAKE_JOBS` gains `accept` and
  `run-project`, and not `plugins`: 9 jobs.

**For exit criterion 7.** The jobs it reads are `checks` and each `accept (<P>)`.

### The CI graph

```
plugins (5 min, no Lean) ──► accept (P) ×N (20 min each) ──┐
                         └─► run-project (20 min) ─────────┤
checks (20 min) ───────────────────────────────────────────┤
gate-tests ×3 (20 min) ────────────────────────────────────┼──► prove (10 min) ◄── gate polls it
cheat-shard ×3 (30 min) ───────────────────────────────────┘
```

- `plugins`: 5 minutes, the same `if` as `checks`, output `names` from
  `accept-plugins.sh --list`. `--list` runs no Lake, so the job sets no `LAKE_NO_CACHE`, and the
  `LAKE_STEP_RE` line above does not match its step.
- `accept`: `needs: plugins`, no `if` of its own, 20 minutes, matrix
  `plugin: ${{ fromJSON(needs.plugins.outputs.names) }}`, `fail-fast: false`,
  `LAKE_NO_CACHE: '1'`. Steps: the setup action with `cache: restore`, `lake build`, then
  `accept-plugins.sh --record "$PLUGIN"`.
- `run-project`: `needs: plugins`, 20 minutes, the steps in the P3-007 contract above.
- `prove`: `needs: [checks, gate-tests, cheat-shard, accept, run-project]`. Its last step is
  "Every record is accepted, and run/ builds and passes its test". It reads `ACCEPT` and
  `RUN_PROJECT` from `needs.<job>.result` and runs
  `[ "$ACCEPT" = success ] || { echo "::error::accept ended $ACCEPT"; exit 1; }`, and the same for
  `RUN_PROJECT`. A matrix job's result is `success` only when every leg succeeded, and a skipped
  job is `skipped`. So a red, cancelled or skipped leg fails `prove`. The step is last, so the
  corpus logs (`cheat-logs`) still upload when an accept leg is red.
- `gate` stays the only required check, with no `needs` and no job `if`. It polls `prove` through
  `ci-trust.sh aggregate`, as today.

### The `defaultTargets` check of `run-boundary.sh`

The boundary builds with a bare `lake --dir run build`. In Lake v4.35.0 that builds only the root
package's `defaultTargets`. With none, it builds nothing, warns and exits 0. So without this check
a `run/` PR could put a `srcDir = "../examples/acme"`, a symlink or an `include_str` (in-scope
items 6 to 8 of the boundary) in a target that the bare build does not reach, or empty
`defaultTargets`. It could then build that target from `run/test.sh` with `examples/` back in
place. The check makes the build with `examples/` moved aside reach every library and executable
of `run/`.

- **Rule.** `defaultTargets` in `run/lakefile.toml` is a non-empty list of strings, and it holds
  the `name` of every `[[lean_lib]]` and every `[[lean_exe]]`. In a TOML lakefile only these two
  kinds build Lean modules of `run/`, and a `run/lakefile.lean` is refused before this check. A
  name in `defaultTargets` that is no target is Lake's to refuse.
- **Place.** After the toolchain tie and before the manifest allowlist, so it runs before
  anything is deleted or moved.
- **Tool.** `python3 -I` with `tomllib`, which is in the standard library from Python 3.11. The
  ubuntu-24.04 image's `python3` is 3.12, the one `gate-tests` already runs with `python3 -I`.
  `-I` keeps the current directory, the script's directory and the `PYTHON*` variables out. So a
  `tomllib.py` that a PR puts at the root or in `run/` is not imported. A missing `python3`, or
  one without `tomllib`, prints nothing on stdout and exits non-zero, so the fallback message
  refuses it.

The lines, as they go into `run-boundary.sh`:

```bash
why=$(python3 -I - run/lakefile.toml <<'PY'
import json, sys, tomllib

def refuse(why):
    print(why)
    sys.exit(1)

try:
    with open(sys.argv[1], "rb") as f:
        cfg = tomllib.load(f)
except tomllib.TOMLDecodeError as err:
    refuse(f"run/lakefile.toml is not TOML that tomllib reads ({err})")
names = []
for kind in ("lean_lib", "lean_exe"):
    tables = cfg.get(kind, [])
    if not isinstance(tables, list) or not all(isinstance(t, dict) and isinstance(t.get("name"), str) for t in tables):
        refuse(f"run/lakefile.toml has a {kind} that is not a [[{kind}]] table with a string name")
    names += [t["name"] for t in tables]
default = cfg.get("defaultTargets")
if not isinstance(default, list) or not default or not all(isinstance(n, str) for n in default):
    refuse("run/lakefile.toml has no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every lean_lib and lean_exe of run/ in defaultTargets")
missing = sorted(set(names) - set(default))
if missing:
    refuse(f"run/lakefile.toml leaves {json.dumps(missing)} out of defaultTargets, so the build with examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in defaultTargets")
PY
) || fail "${why:-python3 3.11 or later could not check the targets of run/lakefile.toml}"
```

Each refusal is one `::error::run-boundary.sh: <message>` line, through `fail`, then exit 1:
- No `defaultTargets`, an empty one, or one that is not a list of strings: `run/lakefile.toml has
  no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every lean_lib
  and lean_exe of run/ in defaultTargets`.
- A target left out: `run/lakefile.toml leaves ["Sneak"] out of defaultTargets, so the build with
  examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in
  defaultTargets`. The array is every left-out name, sorted by code point, as JSON.
- `run/lakefile.toml has a lean_lib that is not a [[lean_lib]] table with a string name`, and the
  same for `lean_exe`.
- `run/lakefile.toml is not TOML that tomllib reads (<tomllib's message>)`. Lake cannot load such
  a file either, so it has no case.
- `python3 3.11 or later could not check the targets of run/lakefile.toml`, when Python printed
  no reason.

**The stub passes.** The stub `run/lakefile.toml` has one `lean_exe`, no `lean_lib`, and names
the exe in `defaultTargets`:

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

**The cases**, in `run-boundary.test.sh` after B16, with real Lake and the test's `fresh` and
`check`. Three new helpers:

```bash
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
```

The controls:
- B17 and B18: the left-out target builds with `examples/` in place, so it is a real target that
  reads `examples/`. `aside` exits 0, so the bare build does not reach it, and only the check
  stops the case. Listed in `defaultTargets`, the same tree is red with "does not build".
- B19 and B20: `mitos-run` builds with `examples/` in place. `aside` exits 0: with no
  `defaultTargets` the bare build builds nothing, though `run/Main.lean` reads `examples/`. B8 is
  the same `run/Main.lean` with `defaultTargets = ["mitos-run"]`, and it is red with "does not
  build". If Lake v4.35.0 refuses the bare build in B19 or B20 instead of exiting 0, the case
  records Lake's message in its `ok` line in place of `aside`, and the check still makes it red.
- B21 has no tree to build.

## Threat model

These two closed lists go in the build PR's body before its first review, as written here.

### The record-driven accept

The adversary is an agent-merged plugin PR, or any PR, that edits `examples/acme/` so that a
plugin escapes acceptance, or is judged against a weaker model than its own.

In scope:
1. A record whose `model` is not `Models.<P>.model`, such as another plugin's model.
2. A record whose `plugin` field is not its file name.
3. A record that is not JSON, or has no `plugin` or `model` field.
4. A plugin with no record, and a record with no plugin.
5. A temp file, symlink, directory or other non-record entry in `accepted/`, and a symlink,
   directory or nested file in `Plugins/`.
6. No record at all. An empty matrix would pass nothing and fail nothing.
7. A committed record that is not what `accept --record` writes for the tree (stale hashes).
8. A plugin named on the command line that has no record.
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

The adversary is an agent-merged PR under `run/` (P3-007 and later) that links plugin or model
code into the runner at build time, so that a plugin runs without the record check of
`mitos-gate extract`.

In scope:
1. A path require of `examples/acme`, under any name, with or without a manifest entry.
2. A require of a package that requires `examples/acme`, such as `eval/score` or `eval/diff`.
3. A path require of anything but core, such as the root package.
4. A git require of anything core does not pin, such as this repository at some revision.
5. A `packagesDir` other than `../core/.lake/packages`.
6. A `srcDir` or `root` that reaches into `examples/`.
7. A symlink inside `run/` that points into `examples/`, and `run/` itself as a symlink.
8. An elaboration-time read of a file under `examples/`, such as `include_str`, even when an
   earlier build left outputs in `run/.lake`.
9. `run/lakefile.lean`, which runs code when Lake loads it.
10. A missing manifest, and a leftover hold folder from a killed run (red, and nothing moves).
11. A lakefile that requires more than the manifest lists. The manifest is checked after the
    build too.
12. A `run/lean-toolchain` that differs from the root's.
13. A `lean_lib` or `lean_exe` of `run/` that `defaultTargets` leaves out, and a missing or empty
    `defaultTargets`. The bare build with `examples/` moved aside would not reach that target, so
    items 6 to 8 would pass for it (B17 to B21).

Out of scope:
- Plugin or model source copied into `run/` as plain files. The verifier of the `run/` PR reads
  it.
- What `run/test.sh` itself builds or reads at test time beyond what the boundary's build of
  `defaultTargets` built, such as `lake build +<module>` of a module that no root imports, a facet
  that is not a target's default, `lake env lean <file>`, or a read of a file under `examples/`.
  The verifier of the `run/` PR reads it.
- A `run/lakefile.toml` that `tomllib` and Lake read differently. Both read TOML 1.0, and the
  verifier of the `run/` PR reads the lakefile.
- Elaboration-time IO that reads plugin bytes from outside `examples/`: git objects in `.git`,
  the network, or another copy in the tree. Closing it needs a sandboxed build, which this row
  does not take (see Plan lines, "Not taken").
- What the runner reads or runs at run time. The plan routes every plugin run through
  `mitos-gate extract`, which checks the record.
- `core/`, whose changes need `spec-approved`, and the CI steps, which the owner merges.

### Checks the row adds, and where they run

| Check | Command | Job |
|---|---|---|
| The records name their plugin and `Models.<P>.model`, and match `Plugins/` | `accept-plugins.sh --list` | `plugins` |
| One record is accepted with `--paranoid`, and its record is what the gate writes | `accept-plugins.sh --record "$PLUGIN"` | `accept (P)` |
| `run/` depends on core only, keeps the root toolchain, names every target in `defaultTargets`, and builds with `examples/` moved aside | `run-boundary.sh` | `run-project` |
| The boundary refuses each way out, and each control builds | `run-boundary.test.sh` | `run-project` |
| `run/` builds and its test passes | `run/test.sh` | `run-project` |
| `prove` fails unless `accept` and `run-project` succeeded | prove's last step | `prove` |

## Commit order

Each commit is green on its own.

1. `accept-plugins.sh` reads the records. `--list` and `[<plugin>]` are added, with the C-locale
   sort. Its test gets A1 to A23, with A10's `PLUGINS` guard; A10's workflow lines stay as on
   `main` and change in commit 3. `checks` still calls `--record`, which still accepts every
   record.
2. The `run/` package, `run-boundary.sh` and its test (B1 to B21, the controls, the toolchain tie,
   the `defaultTargets` check, the manifest check after the build, the signal traps), the hash
   list in all 6 blocks and in
   LandPins, and `bump-lean.sh`'s one list with its test. The key changes here, together with the
   files it hashes, so `cache-key.test.sh` stays green. CI does not run the boundary yet.
3. The setup action's restore mode and the three jobs, prove's needs and funnel step, the accept
   step out of `checks`, `cache-key.test.sh` at 7, A10's workflow lines, the pins in
   `cheat-shard.test.sh`, `gate-tests.test.py` (49 status pairs) and `lake-no-cache-check.py`
   (the two jobs, 9 in all, and the one `LAKE_STEP_RE` line, which names `accept-plugins.sh` only
   with `--record` or `--no-record`).

### Order with the open CI PRs

- **#696 lands first** (open at 2a889c5: `checks` 20 to 30 minutes, `gate` 30 to 45,
  `WAIT_SECONDS` 1500 to 2400, and the timeout pins). Open this PR after it merges, because every
  run of this PR is cold, and a cold `checks` was cut near 20 minutes (#695). After #696 only the
  `expect` line of `cheat-shard.test.sh` conflicts. The new string has `checks 30` and `gate 45`.
  The new jobs keep 5, 20 and 20 minutes.
- **#690 lands first** (open at 2a1b1f5: it splits `checks` into `checks` and `checks-eval`, adds
  an inline cache block, gives `gate` `needs: [prove]`, and makes prove's corpus step refuse
  `CHECKS_EVAL`). Then the accept step leaves `checks-eval`, not `checks`. The block count is 8.
  `prove` needs `[checks, checks-eval, gate-tests, cheat-shard, accept, run-project]`, and the
  funnel step stays prove's last. #690 also edits `gate/cache-logs-mutations.py`,
  `gate/cache-logs-test.sh`, `cache-key.test.sh` (6 to 7) and `lake-no-cache-check.py`
  (`checks-eval`). So the exact-three pin of the no-cleanup contract becomes four, and this row's
  `cache-key.test.sh` count goes 7 to 8. The builder rebases and re-measures the YAML budget. If
  it is over, the setup-action follow-up goes first, as its own PR.
- **Neither lands**: as above, with 7 blocks.

**YAML budget.** The gate's YAML reader refuses a workflow over 65536 bytes, 1024 openers, 2048
structural characters or 16777216 bytes of cumulative line work (`gate/MitosGate/Yaml.lean:17-20`).
Line work is the binding limit. Measured with the reader's rules:

| `ci.yml` | bytes | structural | line work |
|---|---|---|---|
| base 2070951 | 30234 | 1292 | 10853429 (65%) |
| the sketch | 33183 | 1459 | 13721017 (82%) |
| #690 at effc2d4 | 33035 | 1434 | 12955181 (77%) |
| #690 at effc2d4 and the sketch, simulated | 36077 | 1609 | 16156049 (about 96.7%) |

#690 has moved to 2a1b1f5 since, so the last two rows must be measured again.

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
- `prove` waits for the slowest of its needs, and the new jobs end before `checks`. So the time
  to `gate` does not grow.

## Evidence so far

- The base sketch was made at 2070951. On it: the accept-plugins test gave 26 ok lines (A1 to
  A22, stub lake); bump-lean 8 passed, and 2 fail with `run` dropped; cache-key 7 blocks, 13
  files, 6 paths; cheat-shard ok; `gate-tests.test.py` 12 OK; lake-no-cache 9 jobs and 31
  mutations; B1 to B14 ok with real Lake v4.35.0; `run-boundary.sh` and `run/test.sh` ok on the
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
- Red-path evidence without a red push: CI run 46169501210 at fc77263 (2026-11-28) shows one
  failed matrix leg (`gate-tests (0)`) making the needs result `failure`, then `prove` failure,
  then `gate` failure. The funnel step's logic is covered by the 49 local status pairs. If the
  owner wants a red run, one draft push is enough (`.coderabbit.yaml` has `drafts: false`, so a
  draft gets no bot review): one changed byte in `ToyRequire.json` and a `run/` that requires
  `examples/acme`.
- Since 2070951, `main` (25ddbd4) changed only `tasks/510-*` and `ops/runs/`. So the sketch still
  applies. The builder must still: write the grafts (A23, the A10 guard, B15, B16, the B2b
  control, the controls, `relist`, the traps, the manifest check after the build, the 49 pairs,
  the `LAKE_STEP_RE` line, the `defaultTargets` check with B17 to B21); rebase after #696 and
  redo the `cheat-shard.test.sh` pin; and, if #690 lands first, take its layout and re-measure the
  YAML budget.
- Only CI can show: the accept legs (gates 2 to 6 run under bubblewrap), the cold-key times, the
  matrix from `fromJSON`, and the setup action's restore mode. The builder reads, in the PR's CI
  run: the job list (`plugins`, `accept (GoMod)`, `accept (ToyRequire)`, `run-project`), each
  leg's log with `VERDICT: ACCEPTED` and the record check, the steps of `run-project`, prove's
  last step, and the time of each job.

## Plan lines this design changes

Each is a line for the next plan PR, which the owner lands. The default is what the build
follows until he answers. The rule that leaves each to the owner is "Agent rules and plans"
(`plan/` is his), unless the line says more.

1. **"The 6 cache blocks"** (`plan/phase-3.md:105`, `:235`) becomes 7. A job that must not save
   needs a restore-only block in the setup action. It is 8 with #690. Default: 7.
2. **P3-001's Paths row** (`:335`): Owns gains `.github/scripts/cache-key.test.sh` (now under
   Reads), `cheat-shard.test.sh`, `gate-tests.test.py`, `gate/lake-no-cache-check.py` (now inside
   "the rest of `gate/`"), and the new `.github/scripts/run-boundary.sh` and its test. Default:
   yes. The pins are red without them, and #690 edits the same four for the same reason.
3. **The pre-push line** (`:410`), `lake --dir run build && run/test.sh`, passes for a `run/` that
   requires `examples/acme`. It gains `.github/scripts/run-boundary.sh`. Default: yes.
4. **What P3-007 may add to `run/`** (`:341`, `:377`). With the manifest allowlist, a new require
   in `run/` needs a `.github/` change, which P3-007 cannot make. Default: keep the allowlist. A
   new dependency of the runner is then the owner's merge. Also by "Trust infrastructure".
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
- `@v4` actions, as in the rest of `ci.yml`.
- `accept` and `run-project` take the event rule from `plugins` through `needs`, not by a copy of
  the `if`. It is one rule in one place, and it saves 340 bytes of the line-work budget.
- `run-project` runs the root build, so P3-007's test can call `mitos-gate extract` without a
  `.github/` change. P3-007 cannot edit `.github/` (`plan/phase-3.md:377`).
- Three commits, in the order above.
- No `docs/process.md` row in this PR. The two rows go to the next rules batch (see deferrals).
- The PR opens after #696 merges, because each of its runs is cold.

## Build notes

the sketch is not in the repository; the builder's brief names where it is.
