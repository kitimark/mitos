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
not in the sketch. `run-boundary.sh` and `run-boundary.test.sh` are given whole in this file, grafts
included (see "`run-boundary.sh`, as designed" and "`run-boundary.test.sh`, as designed"). The
accept legs and the bubblewrap gates run only in CI.

revisit_when: re-check after #690 merges, and after #696 merges (see "Order with the open CI
PRs"). The PR opens after #696 merges, because each of its own runs starts with a cold cache.

modules: one topic per file. Line counts are the sketch's, except one budget and the two
`run-boundary` files. The budget counts the file after the grafts. The two `run-boundary` files
are given whole below, so their counts are exact. The sketch's own count follows each.
- `.github/scripts/accept-plugins.sh`: reading the record set, its match with `Plugins/`, and one
  accept per record. About 60 lines; its own layout.
- `.github/scripts/accept-plugins.test.sh`: cases A1 to A23. A budget of about 140 lines (the
  sketch: 130); its own layout.
- `.github/scripts/run-boundary.sh`: what `run/` may depend on, that it holds no symbolic link,
  that `defaultTargets` names each of its targets, and its build with `examples/` moved aside. 78
  lines as designed below (the sketch: 42); copies the `fail` and `::error::` layout of
  `accept-plugins.sh`.
- `.github/scripts/run-boundary.test.sh`: cases B1 to B27 on small Lake trees (B2 is B2a and B2b,
  and B17, B18 and B27 print a control line too, so 31 `ok` lines). The case table below names
  each case's control, or why it has none. 173 lines as designed below (the sketch: 95); copies the
  fresh-tree and check layout of `accept-plugins.test.sh`.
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
- `run-boundary.test.sh`, with real Lake, exactly as given in "`run-boundary.test.sh`, as
  designed". It keeps the sketch's B1 to B14, with the changes that section lists. Then:
  - B15 (new): `run/lean-toolchain` differs by one byte from the root `lean-toolchain` (one more
    newline). Red.
  - B16 (new): the lakefile gains a git require of a local repository (no network), and
    `run/lake-manifest.json` stays as committed. Red, because Lake refuses a require that the
    manifest does not list. The case names Lake's message.
  - B17 to B21 (new): the `defaultTargets` check. B17 a `lean_lib` and B18 a `lean_exe` that
    `defaultTargets` leaves out, B19 no `defaultTargets`, B20 `defaultTargets = []`, B21 a
    `lean_lib` that is not a table. Their messages and controls are in "The `defaultTargets`
    check of `run-boundary.sh`".
  - B22 to B24 (new): the symbolic-link refusal. B22 a directory link under a glob of a listed
    library, which dangles once `examples/` is moved aside, B23 a link to a file inside `run/`,
    and B24 a `run/lean-toolchain` that links to the root one.
  - B25 (new): the manifest check after the build. B26 and B27 (new): the manifest allowlist
    compares each entry field for field, so a `configFile` that names another file is red.
  - B2b's control: `examples/` in place, and the manifest without acme. Lake refuses it with
    `dependency 'acme' not in manifest` (read, not run: see "What Lake does, read in its
    source"). So the claim "Lake refuses a require that the manifest does not list" stays, and
    B2b names Lake's message. If real Lake builds the tree instead, the control fails, and the
    builder reports that as a deviation from this design.
  - Each case states its control, or why it has none, in the case table. A control shows that the
    case is red for its stated reason.
  - `relist` must succeed: it deletes the manifest, then runs `builds`. The sketch ended it in
    `|| true`, which hid a failed relist.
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
  then pins 9 jobs and rejects 31 mutations. With #690's `checks-eval` they are 10 and 33, because
  the check adds two mutations per pinned job; re-measure after the rebase.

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
  core's git packages at core's revisions, and nothing else, each entry field for field as Lake
  writes it: the `«mitos-core»` entry is exactly the one in the allowlist of "`run-boundary.sh`,
  as designed" (its `configFile` is `lakefile.toml`), and each git entry equals core's entry in
  every field but `inherited`. The sketch's `run/lake-manifest.json`, which Lake wrote, passes
  this against `core/lake-manifest.json` at 25ddbd4. A new require, or a `lakefile.lean`, needs
  a `.github/` change.
- `run/` holds no symbolic link, outside `run/.lake` (which `run-boundary.sh` deletes before the
  build). This holds for a link that points into `examples/`, inside `run/` or anywhere else, and
  for `run/lean-toolchain`. A file that `run/` needs twice is copied, not linked.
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
  `run/lake-manifest.json` and `core/lake-manifest.json` are regular files; no symbolic link
  under `run/` outside `run/.lake`; `run/lean-toolchain` equals the root `lean-toolchain`;
  `defaultTargets` names every `lean_lib` and `lean_exe` of `run/` (`python3 -I` with `tomllib`,
  see below); the manifest allowlist (jq: `packagesDir` is `../core/.lake/packages`; the only
  non-git package is `«mitos-core»` at `../core`, field for field; the git packages equal core's
  in every field but `inherited`). Then it deletes `run/.lake`, moves `examples/` to a hold folder
  `.lake/run-boundary.XXXXXX`, sets the traps, saves a copy of the manifest in the hold folder,
  and runs `lake --dir run build`. After the build, the manifest must equal the saved copy
  (`cmp`; in CI this is the same as `git diff --exit-code run/lake-manifest.json`). An EXIT trap
  moves `examples/` back, and HUP, INT and TERM exit through it (`trap 'exit 129' HUP`,
  `trap 'exit 130' INT`, `trap 'exit 143' TERM`). The lines are in "`run-boundary.sh`, as
  designed".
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
  `run-project`, and not `plugins`: 9 jobs, and 31 mutations. With #690's `checks-eval` they are
  10 and 33; re-measure after the rebase.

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

### `run-boundary.sh`, as designed

The whole script, as the build PR adds it. It is the sketch's script (42 lines, 34 kept byte for
byte) with these changes: the header comment; the symbolic-link refusal; the toolchain tie; the
`defaultTargets` lines; the manifest allowlist compares each entry field for field, and its
message says so; the HUP, INT and TERM traps; the saved copy of the manifest and the check after
the build. These lines ran with a stub `lake` only (see Evidence so far).

```bash
#!/usr/bin/env bash
# usage: run-boundary.sh [<root>]
# run/ may require core and the git packages core pins, and nothing else, and it
# holds no symbolic link. defaultTargets names every library and executable of
# run/, and run/ builds from clean with examples/ moved aside, so no path,
# require or include_str that the build needs can reach a plugin. From clean,
# because Lake does not trace a file that include_str reads.
set -euo pipefail

[ $# -le 1 ] || { echo "usage: run-boundary.sh [<root>]" >&2; exit 2; }
root=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
cd "$root"
fail() { echo "::error::run-boundary.sh: $*" >&2; exit 1; }

left=$(find .lake -maxdepth 1 -name 'run-boundary.*' -print 2>/dev/null || true)
[ -z "$left" ] || fail "an earlier run left examples/ moved aside in $left; move it back, then run again"
for d in examples run; do
  [ -d "$d" ] && [ ! -L "$d" ] || fail "$d/ is missing or is a symlink"
done
[ ! -e run/lakefile.lean ] && [ ! -L run/lakefile.lean ] \
  || fail "run/lakefile.lean runs code when Lake loads it; run/ is configured by run/lakefile.toml only"
for f in run/lakefile.toml run/lake-manifest.json core/lake-manifest.json; do
  [ -f "$f" ] && [ ! -L "$f" ] || fail "$f is missing or is not a regular file"
done
link=$(find run -path run/.lake -prune -o -type l -print -quit) || fail "find could not read all of run/"
[ -z "$link" ] || fail "$(printf '%q' "$link") is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles once examples/ is moved aside"
cmp -s run/lean-toolchain lean-toolchain || fail "run/lean-toolchain differs from the root lean-toolchain"
why=$(python3 -I - run/lakefile.toml <<'PY'
import json, sys, tomllib

def refuse(why):
    print(why)
    sys.exit(1)

try:
    with open(sys.argv[1], "rb") as f:
        cfg = tomllib.load(f)
except (tomllib.TOMLDecodeError, UnicodeDecodeError) as err:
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
trap 'mv "$hold/examples" "$root/examples" && rm -rf "$hold"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
cp run/lake-manifest.json "$hold/lake-manifest.json"
status=0
lake --dir run build || status=$?
[ "$status" -eq 0 ] || fail "run/ does not build with examples/ moved aside (exit $status)"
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
6. No symbolic link under `run/`, outside `run/.lake` (B5, B22, B23, B24).
7. `run/lean-toolchain` equals the root one (B15).
8. `defaultTargets` names every `lean_lib` and `lean_exe` (B17 to B21).
9. The manifest allowlist (B2a, B3, B7, B10, B26, B27).
10. The build from clean with `examples/` moved aside (B2b, B4, B8, B9, B16, and the controls of
    B17 and B18).
11. The manifest after the build equals the saved copy (B25).

**The symbolic-link refusal** is these two lines, the sixth check:

```bash
link=$(find run -path run/.lake -prune -o -type l -print -quit) || fail "find could not read all of run/"
[ -z "$link" ] || fail "$(printf '%q' "$link") is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles once examples/ is moved aside"
```

- It prints one line, `::error::run-boundary.sh: run/Plug.lean is a symbolic link; run/ holds no
  symbolic link, because Lake follows a link out of run/ and skips a directory link that dangles
  once examples/ is moved aside`, with the first link `find` meets. `printf '%q'` keeps a name
  with a newline on one line. `-type l` matches every link, to a file or a directory, inside
  `run/` or outside it, and a dangling one. `find` does not follow links, so it lists the link
  itself. A `find` that cannot read a directory exits non-zero, and the script refuses with
  `find could not read all of run/`.
- It leaves out `run/.lake`, because the script deletes it before the build. `rm -rf run/.lake`
  takes no trailing slash, so a `run/.lake` that is itself a link is deleted, and its target is
  not.
- **Place**: after the regular-file checks, before the toolchain tie. It needs `run/` to be a
  directory and not a link, which the third check settles, so `find` walks the tree and not a
  link to one. It runs before the toolchain tie, so a `run/lean-toolchain` that links to the root
  file, which `cmp` would accept, is refused (B24). It runs before the `defaultTargets` check and
  the manifest allowlist, so a tree with a link gets this one message, whatever else it has. And
  it runs before anything is deleted or moved.
- **Why the build does not do it**: Lake follows a link to a module file, so a file link into
  `examples/` dangles once `examples/` is moved aside, and the build fails (B5's tree, with the
  refusal taken out, stops at the build in the stub run). But a library glob walks a directory
  with `readDir`, and an entry that is neither a directory nor a `.lean` file is skipped with no
  error. A dangling directory link is such an entry (B22). With `examples/` in place, the glob
  follows the link and builds the plugin; with it moved aside, the bare build exits 0.

**The manifest, field for field.** Lake loads a dependency's configuration from the file that the
manifest entry's `configFile` names, relative to the package's directory, and a `.lean` name is
loaded as Lean, which runs code. So a `«mitos-core»` entry with `configFile` set to
`../run/Evil.lean`, or a git entry such as mathlib's with `configFile` set to
`../../../../run/Evil.lean`, would run `run/Evil.lean` when Lake loads the workspace. That is
in-scope item 9 without a file named `run/lakefile.lean`. The sketch's allowlist compared only
`{type, name, dir}` and `{name, url, rev, subDir}`, and a jq run of it accepts both redirects on the
sketch's own `run/lake-manifest.json` against `core/lake-manifest.json` at 25ddbd4. The allowlist
above compares the whole `«mitos-core»` entry, and every field of each git entry but `inherited`
(it is `false` in core's manifest for mathlib and `true` in `run/`'s for every git package). It
accepts the sketch's manifest and refuses both redirects (jq, run). B26 and B27 pin it; B27's
control shows that `inherited` alone does not make a case red.

**The manifest after the build.** `lake build` writes the manifest only when there is none: a
`lake build` with a manifest resolves each require from it and refuses one that it does not list
(see "What Lake does, read in its source"). So with Lake v4.35.0 no tree reaches this check: B2b
and B16 are red because Lake refuses them. The check stays for a Lake that would resolve and
write instead, and B25 pins it: a wrapper around Lake appends a newline to the manifest after
the build.

### The `defaultTargets` check of `run-boundary.sh`

The boundary builds with a bare `lake --dir run build`. In Lake v4.35.0 that builds only the root
package's `defaultTargets`. With none, it builds nothing, warns and exits 0. So without this check
a `run/` PR could put a `srcDir = "../examples/acme"` or an `include_str` (in-scope items 6 and 8
of the boundary) in a target that the bare build does not reach, or empty `defaultTargets`. It
could then build that target from `run/test.sh` with `examples/` back in place. The check makes
the build with `examples/` moved aside reach every library and executable of `run/`. A symbolic
link (item 7) needs no target: the sixth check refuses it wherever it is under `run/`.

- **Rule.** `defaultTargets` in `run/lakefile.toml` is a non-empty list of strings, and it holds
  the `name` of every `[[lean_lib]]` and every `[[lean_exe]]`. In a TOML lakefile only these two
  kinds build Lean modules of `run/`, and a `run/lakefile.lean` is refused before this check. A
  name in `defaultTargets` that is no target is Lake's to refuse.
- **Place.** After the symbolic-link refusal and the toolchain tie, and before the manifest
  allowlist, so it runs before anything is deleted or moved.
- **Tool.** `python3 -I` with `tomllib`, which is in the standard library from Python 3.11. The
  ubuntu-24.04 image's `python3` is 3.12, the one `gate-tests` already runs with `python3 -I`.
  `-I` keeps the current directory, the script's directory and the `PYTHON*` variables out. So a
  `tomllib.py` that a PR puts at the root or in `run/` is not imported. A missing `python3`, or
  one without `tomllib`, prints nothing on stdout and exits non-zero, so the fallback message
  refuses it.

The lines are those of the script above, from `why=$(python3 -I - run/lakefile.toml <<'PY'` to
`) || fail "${why:-python3 3.11 or later could not check the targets of run/lakefile.toml}"`.
They are the 26 lines of round 2 byte for byte, but one: the `except` also catches
`UnicodeDecodeError`, so a lakefile that is not UTF-8 gets the "not TOML" message instead of the
fallback. Both refuse it.

Each refusal is one `::error::run-boundary.sh: <message>` line, through `fail`, then exit 1:
- No `defaultTargets`, an empty one, or one that is not a list of strings: `run/lakefile.toml has
  no defaultTargets, or an empty one, so lake --dir run build builds nothing; name every lean_lib
  and lean_exe of run/ in defaultTargets`.
- A target left out: `run/lakefile.toml leaves ["Sneak"] out of defaultTargets, so the build with
  examples/ moved aside does not reach them; name every lean_lib and lean_exe of run/ in
  defaultTargets`. The array is every left-out name, sorted by code point, as JSON.
- `run/lakefile.toml has a lean_lib that is not a [[lean_lib]] table with a string name`, and the
  same for `lean_exe`.
- `run/lakefile.toml is not TOML that tomllib reads (<tomllib's message>)`, and for a file that
  is not UTF-8, the same with Python's message, such as `('utf-8' codec can't decode byte 0xff in
  position 11: invalid start byte)`. Lake cannot load such a file either, so it has no case.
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

**The cases** are B17 to B21 of the test below, with its helpers `sneak`, `aside` and `reads`.
Their 31 non-blank lines are those of round 2 byte for byte, in the same order. The controls:
- B17 and B18: the left-out target builds with `examples/` in place, so it is a real target that
  reads `examples/`. `aside` exits 0, so the bare build does not reach it, and only the check
  stops the case. Listed in `defaultTargets`, the same tree is red with "does not build".
- B19 and B20: `mitos-run` builds with `examples/` in place. `aside` exits 0: with no
  `defaultTargets` the bare build builds nothing, though `run/Main.lean` reads `examples/`. B8 is
  the same `run/Main.lean` with `defaultTargets = ["mitos-run"]`, and it is red with "does not
  build". If Lake v4.35.0 refuses the bare build in B19 or B20 instead of exiting 0, the case
  records Lake's message in its `ok` line in place of `aside`, and the check still makes it red.
- B21 has no tree to build.

### `run-boundary.test.sh`, as designed

The whole test, as the build PR adds it. It runs real Lake on small trees in a temporary folder.
It is the sketch's test (95 lines, 88 kept byte for byte) with these changes: `relist` must
succeed, and takes the case; the comment of `builds` says what it shows; the new helper
`refuses`; B2a and B3 pass their case to `relist`; B2b names Lake's message and gets its control;
B4 and B5 name their library in `defaultTargets` with one `sed` line each; B5 expects the
symbolic-link refusal; B7 and B10 get their `builds` control; and B15 to B27 are new. These lines
ran with a stub `lake` only (see Evidence so far).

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
check 1 "B2a a require of acme that the manifest lists is red" "may list only «mitos-core» at ../core"
fresh; require acme ../examples/acme; refuses B2b "dependency 'acme' not in manifest"
check 1 "B2b a require of acme that the manifest leaves out is red, because Lake refuses it" "dependency 'acme' not in manifest"
fresh; require x ../eval/x; relist B3; check 1 "B3 a package that requires acme is red" "may list only «mitos-core» at ../core"
fresh; printf '\n[[lean_lib]]\nname = "Plugins"\nsrcDir = "../examples/acme"\nroots = ["Plugins.P"]\n' >> "$t/run/lakefile.toml"
sed -i 's/^defaultTargets = .*/defaultTargets = ["mitos-run", "Plugins"]/' "$t/run/lakefile.toml"
printf 'import Core\nimport Plugins.P\n\ndef main : IO UInt32 := return 0\n' > "$t/run/Main.lean"
builds B4
check 1 "B4 a srcDir in examples/ is red" "does not build"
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
check 1 "B16 a git require that the manifest leaves out is red, because Lake refuses it" "dependency 'evil' not in manifest"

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
fresh; (PATH="$work/shim:$PATH"; check 1 "B25 a build that changes run/lake-manifest.json is red" "the build changed run/lake-manifest.json")
fresh; manifest '(.packages[] | select(.type == "path") | .configFile) = "../run/Evil.lean"'
check 1 "B26 a «mitos-core» entry that names another configFile is red" "each entry field for field as Lake writes it"
dep='{type: "git", name: "dep", url: "https://example.invalid/dep", rev: "0000000000000000000000000000000000000000", subDir: null, scope: "", manifestFile: "lake-manifest.json", inputRev: "main", configFile: "lakefile.toml"}'
fresh; jq ".packages += [$dep + {inherited: false}]" "$b/core/lake-manifest.json" > "$t/core/lake-manifest.json"
manifest ".packages += [$dep + {inherited: true}]"
check 0 "B27 control: a git package that both manifests list passes, whatever its inherited field"
fresh; jq ".packages += [$dep + {inherited: false}]" "$b/core/lake-manifest.json" > "$t/core/lake-manifest.json"
manifest ".packages += [$dep + {inherited: true, configFile: \"../../../../run/Evil.lean\"}]"
check 1 "B27 a git package whose configFile differs from core's is red" "each entry field for field as Lake writes it"
echo "run-boundary: done"
```

**The case table.** For each case: what its tree has, the check that stops it (numbered as in
"`run-boundary.sh`, as designed"), the text it expects, and its control. A control shows that the
case is red for its stated reason. Every tree that declares a `[[lean_lib]]` or `[[lean_exe]]`
names it in `defaultTargets`, except B17 to B21, which are about `defaultTargets`.

| Case | Tree | Stopped by | Expected text | Control |
|---|---|---|---|---|
| B1 | the honest tree | none, exit 0 | the manifest is unchanged after | it is the green tree; it is the control of B25 and B26 |
| B2a | a require of acme, relisted | 9, allowlist | `may list only «mitos-core» at ../core` | `relist` builds with `examples/` in place |
| B2b | a require of acme, the manifest as committed | 10, Lake refuses | `dependency 'acme' not in manifest` | `refuses`: Lake refuses it with `examples/` in place too |
| B3 | a require of `eval/x`, which requires acme, relisted | 9, allowlist | `may list only «mitos-core» at ../core` | `relist` builds |
| B4 | a `lean_lib` with `srcDir = "../examples/acme"`, listed | 10, the build | `does not build` | `builds` |
| B5 | `run/Plug.lean` links to a plugin, the `lean_lib` `Plug` listed | 6, links | `run/Plug.lean is a symbolic link; run/ holds no symbolic link` | `builds`: the link is a way in |
| B6 | a `run/lakefile.lean` | 4, `lakefile.lean` | `run/lakefile.lean runs code` | none: Lake would load the `.lean` file, which holds TOML text, so the tree does not load; the text is that check's own |
| B7 | a git manifest entry core does not pin | 9, allowlist | `the git packages core/lake-manifest.json pins` | `builds`: Lake ignores an entry no require names |
| B8 | `include_str` of a plugin in `run/Main.lean` | 10, the build | `does not build` | `builds` |
| B9 | `run/Main.lean` has a type error | 10, the build | `does not build` | none: the tree is meant not to build |
| B10 | the manifest's `packagesDir` in `examples/` | 9, allowlist | `packagesDir ../core/.lake/packages` | `builds`: Lake warns and goes on |
| B11 | a leftover hold folder | 2 | `an earlier run left examples/ moved aside`, and nothing moves | none: no tree to build |
| B12 | no `run/lake-manifest.json` | 5 | `run/lake-manifest.json is missing` | none: no tree to build |
| B13 | `run/` is a link | 3 | `run/ is missing or is a symlink` | none: no tree to build |
| B14 | an extra argument | 1 | exit 2 | none: no tree to build |
| B15 | `run/lean-toolchain` has one more newline | 7, the tie | `run/lean-toolchain differs from the root lean-toolchain` | `builds` |
| B16 | a git require of a local repository, the manifest as committed | 10, Lake refuses | `dependency 'evil' not in manifest` | `refuses` |
| B17 | a `lean_lib` that `defaultTargets` leaves out | 8 | `leaves ["Sneak"] out of defaultTargets` | it builds by name; `aside`; listed, it is red at 10 with `does not build` |
| B18 | a `lean_exe` that `defaultTargets` leaves out | 8 | `leaves ["sneak"] out of defaultTargets` | the same as B17 |
| B19 | no `defaultTargets` | 8 | `has no defaultTargets, or an empty one` | `reads`; `aside` |
| B20 | `defaultTargets = []` | 8 | `has no defaultTargets, or an empty one` | `reads`; `aside` |
| B21 | `lean_lib` is a string | 8 | `has a lean_lib that is not a [[lean_lib]] table with a string name` | none: no tree to build |
| B22 | `run/Extra/Plug` links to `examples/acme/Plugins`, under the glob `Extra.+` of the listed `lean_lib` `Extra` | 6, links | `run/Extra/Plug is a symbolic link; run/ holds no symbolic link` | `builds`, and `Extra/Plug/P.olean` exists, so the glob reached the plugin; `aside`: the link dangles and the bare build exits 0 |
| B23 | `run/Alias.lean` links to `Main.lean` | 6, links | `run/Alias.lean is a symbolic link; run/ holds no symbolic link` | `aside` |
| B24 | `run/lean-toolchain` links to the root one | 6, links | `run/lean-toolchain is a symbolic link; run/ holds no symbolic link` | `cmp` equal, so the tie alone accepts it; `aside` |
| B25 | the honest tree, built through a wrapper that appends to the manifest | 11 | `the build changed run/lake-manifest.json` | B1: the same tree with plain Lake passes |
| B26 | the `«mitos-core»` entry's `configFile` is `../run/Evil.lean` | 9, allowlist | `each entry field for field as Lake writes it` | B1: the entry as Lake writes it passes |
| B27 | a git entry in both manifests, `run/`'s with another `configFile` | 9, allowlist | `each entry field for field as Lake writes it` | in the case: the same entry with core's fields passes, exit 0 |

**What Lake does, read in its source.** These are read in the source of the installed
`leanprover/lean4:v4.35.0` toolchain, not run. Paths are under `src/lean/lake/Lake/`, except
`Lean/` and `Init/`, which are under `src/lean/`. The stub `lake` of the evidence models them, and
the builder's run with real Lake checks them through the controls above.
- A bare `lake build` with no default targets warns and exits 0, and exits 1 only with `--wfail`
  (`CLI/Main.lean:969-974`).
- With a manifest, `lake build` resolves each require from it and refuses one it does not list,
  with ``dependency '<name>' not in manifest; use `lake update <name>` to add it``
  (`Load/Workspace.lean:66-67`, `Load/Resolve.lean:611-625`). Only `lake update`, or a build with
  no manifest, writes the manifest (`Load/Resolve.lean:551-558`, the one caller of
  `writeManifest`). An entry that no require names is not materialized.
- A manifest whose `packagesDir` differs from the lakefile's gets a warning, `manifest out of
  date: packages directory changed`, and the build goes on (`Load/Resolve.lean:593-598`).
- A dependency's configuration is the file that its manifest entry's `configFile` names,
  relative to its directory, and a `.lean` name is loaded as Lean (`Load/Materialize.lean:149-150`,
  `Load/Resolve.lean:33-47`, `Load/Package.lean:93-107`). With both `lakefile.lean` and
  `lakefile.toml`, Lake loads the `.lean` one (`Load/Package.lean:112-115`).
- A glob such as `Extra.+` walks its directory with `readDir`, follows an entry that `isDir`
  reports, and skips one that is neither a directory nor a `.lean` file. `isDir` follows links
  and is false for a dangling one (`Config/Glob.lean:53-59`, `Lean/Util/Path.lean:33-40`,
  `Init/System/IO.lean:1162-1165`).
- A module's `.olean` is under `.lake/build/lib/lean/`, by its name (`Config/Defaults.lean:38-41`,
  `Config/Module.lean:96-102`).
- Lake reads a `lakefile.toml` with `IO.FS.readFile`, which throws on a file that is not UTF-8
  (`Load/Toml.lean:483-484`, `Init/System/IO.lean:1229-1233`).
- Lake reads `lean-toolchain` in `updateToolchain`, which runs only on the path that writes the
  manifest (`Load/Resolve.lean:369-376`, `:472-486`), and in `lake init`. So with the manifest in
  place, Lake's build does not read B15's extra newline.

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
7. Any symbolic link under `run/`, outside `run/.lake` (which the script deletes before the
   build), and `run/` itself as a symlink. A link into `examples/` is a way in, and a directory
   link under a glob of a listed library dangles once `examples/` is moved aside, which Lake skips
   with no error, so the build alone would not stop it. A link inside `run/` or anywhere else is
   refused too (B5, B13, B22 to B24).
8. An elaboration-time read of a file under `examples/` that the build needs, so that the build
   fails when the file is missing: `include_str`, or a read whose error is not caught. Also when
   an earlier build left outputs in `run/.lake` (B8, and the controls of B17 and B18).
9. `run/lakefile.lean`, which runs code when Lake loads it, and a manifest entry whose
   `configFile` names another file, which Lake loads as that package's configuration (B6, B26,
   B27).
10. A missing manifest, and a leftover hold folder from a killed run (red, and nothing moves).
11. A lakefile that requires more than the manifest lists. Lake refuses it (B2b, B16), and the
    manifest is checked after the build too (B25).
12. A `run/lean-toolchain` that differs from the root's.
13. A `lean_lib` or `lean_exe` of `run/` that `defaultTargets` leaves out, and a missing or empty
    `defaultTargets`. The bare build with `examples/` moved aside would not reach that target, so
    items 6 and 8 would pass for it (B17 to B21).

Out of scope:
- Plugin or model source copied into `run/` as plain files. The verifier of the `run/` PR reads
  it.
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
  `examples/` sits during the build. Closing it needs a sandboxed build, which this row does not
  take (see Plan lines, "Not taken").
- A library of `run/` whose `srcDir` and globs walk the hold folder. The folder's name is random,
  so no `include_str` names a file in it, and no module of `run/` imports one of its modules by
  name. The verifier of the `run/` PR reads `run/lakefile.toml`, where a `srcDir` outside `run/`
  is plain to see. Closing it needs a build in a tree that holds no plugin bytes, or a sandboxed
  build, which this row does not take.
- What the runner reads or runs at run time. The plan routes every plugin run through
  `mitos-gate extract`, which checks the record.
- `core/`, whose changes need `spec-approved`, and the CI steps, which the owner merges.

### Checks the row adds, and where they run

| Check | Command | Job |
|---|---|---|
| The records name their plugin and `Models.<P>.model`, and match `Plugins/` | `accept-plugins.sh --list` | `plugins` |
| One record is accepted with `--paranoid`, and its record is what the gate writes | `accept-plugins.sh --record "$PLUGIN"` | `accept (P)` |
| `run/` depends on core only, holds no symbolic link, keeps the root toolchain, names every target in `defaultTargets`, and builds with `examples/` moved aside without changing its manifest | `run-boundary.sh` | `run-project` |
| The boundary refuses each way out, and each control holds | `run-boundary.test.sh` | `run-project` |
| `run/` builds and its test passes | `run/test.sh` | `run-project` |
| `prove` fails unless `accept` and `run-project` succeeded | prove's last step | `prove` |

## Commit order

Each commit is green on its own.

1. `accept-plugins.sh` reads the records. `--list` and `[<plugin>]` are added, with the C-locale
   sort. Its test gets A1 to A23, with A10's `PLUGINS` guard; A10's workflow lines stay as on
   `main` and change in commit 3. `checks` still calls `--record`, which still accepts every
   record.
2. The `run/` package, and `run-boundary.sh` and its test as designed above (B1 to B27 with their
   controls: the symbolic-link refusal, the toolchain tie, the `defaultTargets` check, the
   allowlist field for field, the manifest check after the build, the signal traps), the hash
   list in all 6 blocks and in
   LandPins, and `bump-lean.sh`'s one list with its test. The key changes here, together with the
   files it hashes, so `cache-key.test.sh` stays green. CI does not run the boundary yet.
3. The setup action's restore mode and the three jobs, prove's needs and funnel step, the accept
   step out of `checks`, `cache-key.test.sh` at 7, A10's workflow lines, the pins in
   `cheat-shard.test.sh`, `gate-tests.test.py` (49 status pairs) and `lake-no-cache-check.py`
   (the two jobs, 9 in all and 31 mutations, or 10 and 33 with #690's `checks-eval`, and the one
   `LAKE_STEP_RE` line, which names `accept-plugins.sh` only with `--record` or `--no-record`).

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
  That test was the sketch's, with 14 cases; the designed test has B1 to B27 (28 cases) and runs
  more builds, so its time is not measured.
- `prove` waits for the slowest of its needs, and the new jobs end before `checks`. So the time
  to `gate` does not grow.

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
- Text runs for round 3, with no Lean and no real Lake. `run-boundary.sh` and
  `run-boundary.test.sh` were cut byte for byte from this file's two code blocks and run with a
  stub `lake`: a small Python model of Lake v4.35.0 for what the cases need, each rule taken from
  "What Lake does, read in its source" (requires against the manifest, the path and `configFile`
  of a manifest entry, `defaultTargets` and the no-target warning, globs that follow a directory
  link and skip a dangling one, module files, `include_str`, imports of local modules, B9's type
  error, `.olean` files). The whole test printed its 31 `ok` lines and `run-boundary: done`, and
  exited 0. Each case then ran on its own (29 runs: the 28 cases, B17's and B18's controls in
  their case's run, and B27's control as a run of its own): 29 green. With one check taken out
  of the script, the cases that pin it go red and the rest stay green: without the
  `defaultTargets` lines, B17 to B21 (24 green); without the symbolic-link refusal, B5, B22, B23
  and B24 (25 green; B5 then stops at the build); without the manifest check after the build,
  B25 (28 green); with the sketch's allowlist in place of the new one, B26 and B27 (27 green);
  without the toolchain tie, B15 (28 green). The `defaultTargets` lines ran as written, with `python3 -I` (Python 3.13), on the lakefile of each of the 21
  checks that reach them (B1, B2a, B2b, B3, B4, B7, B8, B9, B10, B16, B17 and B18 with their
  controls, B19, B20, B21, B25, B26, and B27 with its control): exit 0 on 16, and the 5 refusals
  of B17 to B21 with the messages above. On a lakefile that is not UTF-8 they print the "not
  TOML" message (round 2's lines printed a traceback, and the fallback refused); a `tomllib.py`
  at the root and in `run/` is not imported; with no `python3` on `PATH` the fallback refuses.
  shellcheck 0.11.0 is clean on both files. The allowlist above accepts the sketch's
  `run/lake-manifest.json` against `core/lake-manifest.json` at 25ddbd4, and refuses it with the
  `«mitos-core»` entry's `configFile` set to `../run/Evil.lean`, or mathlib's set to
  `../../../../run/Evil.lean`; the sketch's allowlist accepts all three.
  `gate/lake-no-cache-check.py` and its `LAKE_STEP_RE` line are unchanged since round 2, so its
  text run was not repeated.
- Red-path evidence without a red push: CI run 46169501210 at fc77263 (2026-11-28) shows one
  failed matrix leg (`gate-tests (0)`) making the needs result `failure`, then `prove` failure,
  then `gate` failure. The funnel step's logic is covered by the 49 local status pairs. If the
  owner wants a red run, one draft push is enough (`.coderabbit.yaml` has `drafts: false`, so a
  draft gets no bot review): one changed byte in `ToyRequire.json` and a `run/` that requires
  `examples/acme`.
- Since 2070951, `main` (25ddbd4) changed only `tasks/510-*` and `ops/runs/`. So the sketch still
  applies. The builder must still: take `run-boundary.sh` and `run-boundary.test.sh` as designed
  above, and run the test with real Lake; write the other grafts (A23, the A10 guard, the 49
  pairs, the `LAKE_STEP_RE` line); rebase after #696 and redo the `cheat-shard.test.sh` pin; and,
  if #690 lands first, take its layout and re-measure the YAML budget.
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

- **What ran, and what did not.** `run-boundary.test.sh` ran against `run-boundary.sh`, both cut
  from this file, but only with a stub `lake`, a small model of Lake (see Evidence so far). No
  real Lake and no Lean ran in round 3. jq, `python3 -I` and shellcheck ran on the lines as
  written. No signal reached the traps, and no case makes `find` fail. The claims in "What Lake
  does, read in its source" were read in Lake's source, not run.
- **What still needs real Lake.** The whole test, with Lake v4.35.0. Its controls check the Lake
  claims it rests on: Lake refuses B2b and B16 with `not in manifest` while `examples/` is in
  place; `relist` builds B2a and B3; B4, B5, B7, B8, B10, B15 and B22 build with `examples/` in
  place; B22's glob builds `Extra.Plug.P` through the link, and its bare build exits 0 once the
  link dangles; `Sneak` and `sneak` build by name, and `reads` builds `mitos-run` (B17 to B20);
  the bare builds of `aside` exit 0 (B17 to B20, B22 to B24); and B27's control passes. A
  control that fails is a deviation from this design, which the builder reports; the builder
  does not change the case to make it pass.
- **Calls of round 3** (the PR owner's, not owner rulings). The root's decision on #708 set the
  symbolic-link refusal and the narrower item 8. Beyond it: the manifest allowlist compares each
  entry field for field, because a `configFile` in the manifest gets past item 9 (see "The
  manifest, field for field"); B2b and B16 name Lake's message, because Lake's source shows it
  refuses them; B25 wraps Lake, because no tree reaches the manifest check after the build with
  Lake v4.35.0; B23 and B24 cover a link inside `run/` and one out of it; and two out-of-scope
  lines name the hold folder, where the plugin bytes are during the build.
