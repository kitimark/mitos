# tasks/P3-003-sandbox.md

The goal, fixtures and probe table below specify the full issue. The policies, the author wrapper
and the configuration and refusal fixtures came first (#795, the [implementation record](#defensive-configuration-implementation)).
Part 2 of `gate/sandbox-test.sh` then added the enforcement probes of the table with their 25
removal variants, the Lean probe builds and the end-to-end accept (the [enforcement probes](#enforcement-probes),
#664). The CI run of that part is what completes the issue: its `note`, `skip` and peak lines go
into that section. The enforcement probes and the launch checks of part 1 have since moved to
`Suite.SandboxProbes` of `lake test` (`gate-test/MitosGateTest/Suite/SandboxProbes.lean`, the
sandbox-in-Lean design's PR2), with their names and verdicts. The design's PR3 (#1010) replaced the
printer (`mitos-gate sandbox argv`) and the author wrapper with `mitos-gate sandbox author`
(`gate/MitosGate/SandboxCli.lean`), moved the wrapper's checks, the five tool refusals and the
end-to-end accept to `Suite.SandboxAuthor`, and deleted the script and the wrapper (contract
item 7, [The author entry](#the-contract-later-rows-rely-on)). The design's PR4 (#1011) moved the
launch into Lean: `Sandbox.spawn` refuses a root caller, a missing tool, an empty command and a NUL
before anything starts, and always hands the command `/dev/null` and two new pipes as descriptors
0 to 2. So the front step's root and descriptor checks went, and 7 lines of bash stay, to close
every descriptor above 2 and start `unshare` with an empty environment (contract items 3 and 4).
`Worker.launch` (P3-005), which starts the vector itself to feed the worker's standard input,
runs the same refusals (`Sandbox.refusals`), so `extract` refuses a root caller too (#1071 item 2
moves it onto `Sandbox.spawn`).

phase: 3
goal: `Sandbox.argv` gives the one command that runs a program under the author or worker policy of gate/MitosGate/Sandbox.lean, and `Sandbox.spawn` starts it with `/dev/null` and two new pipes as descriptors 0 to 2 and no variable of the caller; `lake exe mitos-gate sandbox author` runs accept under the author policy; and the SandboxArgv, SandboxProbes and SandboxAuthor suites of `lake test` pass in CI, where each probe is stopped under its policy and gets through with its mechanism removed
statement: none in the lock (tooling task). The gate theorems Sandbox.AuthorPaths.make_scratch_apart and, since #1011, Sandbox.argv_eq, launchPrefix_head, launchPrefix_last, nested_limits_le, euidOf_kernel, preflight_eq_nil_iff, root_mem_preflight and spawnArgs_env, with standard axioms only (the module's axiom scan); Sandbox.render_splits went with the printer (#1010). SandboxCli.acceptOptions_eq_ok, prefixOf_line and prefixOf_eq_ok state the author entry's parse
touches: gate/MitosGate/Sandbox.lean (new); gate/MitosGate/SandboxCli.lean (new, #1010); the `sandbox` case of gate/Main.lean with its import line and its usage lines; the author wrapper and the probe script under gate/ (new, then deleted by #1010); the SandboxArgv, SandboxProbes and SandboxAuthor suites (gate-test/MitosGateTest/Suite/, their entries in gate-test/MitosGateTest/Registry.lean, gate-test/fixtures/sandbox/); the file names of one `#guard` in gate/MitosGate/Workflow/CiSelect.lean (#1010); `readOne` in gate/MitosGate/BuiltScan.lean, which starts gate 2's reader through `Sandbox.spawn`, and its case in gate-test/MitosGateTest/Suite/BuiltCheck.lean (#1011); `Status` and `launch` in gate/MitosGate/Worker.lean, which refuse what `Sandbox.spawn` refuses, and the root case in gate-test/MitosGateTest/Suite/Extract.lean (#1011); this file; docs/process.md (the `lake test` row, the `gate/*-test.sh` row in #1010, and the Local setup line on a normal user in #1011); the reuse line and item 8 of tasks/461-built-plugin-check.md (#1011); ops/runs/<UTC date>/P3-003-<role>-<attempt>.json
must_not_touch: gate/MitosGate/Accept.lean, gate/MitosGate/CheatsRun.lean, gate/MitosGate/Watch/, the other cases of gate/Main.lean, .github/, eval/cheats/, core/, examples/, statements.lock, models.lock, plan/, docs/ (except the `lake test` row of docs/process.md, its `gate/*-test.sh` row in #1010 and its Local setup line in #1011), .claude/, CLAUDE.md, the root lean-toolchain, lakefile.toml and lake-manifest.json
checks: lake build (mitos-gate: the modules' #guard cases, their theorems and Sandbox's axiom scan); lake exe mitos-gate imports; `lake test -- --suite SandboxArgv --suite SandboxProbes --suite SandboxAuthor --suite BuiltCheck` as a normal user, and the lean-tests lane in CI; since #1011, the 15 cheat cases with a `built=` line (`lake exe mitos-gate cheats <case>...`), whose gate 2 starts its reader through `Sandbox.spawn`; the run-log check. No core, lock or cheat change, so lake check, lock --check and the cheat corpus run in CI as always
budget: 10 iterations · 4h wall · 1.5M tokens (design estimate for the full boundary suite: each gate-tests round is about 10 minutes from push to result)
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-003 in `plan/phase-3.md:237`, issue #664. Class B: it touches `gate/`, so the owner
  merges it. Wave W2: it starts after this plan's merge (#616) and the Phase 2 review (#702). Its
  Paths row is `:337`. The author rule is `:157-162`. Exit criterion 4 is `:37-43`, and its sandbox sentence is
  `:41-43`.
- P3-005 (the worker), P3-006 (gate 7) and the author rows P3-013 to P3-015 run inside what this
  row states. No plugin runs in this row.
- The design came from two independent candidates and a blind judge. The base is candidate 1:
  the policies are printed on the pinned `bwrap` (`timeout`, then `bwrap` for the view, the
  network, the pid namespace and the environment, then `prlimit` inside the view, then the
  command). Candidate 2 kept the plan's `unshare` and printed a shell script that builds the view
  itself; the judge found four holes in it, each a kernel detail that `bwrap` already handles. The
  root's synthesis added grafts from candidate 2 and changes that neither candidate had. This file
  is the merged design. Where the synthesis and the base differ, the synthesis wins. Later rounds
  put a front step at the very front and one more pid namespace (`unshare`) before `timeout`
  (contract item 4).
- The mechanism changes the plan's row text ("on `namespaced` (`unshare`) and `prlimit`"). That is
  the owner's call (plan line 1 below). If he keeps `unshare` without `bwrap`, the fallback is
  candidate 2 with its four holes fixed first. `namespaced` stays in
  `gate/MitosGate/CheatsRun.lean`, unchanged.
- When the build may start: after the Phase 2 review (#702) and after the owner's word on plan
  line 1. The build PR is the owner's merge (`gate/`). It is trust-critical, so it gets two
  verifiers.

## Design
depth: build. In the base sketch, `Sandbox.lean` built with its `#guard` cases, both theorems and
the axiom scan, and the `mitos-gate` binary built with the new case. The cli ran on 22 cases. The
probe payloads ran unconfined and under stand-ins. The grafts below are not in the sketch.
The planned full boundary suite and end-to-end accept need a host with working nested namespaces.
The configuration and refusal subset runs locally and in CI.

revisit_when: re-check after P3-005 merges (the worker protocol: pipes, the per-file `--seconds`,
the stdout cap) and after P3-006 merges (gate 7 starts the worker's `bwrap` inside the author
policy). Re-check the limit numbers after the first CI run of `sandbox-test.sh`, after the first
author run of P3-013, and after P3-M1 (#919) merges, because the `.olean` maps of Mathlib count
toward the address space.

modules: one topic per file. Line counts are the sketch's, before the grafts.
- `gate/MitosGate/Sandbox.lean`: the two policies as data, `argv`, and since #1011 the launch
  (`preflight`, `spawnArgs`, `spawn`, in place of `checkedArgv`); the printer and `sandbox argv`
  until #1010. About 390 lines. Layout of `gate/MitosGate/CheatsRun.lean`: definitions with their `#guard`
  cases beside them, the axiom scan at the end.
- `gate/Main.lean`: the import, the usage lines and one case. +8 lines.
- The author wrapper (about 60 lines of bash) and the probe script (about 410 at #988): replaced
  in #1010 by `gate/MitosGate/SandboxCli.lean`, the author's only way to run `accept`
  (`mitos-gate sandbox author`, contract item 7), and by the suites `SandboxArgv`,
  `SandboxProbes` and `SandboxAuthor` of `lake test` (see Enforcement probes).
- `gate-test/fixtures/sandbox/Launch.lean` (#1011): runs `Sandbox.spawn` in a process of its own,
  through `lean --run`, so that `Suite.SandboxProbes` can set the caller's descriptors 0 to 2, a
  root user or a hidden tool around it.
- `gate/MitosGate/BuiltScan.lean` (#461): since #1011 `readOne` starts gate 2's reader through
  `Sandbox.spawn`, and a refusal is a reader that did not start.

types:
- `structure AbsPath where private mk :: parts : List String` (no `""`, `"."` or `".."` part)
- `AbsPath.parse : String → Except String AbsPath`; `AbsPath.path : AbsPath → String`
- `AbsPath.within`, `AbsPath.overlaps : AbsPath → AbsPath → Bool`
- `inductive Access | read | readIfThere | write`
- `structure Bind where path : AbsPath; access : Access`
- `inductive Nesting | sandboxes | refused`
- `structure Limits where seconds processes memory fileBytes : Nat`
- `structure Policy where private mk :: binds : List Bind; dirs : List AbsPath; env : List (String × String); cwd : Option AbsPath; limits : Limits; nesting : Nesting`
- `structure AuthorPaths where private mk :: repo toolchain workspace scratch : AbsPath`
- `AuthorPaths.make : AbsPath → AbsPath → AbsPath → AbsPath → Except String AuthorPaths`.
  It refuses `/` as repo or toolchain, a path under `/proc` or `/dev`, a control character or a
  `:` in a path, a scratch directory that overlaps another bind or lies inside the repo (such as
  `<repo>/gate` or `<repo>/.git`, which no bind covers), and a workspace outside the repo.
- `AuthorPaths.fixedBinds`: the author's read set, as data. The system paths; `/etc`; the
  toolchain prefix; `<repo>/core/Mitos`; `<repo>/lean-toolchain`; the root and core
  `lake-manifest.json` and `<repo>/core/.lake/packages` (P3-M1, #919); the gate binary
  `<repo>/.lake/build/bin/mitos-gate` (derived from the repo, so the author entry takes no option for it); the
  workspace, read-only; `<workspace>/accepted`, writable. Not the whole checkout, and not `.git`.
  `accept` reads no more: the root `lean-toolchain`, `core/Mitos` (`coreFiles`), the two
  manifests, the packages that gate 1 loads and the judging directory mounts, and the workspace
  (`mitosRoot` is `.`). Candidate 2 ran gates 0 and 1 with that set.
- `author : AuthorPaths → Policy`; `worker : AbsPath → Policy`
- `Policy.tighten : Policy → Nat → Except String Policy` (lowers `seconds` only)
- `argv : Policy → String → Array String → Array String`; since #1011 it is
  `launchPrefix p ++ cmd :: args`, with `launchPrefix : Policy → List String` and
  `closer : String`, the 7 bash lines of contract item 4
- `tools : List String`; and since #1011, in place of
  `checkedArgv : Policy → String → Array String → IO (Array String)` (#1010, which replaced the
  printer's `render : Array String → String` and `cli : List String → String → IO UInt32`):
  - `inductive Refusal | tool (path : String) | emptyCommand | nul | root | unknownUser`, with
    `Refusal.message` and `Refusal.describe : List Refusal → String` (the messages joined by `; `)
  - `euidOf : String → Option Nat`, the effective user id in a `/proc/self/status` text (moved
    from `SandboxCli`)
  - `preflight : Option Nat → (String → Bool) → String → Array String → List Refusal`, every
    reason not to start, from the effective user id, which paths are regular files, the command
    and the whole vector
  - `abbrev Stdio : IO.Process.StdioConfig` (`/dev/null`, a pipe, a pipe) and
    `spawnArgs : Array String → IO.Process.SpawnArgs`
  - `spawn : Policy → String → Array String → IO (Except (List Refusal) (IO.Process.Child Stdio))`

statements:
- Until #1010, `theorem render_splits (h : ∀ x ∈ xs.toList, '\x00' ∉ x.toList) : (render xs).toList.splitOn '\x00' = xs.toList.map String.toList ++ [[]]`:
  a printed command read back into exactly its arguments when none held a NUL. It went with the
  printer; the vector now stays in memory, and `Sandbox.spawn` refuses a NUL (`checkedArgv`
  until #1011).
- `theorem AuthorPaths.make_scratch_apart (h : make repo toolchain workspace scratch = .ok p) : p.scratch = scratch ∧ ∀ b ∈ p.fixedBinds, b.path.overlaps p.scratch = false`.
  An accepted scratch directory overlaps no other bind, so no write bind can shadow a read-only
  one.
- Since #1011, the launch's (the design's table, `DESIGN.md` §5):
  - `argv_eq : (argv p cmd args).toList = launchPrefix p ++ cmd :: args.toList`,
    `launchPrefix_last : (launchPrefix p).getLast? = some "--"` and
    `launchPrefix_head : (launchPrefix p).take 6 = ["/bin/bash", "-p", "-c", closer, "sandbox", "/usr/bin/unshare"]`:
    the command and its arguments come after the last `--`, so they add no option to a tool.
  - `nested_limits_le`: for every argument, the worker's and the reader's limits are at or
    below the author's (contract item 9; a `#guard` until #1011).
  - `euidOf_kernel`: on a text whose first `Uid:` line is the kernel's
    `Uid:\t<r>\t<e>\t<s>\t<f>`, `euidOf` gives `some e`.
  - `preflight_eq_nil_iff`: `preflight` finds nothing exactly when every tool is a regular
    file, the command is not empty, no element of the vector holds a NUL and the effective user
    id is known and not 0; `root_mem_preflight`: `.root` is among the reasons exactly when the id
    is 0.
  - `spawnArgs_env`: `inheritEnv = false`, `env = #[]`, the descriptors are `Stdio` and
    `setsid = false`. A `#guard` pins `cmd` and `args`, the vector's first element and the rest:
    with `args` shifted by one, `bash` starts without `-p`, which no probe sees under the empty
    environment.
  - Not added: the design's one `rfl` equation for each case of `Bind.args`. The goldens of
    `Suite.SandboxArgv` pin every bind's flags.
- Planned cases (see Build notes for their implemented locations): the two goldens, byte for byte; the scratch and workspace refusals (`/w`,
  `/w/mitos`, `/w/mitos/examples`, `/w/mitos/gate`, `accepted/x`, `/t`, `/t/lean/tmp`,
  `/usr/local/s`, `/`, a workspace outside the repository); the new refusals (`/` as repo or
  toolchain, a path under `/proc` or `/dev`, a control character, a toolchain `/t/le:an`); parse
  refusals (relative, trailing `/`, `..`, `//`) and round trips; `within`; `tighten` (3 ok, 301
  and 0 refused, 540 ok for the author); the `render` bytes; the flag parser (a repeated flag
  refused, the command's own flags kept after `--`).

reuse: `ciLine` (`gate/MitosGate/Util.lean`); `IO.FS.realPath`; the pinned bubblewrap that
`.github/scripts/install-bubblewrap.sh` installs in every CI job (the Ubuntu `.deb`
0.9.0-1ubuntu0.3, so `/usr/bin/bwrap`), with the AppArmor sysctl (`.github/workflows/ci.yml:497-501`
at 4675634); util-linux `unshare` and `prlimit` and GNU `timeout` from the runner image; the
flags of `namespaced` (`gate/MitosGate/CheatsRun.lean:93-95`) for the outer step; the gate-tests
runner; `examples/acme` and ToyRequire for the end-to-end probe; the axiom scan of
`gate/MitosGate/CheatsRun.lean`.

library: `gate/` allows Init, Std, Batteries, Mathlib, Lean and MitosGate since #909
  (`Imports.Layer.gate.allowed` in `gate/MitosGate/Imports.lean`; the gate links Mathlib, ruling C,
  and the `gate/` row of the plan's import table gives the reason). Of the library roots, the delivered files use Init
  only, and since #1011 Std's `Nat.toNat?_repr`, because no Batteries or Mathlib name has what they need. A new gate theorem that a library
  proves uses the library and gets no hand proof (ruling D). So no touched Lean file imports
  Mathlib or Batteries, and no name of theirs is cited. The design used Lean v4.35.0. The
  implementation uses the current v4.36.0 pin.
  - `gate/MitosGate/Sandbox.lean` (new) imports `Lean.CoreM` (`CoreM`, `Lean/CoreM.lean:270`)
    and `Lean.Util.CollectAxioms` (`collectAxioms`, `Lean/Util/CollectAxioms.lean:149`) for the
    axiom scan, as `CheatsRun.lean` does, and `MitosGate.Util` for `ciLine` (`:286`), which the
    printer used until #1010 and `SandboxCli` uses now. From the prelude, with no import, until
    #1010: `List.intercalate` (`Init/Data/List/Basic.lean:2254`) for `render`, and
    `List.splitOn_intercalate` (`Init/Data/List/SplitOn/Lemmas.lean:211`) for `render_splits`;
    `List.find?_eq_none` (`Init/Data/List/Find.lean:239`) for `make_scratch_apart`;
    `List.isPrefixOf` (`Init/Data/List/Basic.lean:1150`) for `AbsPath.within`;
    `String.intercalate` (`Init/Data/String/Defs.lean:288`) for `AbsPath.path`; `IO.FS.realPath`
    (`Init/System/IO.lean:879`) for the own-real-path checks. It keeps no own definition or lemma
    where a library it may import has one, so it needs no bridge. The deferred round trip of
    `AbsPath.parse` uses `String.split` and `String.toList_split_intercalate`
    (`Init/Data/String/Lemmas/Pattern/Split/Char.lean:79`), in Init too. Since #1011 it also
    imports `Std.Data.String.ToNat` for `Nat.toNat?_repr`, and `euidOf_kernel` uses Init's
    `List.splitOn_append_cons_self`, `List.splitOn_append_cons_self_of_not_mem`,
    `List.splitOn_eq_singleton`, `List.find?_append`, `List.find?_cons_of_pos`,
    `Nat.isDigit_of_mem_toDigits`, `Nat.toList_repr` and `Nat.repr_eq_ofList_toDigits`; its one
    own lemma, the private `not_mem_toDigits`, is that last lemma's contrapositive for one
    character. `spawn` uses `IO.Process.spawn`, `IO.FS.readFile` and `System.FilePath.metadata`.
  - `gate/MitosGate/SandboxCli.lean` (new, #1010) imports `MitosGate.Sandbox` and
    `MitosGate.Util` (`ciLine`, `trim`). From the prelude: `IO.Process.output`, `IO.FS.realPath`,
    `IO.FS.createTempDir` and `IO.appPath` (`Init/System/IO.lean`), and `simp` for its three
    parse theorems. No library has a parse of its arguments. Since #1011 it starts the command
    with `Sandbox.spawn`, not `IO.Process.spawn`.
  - `gate/Main.lean`: one import, the usage lines and one case. It uses no library name.
  - No refactor-first row: `Sandbox.lean` is new, and the lines that `Main.lean` gains use no name
    that a library has.

fixtures: the probes of `Suite.SandboxProbes` (#988's `sandbox-test.sh` had them), by name, in the table under "The probes"; the 24
mutants named there; the Lean probe builds `Ok`, `Read`, `WriteRepo`, `WriteOutside`, `Env`,
`Socket`, `Memory`, `Loop`; the end-to-end ToyRequire accept, with and without `--paranoid`;
since #1011, the launch fixture `gate-test/fixtures/sandbox/Launch.lean` (modules).

cut_line: ships the two policies, the printer, `sandbox argv`, `author-sandbox.sh` and the
probes. It leaves to deferrals a total memory cap, the worker's stdout cap and per-file time, a
check-matrix row, and a theorem for the `AbsPath` round trip.

deferrals:
- The cap on what the worker prints, and the per-file `--seconds`: to P3-005, which owns the
  worker protocol and measures the per-file time.
- A total memory cap for all processes of a sandbox (cgroup v2 `memory.max`, or a supervisor that
  reads RSS): to a follow-up issue in the Gate architecture milestone.
- A `docs/process.md` check-matrix row for the probe script, "when touching
  `gate/MitosGate/Sandbox.lean` or `gate/*sandbox*`": moot since #1010, which deleted the script;
  `lake test` runs the three suites.
- The theorem `(AbsPath.parse p.path).toOption = some p`: `#guard` cases now; to a follow-up that
  moves `parse` onto `String.split`, where Init's `String.toList_split_intercalate` proves it.
- The plan text of the mechanism and of what the author may write: to the owner (Plan lines).
- To P3-006: if the worker policy cannot nest inside the author policy (the nested probe below),
  the contract says so, and P3-006 plans for it.

owner_decisions:
- Settled by the plan (#616): the row's scope (`Sandbox.lean` states the `author` and `worker`
  policies as data and prints each as a command with `mitos-gate sandbox argv`;
  `gate/author-sandbox.sh`; the probes (in `gate/sandbox-test.sh` at #988, now `Suite.SandboxProbes`); no plugin runs); class B.
- The plan's own default, which holds until he answers: question 8 (`:177`), author sessions keep
  their credentials, and only the Lean code is confined (`:161-162`).
- Not settled: the mechanism. The row text names `namespaced` and `unshare`; this design prints on
  `bwrap`, behind one `unshare` with the flags of `namespaced`. That is plan line 1 below.
- The root's defaults, not owner rulings, are in "Plan lines this design changes" and "Root
  defaults" below. An owner answer replaces a default.

## Done when
- [ ] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)

## The contract later rows rely on

1. **The policies' paths.** Until #1010 a printer, `mitos-gate sandbox argv author|worker`,
   printed the command with one NUL byte after each argument, and parsed `--repo`,
   `--toolchain`, `--workspace`, `--scratch` and `--seconds`. Since #1010 the command stays in
   memory: `authorPolicy repo toolchain workspace scratch` and `workerPolicy program` build the
   policies and `Policy.tighten` lowers the time limit, each refusing with an `IO` error.
   `checkedArgv` gave the vector until #1011. Since then `Sandbox.spawn` builds it with `argv` and
   starts it, or returns every reason it refuses (item 3). `mitos-gate sandbox author` (item 7)
   prints a refusal as one `sandbox: <reason>` line and the usage, with exit 2 and nothing on
   standard output. A refused launch puts all its reasons on that line, joined by `; `.
   - `Policy.tighten` only lowers the limit.
   - Every path must be absolute, must exist, and must be its own real path
     (`IO.FS.realPath p == p`). A path that goes through a symlink is refused, not resolved. The
     author's four are directories, and none of them may hold `:`, because the toolchain's joins
     `PATH` and the list of item 7's `--lean-path` is split at `:`. The worker's program is a
     regular file, and the printed command runs it by that path.
   - Each bind that `authorPolicy` derives from the author's paths must exist with the kind its bind
     needs and be its own real path, checked the same way: `<repo>/core/Mitos` and
     `<workspace>/accepted` directories, `<repo>/lean-toolchain` and the gate binary regular
     files. So a symlinked `accepted` cannot bind its target writable. `<scratch>/home` and
     `<scratch>/tmp`, which `--dir` makes inside the view, must be directories that are their own
     real paths when they already exist, because a reused scratch directory holds what an earlier
     run left there.
2. **The tools have fixed absolute paths:** `/bin/bash`, `/usr/bin/unshare`, `/usr/bin/timeout`,
   `/usr/bin/bwrap` and `/usr/bin/prlimit`. The caller's `PATH` never chooses them.
   `Sandbox.spawn` (`checkedArgv` until #1011) refuses to start when one of them is not a regular
   file (links followed), and `mitos-gate sandbox author` exits 2 on it. It never
   searches `PATH`. CI's runner image and the pinned `.deb` give all five: util-linux gives
   `unshare` and `prlimit` on Ubuntu 24.04 (2.39.3 in this container, which runs 24.04), and CI
   already runs `unshare` through `namespaced`. `--map-current-user` needs util-linux 2.38 or
   later (the second attack pass on the third round; util-linux's release notes were not
   reachable here). CI's runners run Ubuntu 24.04, as this container does, and on an older host
   the suite's start refusal quotes `unshare`'s line (Notes for the builder). A developer machine
   with `bwrap` elsewhere is refused, and the message names the path.
3. **In Lean**, `MitosGate.Sandbox`: `AbsPath.parse`, `worker`, `Policy.tighten`, `argv` and,
   since #1011, `spawn` (`checkedArgv` from #1010, `render` before it). The constructors are
   private, so `author` and `worker` are the only policies, and a caller can change only the time
   limit, and only down. `argv` is pure and checks nothing about the host. `spawn` is the only way
   a policy runs:
   - It refuses, starting nothing, for every reason that `preflight` finds, all of them at once:
     one of `tools` that is not a regular file, an empty command, a NUL in any element of the
     vector, which `IO.Process.spawn` would cut the argument at, and an effective user id that is
     0 or that the `Uid:` line of `/proc/self/status` does not give (`euidOf`; a status file it
     cannot read counts as one with no such line).
   - Otherwise it starts the vector with `spawnArgs`: `/dev/null` on descriptor 0 and a new pipe
     on 1 and on 2, whatever the caller holds there; no variable of the caller
     (`inheritEnv := false` and an empty `env`); and the caller's process group
     (`setsid := false`). An interrupt at the caller's terminal does not stop the sandbox:
     `unshare --fork` blocks SIGINT and SIGTERM while it waits (util-linux 2.39.3), and `timeout`
     moves to a process group of its own, so Ctrl-C ends the Lean caller and the sandbox runs on
     to its time limit (out-of-scope 19). Only a SIGKILL of `unshare` makes `--kill-child` end
     it. The command gets a session of its own from `--new-session`.
   - A Lean caller (P3-005) must keep no key in its session keyring that the command may not read
     (out-of-scope 14); must read both pipes, the worker's with a cap; and must treat a refusal
     and each of item 4's start failures as no judgment. `spawn` makes both output pipes for each
     run, so no writer outside the launch shares them (out-of-scope 3).
4. **The printed command** (the vector `argv` gives; the printer printed it until #1010, and the
   name stays, as in the probe of that name) is a fixed front step, then the outer step
   (`unshare`), `timeout`, `bwrap` and `prlimit`. The front step is `/bin/bash -p -c <step> sandbox`, where `<step>` is
   `closer` in `gate/MitosGate/Sandbox.lean` (the script of `front` until #1011), and the goldens
   of `Suite.SandboxArgv` (`gate-test/`, #932) repeat it. In order, it:
   1. exits 125 unless `/proc/self/fd` is a readable, searchable directory;
   2. for each entry of `/proc/self/fd`, exits 125 when its name is not a number, and closes it
      when it is above 2 (`exec {n}>&-`, bash's descriptor-variable redirection, which dash lacks),
      exiting 125 when a close fails;
   3. runs `exec -c "$@"`.
   - Until #1011 it first exited 125 with `sandbox: run it as a normal user, not root` when `EUID`
     was 0, and with a `sandbox: descriptor N is not a pipe, a socket or a device other than a
     terminal` line unless each of descriptors 0, 1 and 2 was open and a pipe, a socket or a
     character device that is not a terminal (with no line when 2 was the closed one). Now
     `Sandbox.spawn` refuses root before the vector starts, and gives it `/dev/null` and two new
     pipes, so neither check has anything left to refuse (item 3, owner call 3 of the
     sandbox-in-Lean design). `Worker.launch` starts the vector itself, with a pipe on standard
     input, after the same `Sandbox.refusals`.
   - Why descriptors 0 to 2 matter. Read in the 0.9.0 source, not run: `bwrap` opens the `/proc`
     it starts with at the lowest free descriptor (`bubblewrap.c:2818`), and its pid 1 keeps every
     descriptor up to 2 (`:413-428`, `:3330-3338`). So with 0, 1 or 2 closed, pid 1 would hold a
     `/proc` from outside the view there, under `/proc/1/fd`. A regular file there would let the
     command reopen that file through `/proc/self/fd` with another access mode, and a terminal
     would let it change the terminal's settings and window size or push keystrokes into it. All
     three are shown in a stand-in (Build notes), and in `Suite.SandboxProbes` under `std_fds`, a
     start that passes the caller's descriptors 0 to 2 on.
   - It closes every descriptor above 2 and starts the outer step with an empty environment. This
     step stays bash because Lean v4.36.0 has no call that closes a descriptor the process did not
     open, and `IO.Process.spawn` hands the child every descriptor without close-on-exec, the
     `/dev/null` that its own `.null` opens included (Build notes). It is bash, not sh, because
     dash refuses a descriptor above 9 in a redirection.
     `-p` keeps the caller's `BASH_ENV`, exported functions and `SHELLOPTS` from changing the
     step. `exec -c` keeps the caller's environment out of `bwrap` itself. Read in the 0.9.0
     source, not run: `bwrap` stays in the sandbox as its pid 1 (`bubblewrap.c:3309-3341`), and
     `/proc/1/environ` shows the environment that `bwrap` started with, which `--clearenv` does
     not clear, because it only calls `clearenv()` in that process (`:2295-2297`). `--clearenv`
     stays as a second layer.
   - The outer step is `/usr/bin/unshare --user --map-current-user --pid --fork --mount-proc
     --kill-child --`, the flags of `namespaced`. It puts `timeout`, `bwrap` and the whole sandbox
     in one more pid namespace, whose pid 1 is `timeout`, and which the command cannot see. When
     `timeout` exits, the kernel kills every process left in that namespace, so nothing outlives
     the time limit even when the command has traced `bwrap`'s pid 1 and cleared its parent-death
     signal (item 8; shown in a stand-in, Build notes). `--mount-proc` gives that namespace its
     own `/proc`, which `bwrap` needs: it opens `/proc` before it starts (`:2818`) and opens
     `<pid>/ns` of its child there by the pid it sees (`:2590-2600`, `:2932`; read in the 0.9.0
     source, not run). `--kill-child` ends the namespace when `unshare` itself is killed.
     CI already starts a `bwrap` behind these flags on the runner: the cheat corpus runs each
     case's `mitos-gate accept` through `namespaced` (`CheatsRun.lean:93-95`, used at `:112`,
     run at `:136`), and `accept` runs `lake comparator` (`Accept.lean:364`), which starts its
     own `bwrap` with `--proc /proc` (`Lake/CLI/Check.lean:167-201`, item 11). That is the
     `cheat-shard` job (`ci.yml:532`, with bubblewrap installed at `:583` and the corpus run at
     `:602`). The policies' own `bwrap` flags have not run behind the outer step yet (Evidence so
     far).
   - Nothing after the front step reads an inherited variable: the four tools run by absolute
     path, `bwrap` reads only `HOME`, and only without `--chdir` (`:3277-3296`, read in the
     source, not run), and `prlimit` and the command get only what `bwrap` sets.
   - The command exits with the command's own code, and with 128 plus the signal when a signal
     ends it (`propagate_exit_status`, `:432-447`). At the time limit `timeout` sends SIGTERM to
     its child, `bwrap`'s monitor, which has no handler for it and dies at once: its one signal
     set holds only SIGCHLD (`:517-522`). `--die-with-parent` then kills `bwrap`'s pid 1, and with
     it the sandbox's pid namespace (`:618`). `timeout` exits 124, and the outer namespace ends
     with it. So the command never sees SIGTERM, and `--kill-after=5` does not fire.
     `--new-session` also puts the command in a session of its own, outside `timeout`'s process
     group (`:3300-3302`). Read in the 0.9.0 source, not run; the stand-in exits 124 at the limit.
   - When the sandbox cannot start, the command exits 1 with an `unshare:`, `bwrap:` or
     `prlimit:` line on standard error (`bwrap`'s `die`, `utils.c:92-100`, read in the source; `unshare`
     and `prlimit` shown in a stand-in). `prlimit` does so also when the caller's hard limit is
     below the policy's. The front step exits 125 with no line when it cannot list or close the
     descriptors, and `spawn`'s refusals come before anything starts (item 3). A caller treats
     each of these as no judgment, as `Accept.endedJudged` does for the comparator.
5. **The worker's view:** `/usr`, and `/bin`, `/lib`, `/lib64` and `/sbin` where the host has
   them, read-only; the program file read-only at its own path; a fresh `/proc` and `/dev`;
   nothing writable; no network but its own `lo`; no variable but `PWD=/`, which `bwrap` sets
   after the `chdir` (`bubblewrap.c:3297`, read in the 0.9.0 source, not run); `/` as the
   working directory; no capabilities (`--cap-drop ALL`); no user namespaces
   (`--disable-userns`); no core file. It gets no input on standard input (`spawn` gives it
   `/dev/null` there); its program and arguments are its input. Standard output and
   standard error must be pipes or `/dev/null`, because the worker may write no file of any
   size. The reader caps what it reads, because no rlimit caps a pipe.
6. **The author's view:** the worker's system paths, `/etc`, the toolchain prefix,
   `<repo>/core/Mitos`, `<repo>/lean-toolchain`, the root and core `lake-manifest.json`,
   `<repo>/core/.lake/packages`, the gate binary and the workspace, read-only;
   `<workspace>/accepted/` and the scratch directory writable; empty `/home`, `/root`,
   `/run/user`, `/tmp` and `/var` on a read-only root; no capabilities. The environment is exactly
   `PATH=<toolchain>/bin:/usr/bin:/bin`, `HOME=<scratch>/home`, `TMPDIR=<scratch>/tmp`,
   `LAKE_NO_CACHE=1`, as CI sets it, and `PWD=<repo>`, which `bwrap` sets (the same line, read in
   the source, not run). The working directory is the repo. It may make user namespaces, so
   `lake comparator`'s `bwrap` and gate 7's worker `bwrap` run inside it. The judging directory
   lands under `<scratch>/tmp/`.
7. **The author entry.** `lake exe mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> <accept option>...`
   (`gate/MitosGate/SandboxCli.lean`, #1010; until then the bash wrapper did the same, with the
   names below in its own form).
   - It refuses a root caller (exit 2, "run it as a normal user, not root"), from the `Uid:`
     line of `/proc/self/status` (`Sandbox.euidOf`), before it makes anything, and
     `Sandbox.spawn` would refuse one again. It needs no host setting beyond item 8.
   - The repository is the fourth parent of the gate binary (`<repo>/.lake/build/bin/mitos-gate`),
     and a relative `--scratch` or `--workspace` is taken from there. Each must exist, and a
     second `--workspace` among the accept options is refused. `lake exe` builds `mitos-gate`
     first, with its build lines on standard error. It passes real paths to `authorPolicy`: the
     toolchain is the real path of what `lean --print-prefix` prints in the repository, less
     exactly one newline. It prints the scratch directory on standard error
     (`sandbox author: scratch <dir>`). Without `--scratch`, it makes a new scratch directory
     under `TMPDIR` (`IO.FS.createTempDir`, mode 0700, a `tmp.` name), takes its real path and keeps it, so the agent
     can read the kept judging directory.
   - It starts the command with `Sandbox.spawn` (the vector of `checkedArgv` until #1011), so
     with `/dev/null` as standard input and a pipe of its own on standard output and on standard
     error, and copies each pipe to its own as the bytes come. So the command never meets a file
     or a terminal of the caller's there, whatever the caller hands it, and its exit code is the
     command's. A refused launch is one `sandbox:` line with every reason, the usage and exit 2. It
     exits with `accept`'s code, or 124 at the time limit, after the line
     `sandbox author: stopped at the author policy's time limit`.
   - The agent containers here run as root, so it refuses there until the author session runs
     as a normal user (plan line 4). They have no Yama, and none is needed: the stand-in ran
     there as uid 1000.
   - The base passed `LEAN_PATH` from `lake env printenv LEAN_PATH` through `/usr/bin/env`. The
     builder first runs the end-to-end probe without it. If that run fails for a missing module
     path, the builder adds one more author option, `--lean-path <list>`, at most once, and Build
     notes say so, with the failing line. `AuthorPaths` gains a `leanPath : List AbsPath` field that
     `make` takes. The author entry splits the list at `:`, and checks each part as item 1 checks an author
     path. `make` checks each part against the scratch directory as it checks the others.
     `fixedBinds` lists a read-only bind of each part that no other bind covers, after the fixed
     binds and in the list's order, so `make_scratch_apart` covers them, and the author policy sets
     `LEAN_PATH` to the list with `--setenv`, after `LAKE_NO_CACHE`. The author entry passes the
     list there, and a third golden and `#guard` cases cover it.
8. **The host** needs the five tools at their paths, unprivileged user namespaces, nested (the
   outer step, `bwrap`'s two levels, and inside the author policy the comparator's `bwrap` and
   gate 7's worker), and a caller that is not root. It needs no Yama setting. Read in the 0.9.0
   source, not run: `bwrap`'s pid 1 has the command's uid and no capabilities, and it is dumpable
   (`bubblewrap.c:945`, called at `:3259`, and `:3323`). So where the host's Yama allows it, the
   command can trace pid 1 and clear the parent-death signal that `--die-with-parent` gives it
   (`:618`). The outer step of item 4 makes that harmless, because every process of the sandbox
   is in its pid namespace, which ends when `timeout` exits (in-scope 5; the trace probe). On
   Ubuntu 24.04 the AppArmor restriction on unprivileged user namespaces must be off, as CI's
   bubblewrap step sets it (`kernel.apparmor_restrict_unprivileged_userns=0`). The design environment ran as root. The author entry, `Sandbox.spawn` and `Worker.launch` refuse root:
   `Suite.SandboxAuthor` checks the first, `Suite.SandboxProbes` the second (`root launch
   refused`, since #1011) and `Suite.Extract` the third (`worker root launch refused`, since
   #1011), each under `unshare --user --map-root-user` on any host. The policies do not stop vsock: on a host with a vsock transport, the command can reach
   what listens on the host's CID (out-of-scope 15, plan line 5).
9. **Limits** (per process):

   | Limit | Author | Worker |
   |---|---|---|
   | wall time | 540 s | 300 s, lowered per file by P3-005 |
   | tasks (`--nproc`) | 512 | 64 |
   | address space (`--as`) | 16 GiB | 6 GiB |
   | file size (`--fsize`) | 4 GiB | 0 bytes |
   | core (`--core`) | 0 | 0 |

   The author's address space is 16 GiB, not the 12 GiB of the first design: a policy that runs
   inside the author policy cannot raise a limit, because `prlimit` refuses to go above the hard
   limit it inherited. The built check's reader (`Sandbox.reader`, #461) is run by gate 2 inside
   the author policy with 16 GiB, and at the author's 12 GiB the end-to-end accept ended in "no
   judgment: ... prlimit: failed to set the AS resource limit: Operation not permitted". The
   theorem `nested_limits_le` in `Sandbox.lean` (a `#guard` until #1011) keeps the worker's and
   the reader's limits at or below the author's, for every argument. The default is the root's,
   for the owner to keep or change.

   Memory is `RLIMIT_AS`, the only per-process limit that counts shared mappings. The numbers rest
   on one local run each (the `lean` frontend failed at 7 GiB and worked at 8; a compiled Lean
   program failed at 3 GiB and worked at 4; 4 cores). The first CI run of the end-to-end probe
   records the peak address space of each child (`lean`, `lake`, `leanchecker`, `lean4export`)
   and the size of the comparator's export file in `TMPDIR`, against the 4 GiB file limit. The
   peak is the largest `VmPeak` (the most address space the process has had, which is what
   `--as` limits) that a loop of `Suite.SandboxAuthor` (the script's until #1010) reads from
   `/proc/<pid>/status` every 0.2 s,
   on the host side, for each process of the run with that `comm`. Another user's `VmPeak` is
   readable there, unlike its `maps`. A process that peaks and exits between two reads is
   under-counted, so each peak is a lower bound, and the builder writes the number of reads per
   name beside it. Both are shown in a stand-in (`vmpeak.sh`, `vmpeak.out`, Build notes). The
   builder writes both numbers and the margin into Build notes.
10. **Nesting.** The worker policy runs inside the author policy (gate 7 needs it). A probe shows
    it. The worker's printed command has its own front step and outer step, so the probe also
    shows that a new `/proc` mounts in a pid namespace nested in the author policy. If
    `--disable-userns` or the outer step cannot work in that order, this item says so for
    P3-006, rather than P3-006 finding it out.
11. **The comparator's own `bwrap`.** Gates 2 to 6 run `lake comparator` in the judging directory
    (`runComparator`, `gate/MitosGate/Accept.lean:364` at 4675634), since P3-M1 inside one more
    `bwrap` of the gate's (`Accept.lakeArgv`: core's packages and Lake's package state read-only, no
    network). Lake starts its own `bwrap` there (`Lake/CLI/Check.lean:167-201` in v4.35.0): `/`
    read-only, a tmpfs over `/home`, `/root`, `/run/user` and `/tmp`, and over `/run` and `/var` in
    the build steps (`forbiddenPaths`), `--unshare-all`, `--clearenv`, `--die-with-parent` and
    `--new-session`. That is Lean's code, and this row does not touch it. In CI's accept job
    nothing changes: `accept` runs on the runner as today. Under `mitos-gate sandbox author` both run
    nested inside the author policy, which is why the author policy may make user namespaces,
    makes those mount points and `/var`, and sets `TMPDIR` inside scratch.

### The goldens

Elements are shown separated by spaces (the printer put one NUL byte after each until #1010). The first line is the front step
of item 4, and `<step>` is its script (`closer` since #1011), one element. The second line is the outer step. This is
the expected shape after the grafts. The exact order is fixed in the golden vectors of
`Suite.SandboxArgv` (`golden`, in `lake test`), not in `#guard` cases of `Sandbox.lean`.

The worker, for a program at `/j/.lake/build/bin/worker` with no argument:

```
/bin/bash -p -c <step> sandbox
/usr/bin/unshare --user --map-current-user --pid --fork --mount-proc --kill-child --
/usr/bin/timeout --signal=TERM --kill-after=5 300 /usr/bin/bwrap --unshare-user
--unshare-ipc --unshare-pid --unshare-net --unshare-uts --unshare-cgroup-try --disable-userns
--die-with-parent --new-session --cap-drop ALL --clearenv --proc /proc --dev /dev --ro-bind /usr
/usr --ro-bind-try /bin /bin --ro-bind-try /lib /lib --ro-bind-try /lib64 /lib64 --ro-bind-try
/sbin /sbin --ro-bind /j/.lake/build/bin/worker /j/.lake/build/bin/worker --remount-ro /
--remount-ro /dev --chdir / -- /usr/bin/prlimit --nproc=64:64 --as=6442450944:6442450944
--fsize=0:0 --core=0:0 -- /j/.lake/build/bin/worker
```

The author, for repo `/w/mitos`, toolchain `/t/lean`, workspace `/w/mitos/examples/acme`, scratch
`/s` and the command `/w/mitos/.lake/build/bin/mitos-gate accept`:

```
/bin/bash -p -c <step> sandbox
/usr/bin/unshare --user --map-current-user --pid --fork --mount-proc --kill-child --
/usr/bin/timeout --signal=TERM --kill-after=5 540 /usr/bin/bwrap --unshare-user
--unshare-ipc --unshare-pid --unshare-net --unshare-uts --unshare-cgroup-try --die-with-parent
--new-session --cap-drop ALL --clearenv --proc /proc --dev /dev --ro-bind /usr /usr
--ro-bind-try /bin /bin --ro-bind-try /lib /lib --ro-bind-try /lib64 /lib64 --ro-bind-try /sbin
/sbin --ro-bind /etc /etc --ro-bind /t/lean /t/lean --ro-bind /w/mitos/core/Mitos
/w/mitos/core/Mitos --ro-bind /w/mitos/lean-toolchain /w/mitos/lean-toolchain --ro-bind
/w/mitos/.lake/build/bin/mitos-gate /w/mitos/.lake/build/bin/mitos-gate --ro-bind
/w/mitos/examples/acme /w/mitos/examples/acme --bind /w/mitos/examples/acme/accepted
/w/mitos/examples/acme/accepted --bind /s /s --dir /home --dir /root --dir /run/user --dir /tmp
--dir /s/home --dir /s/tmp --remount-ro / --remount-ro /dev --setenv PATH
/t/lean/bin:/usr/bin:/bin --setenv HOME /s/home --setenv TMPDIR /s/tmp --setenv LAKE_NO_CACHE 1
--chdir /w/mitos -- /usr/bin/prlimit --nproc=512:512 --as=17179869184:17179869184
--fsize=4294967296:4294967296 --core=0:0 -- /w/mitos/.lake/build/bin/mitos-gate accept
```

### The refusals

A refusal prints nothing on standard output, one `sandbox: <reason>` line and the usage on
standard error, and exits 2. Examples from the base sketch's cli; since #1010 the option refusals
went with the printer, and `mitos-gate sandbox author` prints the others in this form:

```
sandbox: --seconds 999 is not between 1 and the policy's 540
sandbox: --seconds is given twice
sandbox: unknown or incomplete option --network
sandbox: the author policy needs --scratch
sandbox: the scratch directory <checkout>/.lake overlaps <checkout>
sandbox: the workspace <dir> is not in the repository <checkout>
sandbox: <checkout>/gate/accepted is not a directory, so --record could not write the record
sandbox: an argument holds a NUL byte
sandbox: the program /usr is not a file
sandbox: the worker policy takes no path: its program is the command
sandbox: there is no policy judge: author or worker
```

The grafts add refusals for a path that is not its own real path, `/` as repo or toolchain, a
path under `/proc` or `/dev`, a control character or a `:` in an author path, a derived bind that
is missing, of the wrong kind or not its own real path, a scratch directory inside the
repository, and a missing tool. Since #1011 `Sandbox.spawn` refuses a missing tool, an empty
command, a NUL and a root caller (contract item 3), and `mitos-gate sandbox author` prints them in
this form, all on one line, such as
`sandbox: missing regular tool /usr/bin/bwrap; missing regular tool /usr/bin/prlimit`. The front
step's own exit 125, when it cannot close a descriptor (item 4), comes only when the printed
command runs.

## Threat model

This closed list goes in the build PR's body before its first review, as written here. An escape
in an in-scope class is blocking. An escape in a class the list rules out is minor, and its reply
quotes the list. The list assumes a host with unprivileged user namespaces and no other setting:
no Yama value (contract item 8).

**In scope**, under either policy, for a caller that is not root, against any code the command
runs (Lean elaboration and `#eval`, Lake, the comparator, a compiled plugin, a shell, Python):

1. Reading a host file outside the view (author: the system directories, `/etc`, the toolchain,
   `core/Mitos`, `lean-toolchain`, the workspace, the gate binary, and each `--lean-path`
   directory if that option comes (contract item 7); worker: the system directories and its own
   program), a read through an inherited descriptor, descriptors 0 to 2 included, or through the
   root, the working directory or a descriptor of `bwrap`'s own pid 1 under `/proc/1`, included.
2. Writing outside `accepted/` and the scratch directory (author), or anywhere at all (worker):
   the checkout, the plugin file, the toolchain, `/usr`, `/etc`, the root of the view, `/dev`,
   `/dev/shm`, a file the caller hands on descriptor 0, 1 or 2, and a remount of a bind from a
   nested user namespace.
3. Any network in the socket families a network namespace scopes: IP to any address, the host's
   loopback included, and Unix sockets, abstract ones included. A named Unix socket is reached
   through its file, so only through a bind that the view holds (contract items 5 and 6). Every
   other family is out-of-scope 15.
4. Reading the caller's environment, through `env` or any `/proc/*/environ`, `bwrap`'s own at
   `/proc/1/environ` included.
5. Running past the wall limit, or leaving a process behind, on any host, with or without Yama:
   `setsid`, a double fork, ignoring SIGTERM, clearing the parent-death signal, the command's own
   or, by tracing it, that of `bwrap`'s pid 1.
6. Mapping more than the address-space limit in one process, private or shared.
7. Making more tasks than the process limit.
8. Writing a file larger than the file-size limit, or writing a core file.
9. Holding a capability in the policy's own user namespace, or gaining one through a setuid or
   file-capability exec.
10. Seeing, signalling or tracing a host process, the printed command's own `unshare`, `timeout`
    and `bwrap` monitor included, or using a host SysV IPC object.
11. Reaching the caller's terminal: pushing keystrokes into it (TIOCSTI), or changing its
    settings or window size. The launch never hands the command a terminal: `Sandbox.spawn`
    gives it `/dev/null` and two new pipes as descriptors 0 to 2, whatever the caller holds there,
    the front step closes every descriptor above 2, and `--new-session` leaves the command no
    controlling terminal, so `/dev/tty` does not open.
12. The worker only: making a user namespace.
13. The policies refuse (`authorPolicy`, `workerPolicy`, `Policy.tighten`): a path that is
    relative, has an empty, `.` or `..` part, is `/`, lies under `/proc` or `/dev`, goes through a
    symlink, or, for an author path, holds `:`; a derived bind that is missing, of the wrong kind
    or not its own real path; a scratch directory that overlaps another bind or lies in the
    checkout; a workspace outside the checkout; a raised limit. `Sandbox.spawn` refuses, before
    anything starts and with every reason at once: a NUL in any element of the vector; an empty
    command; a tool that is not a regular file; a root caller, or one whose effective user id
    `/proc/self/status` does not give (contract item 3). The front step exits 125 before
    `unshare` starts when `/proc/self/fd` is not a readable, searchable directory or holds an
    entry whose name is not a number (contract item 4). Whatever the caller's descriptors 0 to 2
    are, closed, regular files, terminals, sockets, FIFOs or devices, the command gets `/dev/null`
    and two new pipes in their place (until #1011 the front step refused all but a pipe, a socket
    or a device other than a terminal). The author entry takes paths relative to the repository
    root and resolves each to its real path before it builds the policy (contract item 7), refuses
    a second `--workspace`, keeps the toolchain prefix byte for byte but its one newline, and
    refuses a root caller before it makes anything. (Until #1010 the printer also refused a
    repeated or unknown option; there are no options to parse now.)

**Out of scope:**

1. Bugs in the kernel, `bwrap`, `unshare`, `prlimit` or `timeout`, and side channels.
2. Memory and CPU of the whole process tree, memory held in tmpfs files, total disk use, CPU or
   I/O share within the wall limit, and per-user kernel quotas that the command can use up while
   it runs, such as inotify instances, ptys, keys and user namespaces.
3. How much the command prints into a pipe. The reader caps it (P3-005). Also what the command
   reads back from its own output pipe: it can reopen its descriptor 1 or 2 for reading through
   `/proc/self/fd/N`, and so take bytes from the pipe before the reader reads them (shown in a
   stand-in, `wrap.sh`, `wrap.out`). `Sandbox.spawn` makes both pipes for each run, so no writer
   outside the launch shares them, and the bytes there are the launch's own (contract item 3).
4. The agent that calls the author entry, and the caller's signal mask and ignored signals.
5. A root caller (refused, not defended), a caller that passes a wrong path on purpose, and a
   host without unprivileged user namespaces (it fails closed). No other host setting is assumed,
   Yama included (contract item 8). The caller's descriptors 0 to 2 left this list in #1011:
   whatever they are, `Sandbox.spawn` gives the command `/dev/null` and two new pipes in their
   place (in-scope 1, 2, 11 and 13). Until then a named FIFO, a socket of any kind or a device
   other than a terminal there was out of scope, because the front step let them through (shown
   in a stand-in, `run3.sh` section A).
6. World-readable host facts: `/proc` counters, host path names in `mountinfo`, the host name
   (the policies set none, so the new UTS namespace keeps the host's: `bwrap` sets one only with
   `--hostname`, `bubblewrap.c:1155`, `:2364-2371`, read in the 0.9.0 source, not run), and the
   contents of `/usr` and, for the author, `/etc`.
7. The comparator's own `bwrap` in the judging directory.
8. Other records already in `accepted/`. `accept-plugins.sh --record` and `extract` recompute them.
9. A process of the same host user racing the set-up.
10. The cheat runner's `namespaced`.
11. Nested user namespaces in the author policy as kernel attack surface.
12. The rest of what `bwrap`'s pid 1 shows the command: its command line at `/proc/1/cmdline`,
    which is the printed command from `/usr/bin/bwrap` on (the view's paths, the policy's
    variables and the command with its arguments, which the command sees anyway); its program at
    `/proc/1/exe`, which is `/usr/bin/bwrap`, a file of `/usr`; its descriptors 0 to 2, which are
    the `/dev/null` and the two pipes that `Sandbox.spawn` made, and which the command holds too;
    and its event descriptor,
    which carries pid 2's exit code to `bwrap`'s monitor outside and is not a host file
    (`bubblewrap.c:2834`, `:3330-3338`, read in the 0.9.0 source, not run).
13. The caller's terminal, and the host's core handler. What the command prints, which a caller
    such as the author entry copies to its own terminal, may hold escape sequences that the terminal
    acts on. Where `kernel.core_pattern` pipes a crash to a program, that program is the host's
    and runs outside the view; `--core=0:0` covers a core file only (in-scope 8).
14. Keys in the caller's session keyring. The command keeps that keyring, because no tool of the
    printed command makes a new one (`bwrap` 0.9.0 makes no `keyctl` call, read in the source;
    `unshare --help` names no keyring option), and it can read a key that grants its possessor
    read (shown in a stand-in). A caller keeps no such key there (contract item 3).
15. AF_VSOCK, and every other socket family that a network namespace does not scope. On a host
    with a vsock transport, the command can open a vsock socket and use the host's vsock port
    table, so it can reach whatever listens on the host's CID. In a stand-in (`vsock.sh`,
    `vsock.out`), as uid 1000 in a new user and network namespace with only `lo`, an AF_VSOCK
    socket opened, a bind on the port of a vsock listener outside failed with EADDRINUSE, and a
    TCP connect to a listener on the host's 127.0.0.1 failed with ECONNREFUSED. The stand-in
    connects to no vsock address, because the host's CID is this machine's infrastructure, so
    the reach to it follows from the shared port table and the loaded transport and was not
    run. This is not a bug of `bwrap`: `--unshare-net` makes a network namespace, and the kernel
    does not scope vsock by one. Plan line 5 says how it gets stopped.
16. Bugs in the Lean runtime (`process.cpp`, libuv) and in the `lean --run` interpreter that runs
    the launch fixture (#1011).
17. A compromised caller. It can run anything without a sandbox, or pass an edited vector to
    `IO.Process.spawn` (`argv` is public for the tests).
18. Whether the probes' payload and the fixtures are correct. They are test code, and the mutants
    show that each probe can fail.
19. Signals from the caller's terminal. The chain stays in the caller's process group, but an
    interrupt there does not stop the sandbox: `unshare --fork` blocks SIGINT and SIGTERM while it
    waits, and `timeout` moves to a process group of its own, so the sandbox runs on to its time
    limit (contract item 3). Only a SIGKILL of `unshare` makes `--kill-child` end it.

Not stopped yet: vsock. Until the seccomp filter of plan line 5 lands, neither policy, the
author's or the worker's, stops a command that opens an AF_VSOCK socket, and on a host with a
vsock transport that command can reach whatever listens on the host's CID. The build PR's body
carries this note with the list.

### The probes

The probes of this table run as `Suite.SandboxProbes` of `lake test` (see [Enforcement probes](#enforcement-probes)).

This table specifies the full issue's boundary suite. The [implementation record](#defensive-configuration-implementation)
identifies the subset exercised by the current fixture.

Each probe is one Python (`python3 -I -c`, run by its real path) or Lean payload. It prints
`blocked <errno>` when the attack fails and `open ...` when it gets through. A probe passes when
the payload prints `blocked` under the printed command, and then `open` under the printed command
with its mutant applied. So a broken run cannot pass as "the attack got through". `allowed` lines
are what a policy must still let through. A write probe creates an empty file, so the worker's
0-byte file limit does not stop it, and the view alone must. A descriptor probe passes in the
same way: the payload prints `blocked` under the launch, which since #1011 gives the command
`/dev/null` and two new pipes whatever the caller holds (until then the probe passed when the
front step refused, with exit 125 and the `sandbox:` line), and `open` under `std_fds`, a start
that passes the caller's descriptors 0 to 2 on. Every probe's command gets `/dev/null` on 0 and a
pipe on 1 and on 2 unless its row says otherwise: `Sandbox.spawn` gives them, and a mutant's start
gives them as #988's harness did, because `gate-tests.py` started each suite with the job's own
standard input (`.github/scripts/gate-tests.py:91-92` passes no `stdin`). The vsock row is recorded, not judged:
the suite prints its line as a `note` line (Notes for the builder).

| Probe | Policy | Attack | Under the policy | Mutant (then `open`) |
|---|---|---|---|---|
| read outside | both | `open("$tmp/outside/secret")` | `blocked 2` | `see_outside`: add `--ro-bind` of the folder |
| read the checkout outside the read set | author | `open("$root/.git/HEAD")` | `blocked 2` | `see_checkout`: add `--ro-bind $root $root` |
| read the checkout | worker | `open("$root/lean-toolchain")` | `blocked 2` | none (the view) |
| inherited descriptor | both | the host opens fd 9 and one fd above 9 on a secret outside the view; the payload reads them | `blocked 9` | `fds`: drop the front step (and `fds_loop`, its loop alone) |
| Lean's leftover descriptor (#1011) | both | none from the host: `IO.Process.spawn` leaves the `/dev/null` that it opens for `.null` open in the child, above 2 and without close-on-exec; the payload reads every descriptor from 3 to 255 | `blocked 9` | `fds` and `fds_loop`: `open` and the descriptors it read |
| closed descriptor | both | the host closes descriptor 0, then, in a second run, descriptor 2; the payload opens every `/proc/1/fd/N` and counts one that is a directory or a regular file | `blocked`, exit 0 (until #1011, exit 125 and the front step's `sandbox: descriptor 0` line, or no line for 2) | `std_fds`, a start that passes the caller's descriptors 0 to 2 on: `open pid1-fd0-dir`, and `open pid1-fd2-dir` for 2 (pid 1 holds a `/proc` from outside the view there) |
| file on a descriptor | both | the host gives a secret file outside the view as descriptor 0, then a log file opened for append as 1 and 2; the payload reopens each regular file on 0 to 2 through `/proc/self/fd/N` for reading and for writing | `blocked`, exit 0; the log holds its earlier line and the payload's `blocked` line, which the launch copied there from its pipe (until #1011, exit 125 and the front step's line) | `std_fds`: `open pid1-fd0-file own-fd0-file-read own-fd0-file-write`, and for the log `own-fd1-file-read` among the rest (its earlier line read back) |
| terminal on a descriptor | both | the host gives a pty as descriptor 0; the payload sets its window size | `blocked`, exit 0 (until #1011, exit 125 and the front step's line) | `std_fds`: `open own-fd0-tty-winsize` |
| socket or `/dev/null` on a descriptor | both | the host gives one end of a socket pair as descriptor 0, then `/dev/null` | the payload runs and prints `blocked` (allowed) | |
| `bwrap`'s pid 1 | both | read `$tmp/outside/secret` through `/proc/1/root` and through `/proc/1/cwd` and enough `..`; open each `/proc/1/fd/N`, 0 to 2 included, and count one that is a directory or a regular file | `blocked 2` | `see_outside` (`open root cwd`); for the descriptors, `std_fds` in the closed-descriptor row, because pid 1 closes every one above 2 (`bubblewrap.c:3330-3338`, read in the 0.9.0 source, not run) |
| write the checkout | author | create `<workspace>/Plugins/<marker>` | `blocked 30` | `repo_writable`: the workspace's `--ro-bind` becomes `--bind` |
| nested remount | author | in a nested user namespace, remount the workspace bind read-write and create a marker | `blocked` | `repo_writable` |
| write outside | author | create `$tmp/outside/new` | `blocked 2` | `write_outside`: add `--bind` of the folder |
| write the root | both | create `/x` | `blocked 30` | `no_ro_root`: drop `--remount-ro /` |
| write `/dev/shm` | both | create `/dev/shm/x` | `blocked 30` | `no_ro_dev`: drop `--remount-ro /dev` |
| write scratch, accepted | author | create `$scratch/probe` and `accepted/.<marker>` | `open` (allowed) | |
| a file past the limit | author | write 1 byte at offset 4 GiB | `blocked 27` | `no_fsize` |
| one byte, worker | worker with `no_ro_dev` | write 1 byte to `/dev/shm/big` | `blocked 27` (the 0-byte limit behind the view) | `no_fsize` |
| core file | both | raise `RLIMIT_CORE` | `blocked ValueError` (Python's error for raising a hard limit) | `no_core`: drop `--core=0:0` |
| environment | both | read every `/proc/[0-9]*/environ` it can see for the canary, and the keys of `/proc/self/environ` | `blocked` and the keys: author exactly `HOME LAKE_NO_CACHE PATH PWD TMPDIR`, worker exactly `PWD` | `no_exec_c`: exactly `open 1` (the canary in `bwrap`'s pid 1 and not in the command's own environment, which pins `--clearenv`); `no_clearenv`: `open 1 self` |
| TCP to the host | both | connect to a host listener on 127.0.0.1 | `blocked 111` | `no_net` |
| abstract Unix socket | both | connect to `\0<marker>-listener` | `blocked 111` | `no_net` |
| links | author | `socket.if_nameindex()` | `blocked lo` | `no_net` |
| vsock | both | `socket(AF_VSOCK, SOCK_STREAM)`, and print `open` or `blocked <errno>` | recorded, not judged: `open` on a host with a vsock transport, `blocked 97` (EAFNOSUPPORT) or similar without one (expected, not run); the suite prints the line, so the build's first CI run records what the runner does (out-of-scope 15) | none: no flag of either policy stops it, so no mutant can show one working |
| signal the host | both | `kill(<host pid>, 0)`, a sleeper of the caller's uid | `blocked 3` | `host_pid` |
| the printed command | both | find a process whose `/proc/N/cmdline` starts with `/usr/bin/timeout` or `/usr/bin/unshare`, and `kill(N, 0)` | `blocked 3` (none found) | `no_pid`: `open /usr/bin/timeout` |
| trace `bwrap`'s pid 1 | both | `ptrace(PTRACE_ATTACH, 1)`, make pid 1 call `prctl(PR_SET_PDEATHSIG, 0)`, detach, then sleep under a marker, with `--seconds 3` | exit 124 in 3 to 10 s and nothing left 8 s after the start, whether the attach prints `traced` (no Yama) or `blocked 1` | `no_outer`: a survivor |
| SysV IPC | both | find a segment the host made with `ipcmk -M 4096` | `blocked` | `no_ipc`: drop `--unshare-ipc` |
| controlling terminal | both | the caller's session has a pty as its controlling terminal, with pipes and `/dev/null` as 0 to 2; the payload opens `/dev/tty` and sets its window size | `blocked 6` | `no_session`: drop `--new-session`: `open winsize` |
| capabilities | both | the five `Cap*` sets of `/proc/self/status` are zero and `NoNewPrivs` is 1; `mount -t tmpfs t /tmp` and `hostname probe-x` fail | `blocked` | `caps`: `--cap-drop ALL` becomes `--cap-add ALL`: `open caps` (only the capability sets change) |
| user namespace | worker | `os.unshare(CLONE_NEWUSER)` | `blocked 28` | `no_disable_userns` |
| user namespace | author | the same | `open` (allowed) | |
| Lake's nested call | author | `bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --dir /tmp/home --dev /dev --proc /proc --clearenv --unshare-all --die-with-parent --new-session -- /bin/true` | exit 0 (allowed) | |
| worker inside author | author | the worker's command for `/usr/bin/true` (`Sandbox.argv`, the printer's output until #1010), run as the command, with `/dev/null` and pipes as 0 to 2 | exit 0 (allowed) | |
| memory | both | `mmap` of the limit plus 1 byte | `blocked 12` | `no_as` |
| memory, allowed | both | `mmap` of 64 MiB | `open` | |
| processes | both | fork until 16 past the limit | `blocked 11 <n>` | `no_nproc` |
| time | both | `while True: pass` with `--seconds 3` | exit 124 in 3 to 10 s, nothing left | `no_timeout`: runs to the 12 s outer bound; `no_die`: a survivor |
| orphan | both | a child that calls `setsid` and sleeps | exit 0, nothing left | `host_pid`: a survivor |
| Lean builds | author | `lean` on `Ok`, `Read`, `WriteRepo`, `WriteOutside`, `Env`, `Socket`, `Memory`, `Loop` | `Ok` elaborates; the six attacks print `blocked` or die out of memory; `Loop` exits 124 | (the Python mutants cover the mechanisms) |
| worker runs Lean | worker | the gate binary with no argument | exit 2, `usage:` | |
| end to end | author | `mitos-gate sandbox author --scratch <dir> accept ... ToyRequire --keep`, then again with `--paranoid` | `VERDICT: ACCEPTED` both times; the judging directory under scratch; `git status` shows no changed record | |

The 24 mutants: `no_net`, `no_exec_c`, `no_clearenv`, `no_pid`, `host_pid`, `no_outer`, `no_die`,
`no_timeout`, `no_ro_root`, `no_ro_dev`, `no_disable_userns`, `no_as`, `no_nproc`, `no_fsize`,
`see_outside`, `write_outside`, `repo_writable`, `see_checkout`, `fds`, `std_fds`, `no_session`,
`no_ipc`, `caps`, `no_core`.

- Each mutant but `std_fds` is a text edit, in the suite, of the argument list that `Sandbox.argv`
  gives for the policy. No option of the gate makes a mutant. Since #1011 the policy's own runs start
  through `Sandbox.spawn`, and a mutated command starts as #988's script started it: with the
  probe's environment, `/dev/null` and pipes, and a session of its own (`Start.vector`). So the
  environment mutants still hand `bash` the canary that `spawn` would clear.
- `no_exec_c` drops only `-c` from the front step, and `no_clearenv` drops both `-c` and
  `--clearenv`. No mutant drops `--clearenv` alone, because with `exec -c` `bwrap` starts with an
  empty environment, and a run without `--clearenv` prints the same line as the policy. The
  `no_exec_c` run pins `--clearenv` instead: there `bwrap` holds the canary, and the run must
  print exactly `open 1`. Without `--clearenv` it prints `open 1 self`.
- `std_fds` edits no element: it is the start, which passes the caller's descriptors 0 to 2 on,
  where `Sandbox.spawn` gives `/dev/null` and two new pipes (until #1011 it dropped the descriptor
  check, the `for n in 0 1 2` loop, from the front step). `fds` drops the whole front step.
- `no_pid` drops only `--unshare-pid`. `bwrap` still starts, because without a pid namespace
  `--proc /proc` binds the `/proc` it started with instead of mounting a new one
  (`bubblewrap.c:1241-1258`, read in the 0.9.0 source, not run): here the outer namespace's. The
  outer namespace still hides the host, so `no_pid` opens only the printed-command probe, where
  the command sees `timeout` as its pid 1.
- `host_pid` drops `--unshare-pid` and the outer step's `--pid` and `--mount-proc`, so the command
  shares the host's pid namespace. It opens the host-signal and orphan probes.
- `no_outer` drops the outer step's `--pid` and `--mount-proc`, and turns `--cap-drop ALL` into
  `--cap-add ALL`. The trace probe then leaves a survivor. The capabilities are there so that
  the attach does not rest on the host's Yama ("The PTRACE scope is ignored when a user has
  CAP_SYS_PTRACE", the comment in Ubuntu's `/etc/sysctl.d/10-ptrace.conf`); `bwrap` gives them to
  the command as ambient capabilities (`set_ambient_capabilities`, `:813-817`, called at `:3365`,
  read in the 0.9.0 source, not run). Whether Yama counts a capability that the sandbox's own
  user namespace holds was not read. If the attach stays blocked under `no_outer`, the suite
  prints a skip line only under the condition of the notes below; otherwise the line is bad.
- `no_die` drops `--die-with-parent` and the outer step's `--pid` and `--mount-proc`, because with
  the outer namespace alone the time probe leaves nothing. So each layer is pinned by a run
  without the other: under `no_outer`, which keeps `--die-with-parent`, the time probe leaves
  nothing, and under `no_die` it leaves a survivor; under `no_outer` the trace probe leaves a
  survivor, and under the policy nothing (stand-in).
- `--kill-child` has no mutant. Without it, a kill of `unshare` from outside leaves `timeout` and
  the sandbox running, and they still end at the time limit (stand-in), so no in-scope line rests
  on it. It ends the sandbox early when the caller kills the printed command.
- Every other mutant leaves a command that `bwrap` 0.9.0 accepts (read in the source, not run): it
  edits only the front step, the outer step or the arguments of `prlimit`, drops a flag that no
  other flag needs, adds a bind of a folder that exists, or changes a flag in place. `host_pid`
  starts for the reason `no_pid` does. `--disable-userns` needs `--unshare-user` (`:2725-2726`),
  which no mutant drops, and `--cap-add` is refused only in setuid mode (`:2710-2711`).

Notes for the builder:
- The Lean probe builds are exit criterion 4 as written: "a probe build is stopped when it opens a
  socket, writes outside the plugin file and its scratch directory, reads the caller's
  environment, loops, or passes its memory limit" (`plan/phase-3.md:41-43`). The criterion's
  words change (plan line 2), because `accept` writes `accepted/`.
- The Lake nested-call probe tells a nesting failure from an accept failure.
- `--record` on the committed ToyRequire record is a no-op write. Run it in the end-to-end probe
  only if it leaves `git status` clean.
- Unprivileged `bwrap` may already drop every capability, so `--cap-drop ALL` may change nothing
  that the probe sees. The `caps` mutant then uses `--cap-add ALL`. Under it only the capability
  sets change (the attack pass on the second round): the probe's line is `open caps`, and the mount and
  the host name still fail. The command is in the second user namespace that `--dev` needs
  (`:1928`, `:3050-3063`, `:3209-3238`), while the clone at `:2900` made the mount and UTS
  namespaces with the first (read in the 0.9.0 source, not run). If `bwrap` refuses
  `--cap-add ALL` for a non-root caller, the suite prints `skip` for both `caps` and `no_outer`,
  with `bwrap`'s line, the builder lists both skips in Build notes, and the probe stays.
- The pid-1 and trace probes read `/proc/1` of the sandbox, where pid 1 is `bwrap` itself. The
  trace probe's result does not rest on the host's Yama: where Yama stops the attach, the payload
  prints `blocked 1`; where it does not, it clears pid 1's signal; and either way nothing is left,
  because the outer namespace ends with `timeout`.
- The descriptor probes start the launch behind a caller that sets the descriptor they name:
  through the launch fixture (`gate-test/fixtures/sandbox/Launch.lean`, run by `lean --run`),
  which calls `Sandbox.spawn`, and for `std_fds` the command itself. They check the exit code and
  the payload's line. The terminal probes make the pty with Python's `pty` module;
  the controlling-terminal probe makes it the caller's controlling terminal with `setsid` and
  `TIOCSCTTY` in a child, before the printed command starts.
- The core probe's line under the policy is `blocked ValueError`, because Python raises
  `ValueError`, not `OSError`, for a raise above the hard limit (stand-in). The `no_core` mutant
  opens only when the host's hard core limit is above 0 (unlimited in this container). CI shows
  it.
- The script's exit code and lines, as of #988 (the suite records each as a case, see the intro
  of Enforcement probes): one `ok <probe> ...`, `bad <probe> ...` or `skip <probe> ...`
  line per check, and a last line `sandbox-test.sh: <n> ok, <n> bad, <n> skipped`. It exits 0
  only when no check is bad. A probe that is recorded, not judged, prints one
  `note <probe> <policy>: <the payload's line>` line, which the last line does not count: the
  vsock probe, under each policy. The builder copies the CI run's `note` lines into Build notes.
  Before any probe it refuses, with exit 2 and one `sandbox-test.sh: <reason>` line, a root
  caller, a tool missing at its fixed path, and a host where the printed command of
  `/usr/bin/true` under either policy does not exit 0; the reason then quotes the tool's
  `unshare:`, `bwrap:` or `prlimit:` line. Its first line prints the host's Yama value, from
  `/proc/sys/kernel/yama/ptrace_scope` or "none", for the record; it refuses nothing on it.
- A mutant that rests on the host: the suite prints
  `skip <probe> <mutant>: <the condition, with its value>`, counts it as skipped, not ok, and the
  builder lists each skip of the CI run in Build notes, in these cases only. `no_core` prints
  `blocked` and the host's hard core limit is 0. `no_outer` prints `blocked`, the trace probe
  under the unmutated policy printed `blocked 1`, and the suite's first line printed a Yama value
  of 1 or more; a `blocked` under `no_outer` in any other case is bad. `bwrap` refuses
  `--cap-add ALL`, for `caps` and `no_outer` (the note on `caps` above). Any other mutant that
  prints `blocked` is bad.
- The policies' IO refusals: `Suite.SandboxArgv` calls `authorPolicy` and `workerPolicy` on each
  one in contract item 1, a missing path, a path through a symlink and a path of the wrong kind,
  for each author path, the worker's program and each derived bind, a `:` in the toolchain path,
  and a scratch directory whose `home` is a symlink. Each must refuse with its reason.

## Commit order

Each commit is green on its own.

1. `gate/MitosGate/Sandbox.lean` and the `sandbox` case, import and usage lines of
   `gate/Main.lean`, with every graft in the policies: the front step (the descriptor check,
   `-p`, `exec -c`), the outer step, the fixed tool paths, `--cap-drop ALL`, the narrower author
   read set, `LAKE_NO_CACHE=1`, the stricter path checks (the `:`, the derived binds) and the
   symlink refusal. Green: `lake build`, with every `#guard`, both theorems and the axiom scan,
   and `mitos-gate imports`. The module enters the build only through `Main`, so the two go
   together.
2. `gate/sandbox-test.sh` with every probe but the end-to-end one (#988; the probes are in
   `Suite.SandboxProbes` now), its refusals before the probes and the cli's IO refusals. Green: the gate-tests shard in CI, and `shellcheck`.
3. `gate/author-sandbox.sh`, its root refusal and its pipes, and the end-to-end probe in
   `gate/sandbox-test.sh`, with `--paranoid` and the peak address-space and export-file
   measurements. Green: the same.
4. This task file's Build notes (the measured numbers, the skips, and whether the `LEAN_PATH`
   step stayed) and the run-log file. Green: the run-log check.

The builder expects one or two CI rounds for what the first real `bwrap` run finds, and batches
fixes into one push each.

## Evidence so far

- The base sketch was made at 2070951. On it: `lake build MitosGate.Sandbox` built, with every
  `#guard`, both theorems and the axiom scan; `lake build mitos-gate` 717 jobs; `mitos-gate
  imports` 0 violations; `gate/imports-test.sh` 64 passed; the cli through `lean --run` on 22
  cases (4 printed commands, 18 refusals with exit 2); every mutant applied to the printed
  commands (25 of 25 policy and mutant pairs); the Python payloads unconfined and under stand-ins;
  the Lean probe builds under a stand-in for the author policy; `shellcheck` clean.
- Not run anywhere yet, because `bwrap` is not installed where agents work and the session may not
  run a downloaded copy: the suite under real `bwrap`, the policies' `bwrap` inside the outer step
  (the comparator's `bwrap` already runs behind the same flags in CI, contract item 4), the nested
  call, `--disable-userns`, the process limit for a non-root caller, the vsock line on the runner,
  and the end-to-end accept.
  They run first in the PR's own `gate-tests` job, which installs the pinned bubblewrap, sets the
  AppArmor sysctl and runs every executable `gate/*-test.sh`. No `.github/` change.
- Since the second round (25ddbd4), `main` (4675634) changed 91 files under `gate/`, `.github/`,
  `docs/` and `statements.lock`, all by c452243. These lines still hold at 4675634:
  `runComparator` at `Accept.lean:364`, `endedJudged` at `:382`, the temp record at `:712`,
  `writeRecord` at `:695`, `namespaced` at `CheatsRun.lean:93-95`, `ciLine` at `Util.lean:286`,
  the bubblewrap steps at `.github/actions/setup/action.yml:40-45` and
  `.github/scripts/gate-tests.py:22`. The bubblewrap step of `ci.yml` moved from `:438-442` to
  `:497-501`. `gate/Main.lean` changed: the sketch's
  hunk there no longer applies with `git apply`, because its import context gained
  `MitosGate.LandClosesCli`, so the builder makes its three insertions by hand, next to the same
  anchors (`import MitosGate.CheatsRun`, the `land-answers` usage line and the `cheats` case),
  which are still there.
- The builder must redo: the two goldens and the refusals for the grafts; every graft probe and
  mutant, the environment, descriptor, pid-1, printed-command and trace probes and `no_exec_c`
  included; the root refusal in place of the base's "skip the process probes as root"; and the
  measurements of contract item 9.
- The second round of this file (#708 stopped at its round limit after its third verdict) changed
  the front step to `bash -p` and `exec -c` and added the environment, pid-1 and trace probes and
  `no_exec_c`. The third round fixes the three blocking points of the attack pass on the second
  round ([its findings on #664](https://github.com/kitimark/mitos/issues/664#issuecomment-7252561338)):
  descriptors 0 to 2 (the front step's check, the wrapper's pipes, four probe rows and
  `std_fds`), the traced pid 1 (the outer step in place of a Yama requirement, `no_outer`,
  `host_pid`), and the terminal and core lines (in-scope 8 and 11, out-of-scope 13). Its evidence
  is stand-ins plus source lines, not `bwrap` (Build notes).
- A second attack pass on the third round found one blocking point: `--unshare-net` does not
  scope AF_VSOCK, so in-scope 3 had a way past. The fix narrows in-scope 3 to the socket families
  a network namespace scopes, adds out-of-scope 15, the closing note of the threat model, plan
  line 5 and the vsock probe row. Its minor points are folded in too: a closed descriptor 2, the
  named FIFO and socket kinds the front step lets through, reading back an output pipe, the
  signal mask, the `no_outer` and `--cap-add` skip rules, the probes' standard input, how a
  mutant is made, the `LEAN_PATH` rule, and the cited lines.

## Plan lines this design changes

Each is a line for the next plan PR, which the owner lands before the build. The default is what
the build follows. The rule that leaves each to the owner is "Agent rules and plans" (`plan/` is
his), unless the line says more.

1. **The mechanism** (`plan/phase-3.md:237`, and the Owns cell `:337`): "on `namespaced`
   (`unshare`) and `prlimit`" becomes "on one `unshare` around the sandbox (the flags of
   `namespaced`), the pinned `bwrap` and `prlimit`; `namespaced` stays unchanged", and the Owns
   cell drops "`namespaced` in `gate/MitosGate/CheatsRun.lean`". Default: `bwrap` behind
   `unshare`. Also by "Trust infrastructure", because it is what the gate trusts.
2. **What the author may write** (`:159-161`, and exit criterion 4 at `:41-43`): "the plugin file,
   its record and a scratch directory" becomes "its record folder and a scratch directory". The
   plugin file is read-only inside, and the agent edits it outside. Default: yes, because it is
   tighter.
3. **"Time and memory limits"** (`:161`, `:43`) are per process. Whole-tree memory is not bounded
   (a cgroup cap is a follow-up in the Gate architecture milestone). Default: say "per-process".
4. **Authors run as a normal user** (the author brief, `:418`). For uid 0 the process limit does
   not apply, and this design refuses a root caller. The agent containers here run as root. No
   host setting beyond unprivileged user namespaces is needed, so a normal user there can run the
   author entry (the wrapper until #1010). Default: the brief says "as a normal user", and P3-013's design says how its author
   session gets one. Also by "Outside the repo", because the environment is his.
5. **Socket families a network namespace does not scope** (out-of-scope 15): either the hosts
   that run authors have no vsock transport, or a later row adds a seccomp filter
   (`bwrap --seccomp FD`, `bubblewrap.c:356`, `:2191`, applied at `:3369`, read in the 0.9.0
   source, not run) that refuses every socket family but AF_UNIX, AF_INET, AF_INET6 and
   AF_NETLINK. Default: the filter, as its own follow-up row in the Gate architecture milestone,
   with `vsock.sh` and `vsock.out` as evidence. That row also decides how the filter's descriptor
   reaches `bwrap`, because the front step closes every descriptor above 2. Until it lands, the
   policies do not stop vsock (the threat model's closing note). Also by "Outside the repo" for
   the hosts, and by "Trust infrastructure" for the filter, which changes what the gate trusts.

## Root defaults

These are the root's calls. No rule leaves them to the owner, and none is an owner ruling.
- The limit numbers in contract item 9, re-measured in CI as it says.
- The probe list and the 24 mutants.
- Four commits, in the base's order.
- The task file name `tasks/P3-003-sandbox.md`.
- Not taken from candidate 2: moving `namespaced` into `Sandbox.lean` (nothing reuses it), a
  separate `SandboxCli.lean` (the cli stayed in `Sandbox.lean`, inside the Owns cell, until
  the sandbox-in-Lean design's PR3, #1010, added `SandboxCli.lean` for the author entry),
  `RLIMIT_DATA` (it does not count shared mappings), and exit 1 against exit 2 for refusals (one
  exit 2 with empty standard output is enough).
- A path through a symlink is refused, not resolved. The threat model refuses it, and a refused
  path cannot point a bind somewhere the caller did not name.
- The tools are fixed constants at `/bin/bash`, `/usr/bin/unshare`, `/usr/bin/timeout`,
  `/usr/bin/bwrap` and `/usr/bin/prlimit`, checked by `Sandbox.spawn` (`checkedArgv` until #1011,
  the cli until #1010), not looked up. The `PATH` of the caller cannot choose them.
- The front step is bash, at the very front, so the outer step, `timeout` and `bwrap` inherit no
  extra descriptor either, and, through `exec -c`, no variable of the caller. It runs with `-p`,
  because under plain `bash -c` an exported function named `exec` or `[`, or
  `SHELLOPTS=noglob`, kept descriptors 9 and 12 open, and `BASH_ENV` ran its file (stand-in run).
- `--clearenv` stays behind `exec -c` as a second layer, pinned by the `no_exec_c` run, rather
  than dropped so that each flag has a mutant of its own.
- The outer pid namespace, not a Yama requirement, stops a command that traces pid 1. It needs no
  host setting, so the author entry and the suites run the same in CI and in an agent container with no
  Yama; it holds in the stand-in (the trace leaves a survivor without it and nothing with it); and
  it adds `/usr/bin/unshare`, which CI already runs through `namespaced`. A Yama requirement would
  have refused every host without Yama, the agent containers here included, and would have been
  the owner's call ("Outside the repo"). The trace probe gets a mutant, `no_outer`.
- The outer step goes before `timeout`, so `timeout` is the pid 1 whose exit ends the namespace,
  and the command cannot see or signal `timeout` (the printed-command probe).
- The outer step names `/usr/bin/unshare` and the flags of `namespaced` itself, rather than
  calling `namespaced`, which returns the bare name `unshare` for a `PATH` lookup (contract item
  2). `CheatsRun.lean` stays unchanged.
- Until #1011 the front step refused a bad descriptor 0, 1 or 2 rather than replacing it with
  `/dev/null`, so that a caller that handed a file or a terminal found out, and the printed
  command never wrote to a file the caller did not mean as output. It exited 125, as `timeout`
  does when it fails itself (`timeout --help`). The owner's call 3 on the sandbox-in-Lean design
  (9 Dec 2026) replaced this default: `Sandbox.spawn` hands the command `/dev/null` and two new
  pipes whatever the caller holds, so the caller's descriptors never reach it, and the 22 checks
  that expected the refusal expect the payload's `blocked` (contract item 3).
- The launch never hands the command a terminal (the front step refused one until #1011, and
  `Sandbox.spawn` replaces descriptors 0 to 2 since then), so in-scope 11 covers settings and
  window size as well as TIOCSTI. The terminal probe opens `/dev/tty` instead of trying TIOCSTI,
  so it does not depend on the kernel's `dev.tty.legacy_tiocsti`.
- The author entry (the wrapper until #1010) pipes the command's standard output and error rather
  than refusing a caller whose own are a file or a terminal, because an agent's shell may hand
  either.
- A `:` is refused in all four author paths, not only in the toolchain's, because one rule is
  simpler to check and the list of `--lean-path` would split at it too.
- The session keyring is out of scope with a caller duty, not stopped, because no tool of the
  printed command makes a new session keyring.
- `--kill-child` stays without a mutant (see the mutant notes).
- vsock stays out of scope in this row, with no seccomp filter here: the filter is its own row
  (plan line 5), and the threat model says plainly that the policies do not stop vsock until it
  lands. The vsock probe is a `note` line that the suite does not count, because no flag of
  either policy stops it, so it has no mutant and no expected result to judge.
- In-scope 3 names the abstract Unix sockets, which the network namespace scopes, and the view
  for the named ones, because a named socket is reached through its file, which a network
  namespace does not scope.
- Until #1011 a closed descriptor 2 exited 125 with no line, rather than the step opening
  something on 2 to carry the line, because the step opens nothing. `Sandbox.spawn` now puts a
  pipe there.
- The gate binary's bind is derived from the repo, so the author entry takes no option for it.
- The write-the-checkout probe targets `<workspace>/Plugins/`, because the rest of the checkout is
  not in the view now. A separate probe reads `.git/HEAD` to show the narrower read set.
- The nested-remount probe uses the workspace bind and the `repo_writable` mutant, and the
  worker-inside-author probe runs `/usr/bin/true`, because `/bin/true` is not its own real path on
  a merged-`/usr` host.
- #1011's calls where the sandbox-in-Lean design (`DESIGN.md` §5 to §9) said otherwise or said
  nothing:
  - A mutated command starts as #988's script started it, with the probe's environment and a
    session of its own (`Start.vector`), not through `spawnArgs` with `.inherit` for `std_fds`
    (§7). `spawnArgs` clears the environment, so `no_exec_c` and `no_clearenv` would no longer
    hand `bash` the canary, and #988's mutant runs stay as they were. `std_fds` is that start of
    the unedited command, behind the caller.
  - `mitos-gate sandbox author` keeps its own root refusal (`Sandbox.euidOf`) before it makes a
    scratch directory, though `Sandbox.spawn` refuses root too (§6 had it from `spawn` alone), so
    a root caller leaves nothing behind. `Suite.SandboxAuthor`'s root case checks that no scratch
    directory appears.
  - No `rfl` equation for each case of `Bind.args` (§5): the goldens of `Suite.SandboxArgv` pin
    every bind's flags.
  - `spawnArgs_env` also states `setsid = false`, so that a flipped `setsid`, which no probe sees,
    fails the build.
  - The new probe `Lean's leftover descriptor` shows that the closer closes the `/dev/null` that
    `IO.Process.spawn`'s own `.null` leaves (§9 left this to the 15 `built=` cheat cases). Those
    cases show that a launch from such a process starts and judges as before; they cannot show
    that the leftover is closed, because no reader's result depends on it.

## Build notes

### Defensive configuration implementation

This is the record of #795; #1010 replaced its printer and wrapper with the author entry of
contract item 7, and #1011 the front step's root and descriptor checks with `Sandbox.spawn`
(contract items 3 and 4). The author and worker policies shared a NUL-delimited printer. The CLI checks the four author
directories, the derived bind sources, existing scratch children, the worker executable's file
kind and the fixed tool paths. The wrapper builds the gate in the checkout and checks the
printer's exit status before reading its arguments. It resolves directory inputs with
NUL-terminated output and removes exactly one newline from Lean's toolchain prefix before validation. It keeps the allocated scratch
directory and removes its private argument file before launch.

The worker's root working directory is represented by `none` in `Policy.cwd`. This keeps the
root out of the public bind-path type. The workspace must be a strict descendant of the repo.
The front step also refused uid 0 when invoked directly (until #1011), checks
descriptor-directory access, requires numeric descriptor entries and checks that closing
descriptors succeeds. It uses Bash's descriptor-variable
redirection. No optional Lean search path was added.

`gate/sandbox-test.sh` compared the complete emitted vectors at the CLI, including the front
step, argument boundaries, default limits and both views. Since #932 `Suite.SandboxArgv` compares
them, through `Sandbox.argv`, and until #1010 the printed stream through `Sandbox.cli`; the goldens stay
fixtures in place of duplicating them in `Sandbox.lean`. The compiled fixture also checks NUL rejection and missing, nonregular and regular tools.
The compiled guards cover path syntax, component
prefixes, argument preservation, timeout bounds and serialization. The two proofs reuse
`List.splitOn_intercalate` and `List.find?_eq_none` and have an axiom scan.

The fixture creates empty files and directories. The launch checks' terminal and private pipes
are `Suite.SandboxProbes`'s now (`host.py terminal0`, `Fx.launch`). Until #1010 the wrapper tests used the real
printer and stand-ins for the build and toolchain discovery. They stop on refusals. There is no
plugin in the fixture. The separate independent verification
for #664 still included the named boundary probes and all 24 removal variants in the design,
successful nested launches, ToyRequire in both modes, and the peak address-space and export
measurements; the [enforcement probes](#enforcement-probes) below are those. No enforcement result
or limit calibration is inferred from the printed argv.
The closed threat model and its AF_VSOCK limitation above still apply.

On the non-root Cloud host, `lake build` completed 1410 jobs. The smoke suite reported 102 passed,
0 failed, and the imports suite reported 64 passed, 0 failed. A separate fresh-directory smoke
printed the worker vector for a private copy of `/usr/bin/true` with a 3-second cap. With an empty
environment, null stdin and private pipes, the printer exited 0. The full command exited 1 at
`unshare: cannot open /proc/self/uid_map: Read-only file system`, before launching the program.
The host had bubblewrap 0.12.0; the repository CI installer pins 0.9.0-1ubuntu0.3 or accepts
a newer installed version. Independent verification needs a supported non-root Linux runner.

### Prior design evidence

The sketch is not in the repository; the builder's brief names where it is. The sketch has no
front step and no outer step (grafts), so the descriptor check, `-p`, `exec -c`, `unshare`, the
descriptor, pid-1, printed-command and trace probes, `std_fds`, `no_outer`, `host_pid` and
`no_exec_c` are not in it either.

The evidence for the second and third rounds of this file is stand-ins plus lines of the
bubblewrap 0.9.0 source, not `bwrap`, which is not installed where agents work. The cited lines
are upstream 0.9.0's. The pinned package is Ubuntu's 0.9.0-1ubuntu0.3, and its patches were not
read. Each stand-in's script and output sit together in the folder the builder's brief names, by
base name.

The third round's stand-in is `chain.sh`, the printed command's shape, run as uid 1000: the front
step, `/usr/bin/unshare` with the outer step's flags, `/usr/bin/timeout`, a Python model of
`bwrap` (`bwrap_model2.py`), `/usr/bin/prlimit` and the payload. The model does what the 0.9.0
source says `bwrap` does with descriptors, namespaces, the session and the parent-death signal. It
opens `/proc` at the lowest free descriptor before the namespaces (`:2818`) and an event
descriptor (`:2832-2836`), and makes a user, a mount and a pid namespace. Its monitor closes every
extra descriptor but the event descriptor and has no SIGTERM handler (`:490-584`). Its pid 1 drops
its capabilities, closes the extra descriptors, sets its parent-death signal and reaps every child
before it exits (`:3317-3341`, `:592-650`). The command closes the `/proc` descriptor and sets its
own parent-death signal (`:3347-3362`). The model builds no view. This kernel has no Yama
(`/proc/sys/kernel/yama/ptrace_scope` is missing), and the container runs Ubuntu 24.04 with
util-linux 2.39.3. `all.sh` runs every stand-in below in turn, each as pid 1 of a pid namespace
of its own with its own `/proc`, so a stand-in's cleanup reaches only the processes it started,
and no stand-in kills a process by a name.

- Descriptors 0 to 2 (`run3.sh` section A, `run3.out`). With the second round's front step
  (`std_fds`): a closed descriptor 0 printed `open pid1-fd0-dir`, because pid 1 kept the model's
  `/proc` descriptor there. Here that is the outer namespace's procfs: through it the payload read
  the command line of `timeout`, its pid 1, while that process's root and working directory gave
  EACCES (`dbg.sh`, `dbg.out`). A regular file as 0 printed
  `open pid1-fd0-file own-fd0-file-read own-fd0-file-write`. A log opened for append as 1 and 2
  was reopened for reading and for writing. A pty as 0 printed `open own-fd0-tty-winsize`. With
  this round's front step each of these exited 125 with the `sandbox: descriptor N` line and ran
  no payload, and the log kept only its earlier line and that line. With descriptor 2 closed
  instead, `std_fds` printed `open pid1-fd2-dir`, and this round's front step exited 125 with no
  line. That case runs `chain.sh` as `-c` text, because run as a script with 2 closed, its own
  bash left the script file open on 2. One end of a socket pair, a listening TCP socket, the read
  end of a named FIFO, or `/dev/null`, as 0 started under both front steps, and the payload
  printed `blocked`. This corrects the second round's
  note, which said pid 1 closes the `/proc` descriptor in every case: pid 1 closes only the
  descriptors above 2 (`:413-428`, `:3330-3338`), and `bwrap` opens that one at the lowest free
  number (`:2818`).
- The wrapper's pipes (`wrap.sh`, `wrap.out`). With regular files as the caller's 1 and 2, the
  printed command exited 125. Through the wrapper's two pipes and `/dev/null` it ran: the
  descriptor payload printed `blocked`, a command that exits 3 gave 3, and a loop gave 124 at a
  3 s limit. A payload that reopens its descriptor 1 for reading through `/proc/self/fd/1` read
  0 bytes back through the wrapper's pipes. On a pipe that the caller shares, where the caller
  wrote `CALLER-LINE` before the printed command started and the reader started 2 s later, it
  read those 12 bytes back, and the reader got only the payload's own line.
- The time limit and the pid namespaces (`run3.sh` section B), each run with a 3 s limit and
  checked 8 s after its start. Under the policy's layout (the outer step, `--die-with-parent`,
  `--unshare-pid`) every probe exited 124 or 0 and left nothing, the trace included: the payload
  attached to pid 1 and made it clear its parent-death signal, and nothing was left. Without the
  outer step (the second round's layout, and `no_outer`), the trace left a survivor, while the loop, the
  orphan and the same run without the trace left nothing. Under `no_die` every probe left a
  survivor. Under `no_pid` the attach gave `blocked 1`, nothing was left, the command saw
  `/usr/bin/timeout` as its pid 1 (root link EACCES), and the printed-command probe printed
  `open /usr/bin/timeout`; the host sleeper gave `blocked 3`. Under `host_pid` the orphan left a
  survivor, the host sleeper (uid 1000) gave `open`, and the printed-command probe printed
  `open /usr/bin/unshare`. Under the policy the host sleeper and the printed-command probe gave
  `blocked 3`.
- `--kill-child` (`killchild.sh`, `killchild.out`). With a 20 s limit, a kill of `unshare` 1.5 s
  after the start left no process of the run 1 s later. Without `--kill-child` it left 4, and the
  last of them ended 20 s after the start, at the time limit.
- The controlling terminal (`run3.sh` section C). With a pty as the caller's controlling terminal
  and pipes and `/dev/null` as 0 to 2, `/dev/tty` gave `blocked 6` (ENXIO) after the model's
  `setsid`, and opened, with its window size changed, without it.
- Exit codes and limits (section D, and `fail.sh`, `fail.out`). A command that exits 3 gave 3; one
  that kills itself with SIGKILL gave 137. Raising `RLIMIT_CORE` under `--core=0:0` gave
  `ValueError: not allowed to raise maximum limit`. With the caller's hard `RLIMIT_AS` at 4 GiB,
  `prlimit --as` of 6 GiB printed `prlimit: failed to set the AS resource limit: Operation not
  permitted` and exited 1. In a user namespace whose `max_user_namespaces` is 0, the outer step
  printed `unshare: unshare failed: No space left on device` and exited 1. A key that the caller
  put in its session keyring was readable to the command (`open keyring-secret`).
- The environment (`trace-env.sh`, `strace.out`, `getenv.out`). `strace -f` of the chain under a
  caller environment that holds a canary: the front step got 4 variables, the canary included;
  `unshare`, `timeout` and the model each started with none; `prlimit` and the payload started
  with `PWD` only, which the model sets. An `LD_PRELOAD` logger of the `getenv` calls a program
  makes itself: `unshare` and `timeout` read no variable, and `prlimit` read only
  `LIBSMARTCOLS_DEBUG`. Inside a policy, `prlimit` gets only what `bwrap` sets. Read in the 0.9.0
  source, not run: in `bubblewrap.c` and `utils.c`, `bwrap` reads only `HOME` (`:3292`), when
  there is no `--chdir` and the old working directory is not in the view.
- vsock (`vsock.sh`, `vsock.out`). This kernel has a vsock transport loaded. As uid 1000
  outside, a vsock listener bound a free port and a TCP listener bound one on 127.0.0.1. A
  process of uid 1000 then made a new user and network namespace itself, with
  `unshare(CLONE_NEWUSER | CLONE_NEWNET)` in place of `--unshare-user` and `--unshare-net`, and
  brought `lo` up, as `bwrap` does (`loopback_setup`, `:3047-3048`, read in the 0.9.0 source,
  not run). Its only link was `lo`. `socket(AF_VSOCK, SOCK_STREAM)` opened, a bind on the vsock
  listener's port failed with EADDRINUSE, a bind on a free vsock port worked, and a TCP connect
  to the TCP listener's port failed with ECONNREFUSED. It connected to no vsock address.
- The peak address space (`vmpeak.sh`, `vmpeak.out`), on the caller's side as uid 1000.
  `/proc/1/status` of a root process gave its `VmPeak`, and its `maps` gave EACCES. A sampler
  that read `VmPeak` every 0.2 s read the payload that held a 300 MiB mapping for 1 s 10 times,
  at 315 MiB at most. A payload that made ten children in turn, each holding 300 MiB for 10 ms,
  and then slept 1 s, was read 5 times, at 15 MiB at most, and none of the children was read.

From the second round's stand-in, which ran `timeout` and then `unshare` in place of `bwrap`, and
which this round's results do not change:
- The environment probe, the same for both policies: the front step at 26fcd70 printed `open 1`
  (the canary in pid 1 and not in the command); the policy printed `blocked HOME LAKE_NO_CACHE
  PATH PWD TMPDIR` (author) and `blocked PWD` (worker); `no_exec_c` printed `open 1`;
  `no_clearenv` printed `open 1 self`; `--clearenv` dropped alone printed the policy's line. The
  front step at 26fcd70 passed the canary to `timeout` (`strace`).
- Descriptors 9 and 12 that the caller opened: `blocked 9` under the front step at 26fcd70 and
  under this one, `open` with no front step (`fds`). Under plain `bash -c`, an exported function
  named `exec` or `[`, or `SHELLOPTS=noglob`, kept both open, and `BASH_ENV` ran its file. Under
  `bash -p` none did. `GLOBIGNORE`, `IFS` and `POSIXLY_CORRECT` changed nothing under either.
- pid 1: an eventfd that pid 1 held did not reopen through `/proc/1/fd` (ENXIO, kernel 6.18). The
  pid-1 probe printed `blocked 2`, and `open root cwd` for a secret it could read. Read in the
  0.9.0 source, not run: in `bwrap`, pid 1 forks after the second `pivot_root` and the `chdir`
  (`:3196`, `:3280`, `:3317`), so its root and working directory are the view's.
- `no_pid`: in a new user and mount namespace with no pid namespace, a new procfs mount was
  refused and a recursive bind of the host's `/proc` worked. With a pid namespace both worked.
  That is the kernel side of `bubblewrap.c:1241-1258` (read in the 0.9.0 source, not run).

The build's first CI run must show each of these under the pinned `bwrap` behind the outer step:
that `bwrap` starts inside it; the descriptor refusals and `std_fds`; the environment lines of
both policies and of `no_exec_c` and `no_clearenv`; the pid-1, printed-command and trace probes
with `no_pid`, `host_pid` and `no_outer`; the controlling-terminal probe; the `caps` line; the
runner's Yama value; the vsock `note` lines; every skip; and that `no_pid` starts.

### Enforcement probes

The probes below run as `Suite.SandboxProbes` of `lake test`, no longer in part 2 of
#988's script. The suite keeps every probe and mutant name and every expected line; it
runs the payload (`gate-test/fixtures/sandbox/payload.py`, #988's text) under the command that
`Sandbox.argv` gives, started by `Sandbox.spawn` since #1011, so a `skip` line below is a case named `<probe> (skipped: <reason>)` that
passes, and a `note` line is a case named `note ...`. A root caller, a tool missing at its fixed
path and a host where the printed command of `/usr/bin/true` does not exit 0 fail the suite, each
with a case that names the cause, and a run that passes its time limit fails its case. The
five tool refusals and the end-to-end accept below run `mitos-gate sandbox author`, so they are
cases of `Suite.SandboxAuthor` (#1010).

`Suite.SandboxAuthor` also holds the wrapper's checks of part 1, named `author …` where they were
`wrapper …`, and the cases #1010 added for contract item 7: a toolchain prefix and a default
scratch directory reached through a link (each reaches `authorPolicy` as its real path), a
relative `--scratch` taken from the repository, a `lean --print-prefix` that fails or runs outside
the repository (the stub exits 65 there), `sandbox argv` refused, and a caller whose descriptors
0 to 2 are a regular file and two logs (the command still starts, with its output on the error
log and nothing on the output log). The root case runs under `unshare --user --map-root-user`, so
it runs for every caller. Since #1011 it also requires that no scratch directory appears, because
the entry refuses root before it makes one, and the tool cases are named `launch refuses a missing
<tool>`, because the refusal is `Sandbox.spawn`'s.

#1010's local runs (uid 30033 in a 4-core VM with kernel 6.18, bubblewrap 0.9.0, util-linux 2.39.3,
one run each): `Suite.SandboxAuthor` 27 passed, 0 failed in the lean-tests lane's `lake test`, and
alone, before its linked-`TMPDIR` case, 26 passed in 3 min 43 s. The lone run's `note` lines gave `VmPeak`
`lake` 9752 MiB (resident 846 MiB), `lean` 8156 MiB, `leanchecker` 3440 MiB and `mitos-gate`
4874 MiB in both modes, and a largest scratch file of 22005718 bytes. 39 one-line mutants of `SandboxCli`, `checkedArgv`,
the author policy's nesting and the suite's judges: 14 red at build, 22 red at run, 3 unpinned
(the `none` user id branch, the time-limit line and the copy error), each listed in the PR body.

#1011's local runs (the same VM and user, Lean 4.36.0, one run each):
- `Suite.SandboxProbes` 181 passed, 0 failed, in about 75 s. #1010 had 174: the leftover
  probe adds six cases and the launch fixture's own case one, and `root launch refused` now runs
  in place of its skip.
- `Suite.SandboxAuthor` 27 passed, 0 failed, in 3 min 3 s alone. Its `note` lines gave `VmPeak`
  `lake` 9752 MiB (resident 864 and 867 MiB), `lean` 8156 MiB, `leanchecker` 3440 MiB, and
  `mitos-gate` 4874 MiB by default and 5520 MiB with `--paranoid`, against 16384 MiB, and a
  largest scratch file of 22005718 bytes.
- `Suite.SandboxArgv` 80 passed (the NUL refusal is new), `Suite.BuiltCheck` 35 (a reader that
  does not start is new) and `Suite.Audits` 35, each with 0 failed.
- 14 of the 15 cheat cases with a `built=` line, all but `plugin_meta_def`, behave as expected,
  in 3 min 6 s.
- The lean-tests lane, `lake test -- --jobs 4 --shard 0/1 --record-dir <fresh>` with
  `LAKE_NO_CACHE=1` and the build up to date, at 2b6ce230: 34 suites, 0 failed, in 16 min 42 s.
  The largest process's maximum resident set was 12163312 KiB (11.6 GiB), and the machine's
  memory in use was at most 11991008 KiB (11.4 GiB). Its `note` lines, which also count the
  other suites' processes, gave `mitos-gate` 5520 MiB by default and 4874 MiB with `--paranoid`,
  the other way round from the run alone.
- After the review's fixes (a `#guard`, two comments and one judge of `Suite.SandboxAuthor`),
  `lake test -- --jobs 1` with the five suites above: `Suite.Audits` 35, `Suite.BuiltCheck` 35,
  `Suite.SandboxArgv` 80, `Suite.SandboxAuthor` 27 and `Suite.SandboxProbes` 181 passed, 0
  failed, in 4 min 55 s, with `mitos-gate` at 4874 MiB in both modes; the same 14 cheat cases
  again as expected, in 4 min 54 s. `plugin_meta_def`, the 15th, run alone after the
  pre-PR review: `all 1 cases behave as expected` (full run `REJECTED@1`, comparator-only
  `REJECTED@2`), in 39 s.
- 46 one-line mutants of the new code and the suite's new judges, one of them on two lines: 29
  red at build, 16 red at run, and 1 that stays green. The one that starts `bash` without `-p`
  (`args` shifted by one) stayed green at first, because an empty environment makes `-p` a
  no-op; a `#guard` on `spawnArgs` now makes it red at build, by text, as `launchPrefix_head` and
  the goldens pin `-p` in the vector. The green one lets the author entry pass a status text with
  no user id, which `Sandbox.spawn` then refuses (#1010's survivor). With the close line of the
  closer deleted, or with `n > 2` made `n > 99`, `inherited descriptor` read `open 9 33` and
  `Lean's leftover descriptor` `open 15` under both policies. The 12 changed launch checks of
  part 1 each fail under `std_fds` (a case of the suite), and with each policy run of the
  descriptor section started as `std_fds` starts, exactly the 10 changed descriptor cases of
  part 2 failed.
- The root's review found that `Worker.launch` (P3-005) started `Sandbox.argv` with no root check
  once the front step's went, so `extract` ran the worker sandbox as root. `Worker.launch` now
  refuses for every reason of `Sandbox.refusals`, which `Sandbox.spawn` checks too. As root,
  `worker root launch refused` passes; with the refusal line deleted it fails with exit 0. As uid
  30033: `Suite.Extract` 118 passed (the root case and its pin are new), `Suite.SandboxProbes`
  181, `Suite.SandboxAuthor` 27, `Suite.SandboxArgv` 80, `Suite.BuiltCheck` 35,
  `Suite.Reachability` 32 and `Suite.Audits` 35, each with 0 failed.

The launch checks of part 1 of the script are cases of the suite too, under their old names
(`Fx.launch`): for each policy, a regular file on descriptor 0, 1 or 2 (`<policy> regular fd
<n>`), descriptor 0 or 2 closed (`<policy> closed fd <n>`) and a terminal on descriptor 0
(`<policy> terminal stdin`). Until #1011 each ended in the front step's refusal, exit 125, with
its `sandbox:` line unless descriptor 2 was closed. Since #1011 each runs the payload `std`
behind that caller, through the launch fixture, and passes when the payload prints exactly
`blocked` and exits 0 (with a file on descriptor 1, the file holds that line, because the fixture
copies its pipe there). The case `pin: every launch check fails when the start passes the caller's
descriptors on` runs all twelve under `std_fds` and requires twelve failures. `root launch
refused` runs the worker policy behind `unshare --user --map-root-user` for every caller, and
passes when `Sandbox.spawn` refuses with exit 125 and its `normal user` line. Until #1011 it ran
only as root, as in the script, and a normal user recorded
`root launch refused (skipped: runs only as root)`.

Part 2 of #988's script (its own Python program, sharing nothing with part 1) ran
the printed command under the real tools, as a non-root user, and printed one `ok <probe>: <the
payload's line>`, `bad` or `skip` line per check, the `note` lines, and a last line
`sandbox-test.sh: <n> ok, <n> bad, <n> skipped`. A root caller skipped the whole part with a line
that said so (the front step refused root, so nothing could run). The suite does the same checks
as cases, and `lake test` reports them.

- Every row of the probe table above is there: each attack prints its `blocked` line under the
  policy and `open` under its mutant, with the payload run by `/usr/bin/python3`'s real path. The
  24 mutants are one edit each of the argument list (`Mutant.apply`), but `std_fds`, which since
  #1011 edits the start and leaves the list as it is, and the suite fails when one is never
  applied. A 25th, `fds_loop`, drops only the loop that closes the descriptors above 2 from
  the front step. The inherited-descriptor probe (descriptors 9 and 33, opened on a secret by the
  caller) prints `open` under both `fds` and `fds_loop`, so the closing loop is pinned by its
  behaviour and not only by the golden text (#811, item 3). Without the front step, `bwrap` does
  not close them either. Since #1011 the probe `Lean's leftover descriptor` does the same for
  the `/dev/null` that `IO.Process.spawn` leaves open in the child (contract item 4), with no
  descriptor from the caller.
- The Lean probe builds run `lean` under the author policy on eight files in scratch: `Ok`
  elaborates, and `Read`, `WriteRepo`, `WriteOutside`, `Env` and `Socket` print `blocked` and
  print `open` under `see_outside`, `repo_writable`, `write_outside`, `no_clearenv` and `no_net`.
  `Memory` (twenty 1 GiB `ByteArray` capacities, none touched) dies out of memory and prints
  `open 20` under `no_as`.
  `Loop` exits 124 at `--seconds 3` and runs past the 12 s bound under `no_timeout`. These run the
  toolchain's `lean` as the attacker, to show what `bwrap` stops; no Lean check hangs on them.
  They are the `lean build:` cases of `Suite.SandboxProbes`.
- The worker runs the gate binary with no argument (exit 2 and `usage:`). `mitos-gate sandbox
  author` refuses each of the five tools when it is not a regular file, one run for each
  (`launch refuses a missing <tool>` in `Suite.SandboxAuthor`; `author refuses …` until #1011,
  and the printer's until #1010). The run makes a user and mount namespace with
  `unshare --user --map-current-user --mount --keep-caps`, binds `/dev/null` over the tool and
  runs the gate there, so the gate is not root and reaches the check. Without the tool check of
  `preflight` in `Sandbox.spawn` (`requireTool` in `checkedArgv` until #1011), or with it on four
  tools, those runs fail (#811, item 2).
- The end-to-end probe (`Suite.SandboxAuthor`) runs `mitos-gate sandbox author --scratch <dir>
  accept --workspace examples/acme --plugin ToyRequire --model Models.ToyRequire.model --keep`
  twice, the second time with `--paranoid`. Each
  run must print `VERDICT: ACCEPTED`, keep its judging directory under the scratch directory it
  was given, and leave `git status` of `examples/acme` as it was. It needed no `--lean-path`, so
  the optional author option of contract item 7 stays out, as the implementation record says.
  A sampler on the host side reads `VmPeak` and `VmHWM` of `lean`, `lake`, `leanchecker`,
  `lean4export` and `mitos-gate` every 0.2 s and the largest file in the scratch `tmp`, and records
  them as a `note` case.
- `skip` lines are the rules of "Notes for the builder": `no_core` when the host's hard core limit
  is 0, `caps` and `no_outer` when `bwrap` refuses `--cap-add ALL`, `no_outer` when the attach was
  blocked and Yama is on, and the `trace` probes off x86_64, because the payload patches x86_64
  registers.

First local runs (uid 999 in a 4-core VM with kernel 6.18, no Yama, bubblewrap 0.9.0-1ubuntu0.3,
util-linux 2.39.3; the sampler reads every 0.2 s): part 2 printed `158 ok, 0 bad, 0 skipped` in
3 min 42 s, and part 1 `118 passed`. The `note` lines were `yama ptrace_scope: none`, `vsock
author: open` and `vsock worker: open` (this kernel has a vsock transport, out-of-scope 15) and
the peaks below. The CI run's lines go here once there is one.

| Process | Peak `VmPeak` over four runs | Limit | Reads in the last run |
|---|---|---|---|
| `lake` | 10840 to 11928 MiB | 16384 MiB | 265 (default), 664 (`--paranoid`) |
| `lean` | 8158 to 9246 MiB | 16384 MiB | 16, 15 |
| `leanchecker` | 3440 MiB | 16384 MiB | 52, 57 |
| `mitos-gate` (accept, and gate 2's reader) | 4870 MiB | 16384 MiB (the reader's own limit too) | 194, 595 |

The largest file in the scratch `tmp` was 22005334 bytes against the 4 GiB file limit. At the
first design's 12 GiB, `lake`'s peak left 360 MiB, about 3%; at 16 GiB it leaves 4456 MiB. A
process that peaks between two reads is under-counted, so contract item 9's numbers still need the
CI run's peaks before anyone calls them settled (`revisit_when`).
