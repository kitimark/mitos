# tasks/P3-003-sandbox.md

phase: 3
goal: `mitos-gate sandbox argv author|worker` prints, one NUL byte after each argument, the one command that runs a program under the author or worker policy of gate/MitosGate/Sandbox.lean; gate/author-sandbox.sh runs accept under the author policy; and gate/sandbox-test.sh passes in CI, where each probe is stopped under its policy and gets through with its mechanism removed
statement: none in the lock (tooling task). Two gate theorems, Sandbox.render_splits and Sandbox.AuthorPaths.make_scratch_apart, with standard axioms only (the module's axiom scan)
touches: gate/MitosGate/Sandbox.lean (new); the `sandbox` case of gate/Main.lean with its import line and its usage lines; gate/author-sandbox.sh (new); gate/sandbox-test.sh (new); this file; ops/runs/<UTC date>/P3-003-builder-<attempt>.json
must_not_touch: gate/MitosGate/Accept.lean, gate/MitosGate/CheatsRun.lean, gate/MitosGate/Watch/, the other cases of gate/Main.lean, .github/, eval/cheats/, core/, examples/, statements.lock, models.lock, plan/, docs/, .claude/, CLAUDE.md, the root lean-toolchain, lakefile.toml and lake-manifest.json
checks: lake build (mitos-gate: the module's #guard cases, its two theorems and its axiom scan); lake exe mitos-gate imports; bash gate/imports-test.sh; shellcheck gate/author-sandbox.sh gate/sandbox-test.sh; bash gate/sandbox-test.sh in CI (the gate-tests shards run every tracked executable gate/*-test.sh, .github/scripts/gate-tests.py:22); the run-log check. No core, lock or cheat change, so lake check, lock --check and the cheat corpus run in CI as always
budget: 10 iterations · 4h wall · 1.5M tokens (no prior number: sandbox-test.sh runs only in CI, where bwrap is, and each gate-tests round is about 10 minutes from push to result)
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
  is the merged design. Where the synthesis and the base differ, the synthesis wins.
- The mechanism changes the plan's row text ("on `namespaced` (`unshare`) and `prlimit`"). That is
  the owner's call (plan line 1 below). If he keeps `unshare`, the fallback is candidate 2 with
  its four holes fixed first. `namespaced` stays in `gate/MitosGate/CheatsRun.lean`, unchanged.
- When the build may start: after the Phase 2 review (#702) and after the owner's word on plan
  line 1. The build PR is the owner's merge (`gate/`). It is trust-critical, so it gets two
  verifiers.

## Design
depth: build. In the base sketch, `Sandbox.lean` built with its `#guard` cases, both theorems and
the axiom scan, and the `mitos-gate` binary built with the new case. The cli ran on 22 cases. The
probe payloads ran unconfined and under stand-ins. The grafts below are not in the sketch.
`sandbox-test.sh` itself and the end-to-end accept need `bwrap`, so they run in CI only.

revisit_when: re-check after P3-005 merges (the worker protocol: pipes, the per-file `--seconds`,
the stdout cap) and after P3-006 merges (gate 7 starts the worker's `bwrap` inside the author
policy). Re-check the limit numbers after the first CI run of `sandbox-test.sh`, after the first
author run of P3-013, and after ML-C8a (#704) merges, because the `.olean` maps of Mathlib count
toward the address space.

modules: one topic per file. Line counts are the sketch's, before the grafts.
- `gate/MitosGate/Sandbox.lean`: the two policies as data, the one printer and `sandbox argv`.
  About 390 lines. Layout of `gate/MitosGate/CheatsRun.lean`: definitions with their `#guard`
  cases beside them, the cli last, the axiom scan at the end.
- `gate/Main.lean`: the import, the usage lines and one case. +8 lines.
- `gate/author-sandbox.sh`: the author's only way to run `accept`. About 60 lines. Layout of
  `.github/scripts/accept-plugins.sh`: `set -euo pipefail`, usage, one run.
- `gate/sandbox-test.sh`: the probes and their mutants. About 410 lines. Layout of
  `gate/lock-header-test.sh`: ok and bad counters, one helper per kind of check, a summary line.

types:
- `structure AbsPath where private mk :: parts : List String` (no `""`, `"."` or `".."` part)
- `AbsPath.parse : String → Except String AbsPath`; `AbsPath.path : AbsPath → String`
- `AbsPath.within`, `AbsPath.overlaps : AbsPath → AbsPath → Bool`
- `inductive Access | read | readIfThere | write`
- `structure Bind where path : AbsPath; access : Access`
- `inductive Nesting | sandboxes | refused`
- `structure Limits where seconds processes memory fileBytes : Nat`
- `structure Policy where private mk :: binds : List Bind; dirs : List AbsPath; env : List (String × String); cwd : AbsPath; limits : Limits; nesting : Nesting`
- `structure AuthorPaths where private mk :: repo toolchain workspace scratch : AbsPath`
- `AuthorPaths.make : AbsPath → AbsPath → AbsPath → AbsPath → Except String AuthorPaths`.
  It refuses `/` as repo or toolchain, a path under `/proc` or `/dev`, a control character in a
  path, a scratch directory that overlaps another bind or lies inside the repo (such as
  `<repo>/gate` or `<repo>/.git`, which no bind covers), and a workspace outside the repo.
- `AuthorPaths.fixedBinds`: the author's read set, as data. The system paths; `/etc`; the
  toolchain prefix; `<repo>/core/Mitos`; `<repo>/lean-toolchain`; the gate binary
  `<repo>/.lake/build/bin/mitos-gate` (derived from the repo, so the cli takes no new option); the
  workspace, read-only; `<workspace>/accepted`, writable. Not the whole checkout, and not `.git`.
  `accept` reads no more: the root `lean-toolchain`, `core/Mitos` (`coreFiles`) and the workspace
  (`mitosRoot` is `.`). Candidate 2 ran gates 0 and 1 with that set.
- `author : AuthorPaths → Policy`; `worker : AbsPath → Policy`
- `Policy.tighten : Policy → Nat → Except String Policy` (lowers `seconds` only)
- `argv : Policy → String → Array String → Array String`
- `render : Array String → String` (a NUL after each element)
- `cli : List String → String → IO UInt32`

statements:
- `theorem render_splits (h : ∀ x ∈ xs.toList, '\x00' ∉ x.toList) : (render xs).toList.splitOn '\x00' = xs.toList.map String.toList ++ [[]]`.
  A printed command reads back into exactly its arguments when none holds a NUL, which the cli
  checks.
- `theorem AuthorPaths.make_scratch_apart (h : make repo toolchain workspace scratch = .ok p) : p.scratch = scratch ∧ ∀ b ∈ p.fixedBinds, b.path.overlaps p.scratch = false`.
  An accepted scratch directory overlaps no other bind, so no write bind can shadow a read-only
  one.
- `#guard` cases: the two goldens, byte for byte; the scratch and workspace refusals (`/w`,
  `/w/mitos`, `/w/mitos/examples`, `/w/mitos/gate`, `accepted/x`, `/t`, `/t/lean/tmp`,
  `/usr/local/s`, `/`, a workspace outside the repository); the new refusals (`/` as repo or
  toolchain, a path under `/proc` or `/dev`, a control character); parse refusals (relative,
  trailing `/`, `..`, `//`) and round trips; `within`; `tighten` (3 ok, 301 and 0 refused, 540
  ok for the author); the `render` bytes; the flag parser (a repeated flag refused, the
  command's own flags kept after `--`).

reuse: `ciLine` (`gate/MitosGate/Util.lean`); `IO.FS.realPath`; the pinned bubblewrap that
`.github/scripts/install-bubblewrap.sh` installs in every CI job (the Ubuntu `.deb`
0.9.0-1ubuntu0.3, so `/usr/bin/bwrap`), with the AppArmor sysctl (`.github/workflows/ci.yml:438-442`
at 25ddbd4); util-linux `prlimit` and GNU `timeout` from the runner image; the gate-tests runner;
`examples/acme` and ToyRequire for the end-to-end probe; the axiom scan of
`gate/MitosGate/CheatsRun.lean`.

fixtures: the probes of `sandbox-test.sh`, by name, in the table under "The probes"; the 21
mutants named there; the Lean probe builds `Ok`, `Read`, `WriteRepo`, `WriteOutside`, `Env`,
`Socket`, `Memory`, `Loop`; the end-to-end ToyRequire accept, with and without `--paranoid`.

cut_line: ships the two policies, the printer, `sandbox argv`, `author-sandbox.sh` and the
probes. It leaves to deferrals a total memory cap, the worker's stdout cap and per-file time, a
check-matrix row, and a theorem for the `AbsPath` round trip.

deferrals:
- The cap on what the worker prints, and the per-file `--seconds`: to P3-005, which owns the
  worker protocol and measures the per-file time.
- A total memory cap for all processes of a sandbox (cgroup v2 `memory.max`, or a supervisor that
  reads RSS): to a follow-up issue in the Gate architecture milestone.
- A `docs/process.md` check-matrix row for `gate/sandbox-test.sh`, "when touching
  `gate/MitosGate/Sandbox.lean` or `gate/*sandbox*`": owner-kept, to the next rules batch.
- The theorem `(AbsPath.parse p.path).toOption = some p`: `#guard` cases now; to a follow-up that
  moves `parse` onto `String.split`, where Init's `String.toList_split_intercalate` proves it.
- The plan text of the mechanism and of what the author may write: to the owner (Plan lines).
- To P3-006: if the worker policy cannot nest inside the author policy (the nested probe below),
  the contract says so, and P3-006 plans for it.

owner_decisions:
- Settled by the plan (#616): the row's scope (`Sandbox.lean` states the `author` and `worker`
  policies as data and prints each as a command with `mitos-gate sandbox argv`;
  `gate/author-sandbox.sh`; the probes of `gate/sandbox-test.sh`; no plugin runs); class B.
- The plan's own default, which holds until he answers: question 8 (`:177`), author sessions keep
  their credentials, and only the Lean code is confined (`:161-162`).
- Not settled: the mechanism. The row text names `namespaced` and `unshare`; this design prints on
  `bwrap`. That is plan line 1 below.
- The root's defaults, not owner rulings, are in "Plan lines this design changes" and "Root
  defaults" below. An owner answer replaces a default.

mathlib: none. `gate/` may import only Init, Std, Lean and MitosGate until #595 step 6
(`plan/phase-3.md:206`). The two theorems are one step from core lemmas at v4.35.0:
`List.splitOn_intercalate` (`Init/Data/List/SplitOn/Lemmas.lean:211`) and `List.find?_eq_none`.
No hand proof restates a Mathlib lemma, and no theorem waits for step 6.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] run-log record written (ops/runs/)

## The contract later rows rely on

1. **The cli.** `mitos-gate sandbox argv author --repo <dir> --toolchain <dir> --workspace <dir> --scratch <dir> [--seconds N] -- <command> [arg]...`
   and `mitos-gate sandbox argv worker [--seconds N] -- <program> [arg]...`.
   - Exit 0: standard output holds the command and nothing else, each argument followed by one
     NUL byte.
   - Exit 2: standard output is empty, and standard error has one `sandbox: <reason>` line and
     the usage.
   - Each option at most once. `--seconds` only lowers the limit.
   - Every path must be absolute, must exist, and must be its own real path
     (`IO.FS.realPath p == p`). A path that goes through a symlink is refused, not resolved. The
     author's four are directories. The worker's program is a regular file, and the printed
     command runs it by that path.
   - `<workspace>/accepted` must be a directory whose real path is itself, so a symlinked
     `accepted` cannot bind its target writable.
2. **The tools have fixed absolute paths:** `/bin/bash`, `/usr/bin/timeout`, `/usr/bin/bwrap`
   and `/usr/bin/prlimit`. The caller's `PATH` never chooses them. The cli refuses, with exit 2,
   when one of them is not a regular file (links followed). It never searches `PATH`. CI's
   runner image and the pinned `.deb` give all four. A developer machine with `bwrap` elsewhere is
   refused, and the message names the path.
3. **In Lean**, `MitosGate.Sandbox`: `AbsPath.parse`, `worker`, `Policy.tighten`, `argv` and
   `render`. The constructors are private, so `author` and `worker` are the only policies, and a
   caller can change only the time limit, and only down. `argv` is pure and checks nothing about
   the host. A Lean caller (P3-005) must not run as root, must leak no descriptor, and must read
   the worker only through pipes with a cap.
4. **The printed command** is a fixed front step, then `timeout`, `bwrap` and `prlimit`. The
   front step is
   `/bin/bash -p -c 'for f in /proc/self/fd/*; do n=${f##*/}; if [ "$n" -gt 2 ]; then eval "exec $n>&-"; fi; done; exec -c "$@"' sandbox`.
   It closes every descriptor above 2 and starts `timeout` with an empty environment. It is bash,
   not sh, because dash refuses a descriptor above 9 in a redirection. `-p` keeps the caller's
   `BASH_ENV`, exported functions and `SHELLOPTS` from changing the step. `exec -c` keeps the
   caller's environment out of `bwrap` itself. Read in the 0.9.0 source, not run: `bwrap` stays in
   the sandbox as its pid 1 (`bubblewrap.c:3309-3341`), and `/proc/1/environ` shows the
   environment that `bwrap` started with, which `--clearenv` does not clear, because it only calls
   `clearenv()` in that process (`:2295-2297`). `--clearenv` stays as a second layer. Nothing
   after the front step reads an inherited variable: the three tools run by absolute path,
   `bwrap` reads only `HOME`, and only without `--chdir` (`:3277-3296`, read in the source, not
   run), and `prlimit` and the command get only what `bwrap` sets. The command exits with the
   command's own code. At the time limit it sends SIGTERM to the sandbox, SIGKILL 5 s later, and
   exits 124. When `bwrap` cannot start, it exits 1 with a `bwrap:` line on standard error. A
   caller treats that as no judgment, as `Accept.endedJudged` does for the comparator.
5. **The worker's view:** `/usr`, and `/bin`, `/lib`, `/lib64` and `/sbin` where the host has
   them, read-only; the program file read-only at its own path; a fresh `/proc` and `/dev`;
   nothing writable; no network but its own `lo`; no variable but `PWD=/`, which `bwrap` sets
   after the `chdir` (`bubblewrap.c:3297`, read in the 0.9.0 source, not run); `/` as the
   working directory; no capabilities (`--cap-drop ALL`); no user namespaces
   (`--disable-userns`); no core dump. Its input comes on standard input. Standard output and
   standard error must be pipes or `/dev/null`, because the worker may write no file of any
   size. The reader caps what it reads, because no rlimit caps a pipe.
6. **The author's view:** the worker's system paths, `/etc`, the toolchain prefix,
   `<repo>/core/Mitos`, `<repo>/lean-toolchain`, the gate binary and the workspace, read-only;
   `<workspace>/accepted/` and the scratch directory writable; empty `/home`, `/root`,
   `/run/user` and `/tmp` on a read-only root; no capabilities. The environment is exactly
   `PATH=<toolchain>/bin:/usr/bin:/bin`, `HOME=<scratch>/home`, `TMPDIR=<scratch>/tmp`,
   `LAKE_NO_CACHE=1`, as CI sets it, and `PWD=<repo>`, which `bwrap` sets (the same line, read in
   the source, not run). The working directory is the repo. It may make user namespaces, so
   `lake comparator`'s `bwrap` and gate 7's worker `bwrap` run inside it. The judging directory
   lands under `<scratch>/tmp/`.
7. **The wrapper.** `gate/author-sandbox.sh [--scratch <dir>] accept --workspace <dir> <accept option>...`.
   Paths are relative to the repository root. It refuses a root caller (exit 2, "run it as a
   normal user, not root") and a host without Yama's `ptrace_scope` at 1 or more (exit 2, item
   8). It builds `mitos-gate`, passes real paths (`pwd -P`, `realpath`) to the printer, prints
   the scratch directory on standard error, and exits with `accept`'s code, or 124 at the time
   limit, after the line
   `author-sandbox.sh: stopped at the author policy's time limit`. Without `--scratch`, it makes a
   new scratch directory under `${TMPDIR:-/tmp}` and keeps it, so the agent can read the kept
   judging directory. The base passed `LEAN_PATH` from `lake env printenv LEAN_PATH` through
   `/usr/bin/env`. That step goes if the end-to-end run in CI passes without it. If it must stay,
   the PR says why, and each `LEAN_PATH` directory joins `fixedBinds` as read-only data.
8. **The host** needs the four tools at their paths, unprivileged user namespaces, Yama's
   `kernel.yama.ptrace_scope` at 1 or more, and a caller that is not root. Read in the 0.9.0
   source, not run: `bwrap`'s pid 1 has the command's uid and no capabilities, and it is dumpable
   (`bubblewrap.c:945`, called at `:3259`, and `:3323`). So where Yama allows it, the command can
   trace pid 1 and clear the parent-death signal that `--die-with-parent` gives it (`:618`), and
   the sandbox then outlives the time limit (shown in a stand-in, Build notes). At 1, Yama limits
   an attach to the tracer's own children unless the tracer holds `CAP_SYS_PTRACE` (the comment
   in Ubuntu's `/etc/sysctl.d/10-ptrace.conf`). pid 1 is the command's ancestor, and the command
   holds no capability in the policy's own user namespace (in-scope item 9). `author-sandbox.sh`
   and `sandbox-test.sh` refuse a root caller and a host whose
   `/proc/sys/kernel/yama/ptrace_scope` is missing or 0. Ubuntu 24.04 sets 1 in that file, and
   the first CI run shows the runner's value. The agent containers here run as root, and this one
   has no Yama, so the suite runs in CI only.
9. **Limits** (per process):

   | Limit | Author | Worker |
   |---|---|---|
   | wall time | 540 s | 300 s, lowered per file by P3-005 |
   | tasks (`--nproc`) | 512 | 64 |
   | address space (`--as`) | 12 GiB | 6 GiB |
   | file size (`--fsize`) | 4 GiB | 0 bytes |
   | core (`--core`) | 0 | 0 |

   Memory is `RLIMIT_AS`, the only per-process limit that counts shared mappings. The numbers rest
   on one local run each (the `lean` frontend failed at 7 GiB and worked at 8; a compiled Lean
   program failed at 3 GiB and worked at 4; 4 cores). The first CI run of the end-to-end probe
   records the peak address space of each child (`lean`, `lake`, `leanchecker`, `lean4export`)
   and the size of the comparator's export file in `TMPDIR`, against the 4 GiB file limit. The
   builder writes both numbers and the margin into Build notes.
10. **Nesting.** The worker policy runs inside the author policy (gate 7 needs it). A probe shows
    it. If `--disable-userns` cannot work in that order, this item says so for P3-006, rather than
    P3-006 finding it out.
11. **The comparator's own `bwrap`.** Gates 2 to 6 run `lake comparator` in the judging directory
    (`runComparator`, `gate/MitosGate/Accept.lean:364` at 25ddbd4). Lake starts its own `bwrap`
    there (`Lake/CLI/Check.lean:167-195` in v4.35.0): `/` read-only, a tmpfs over `/home`, `/root`,
    `/run/user` and `/tmp`, `--unshare-all`, `--clearenv`, `--die-with-parent` and
    `--new-session`. That is Lean's code, and this row does not touch it. In CI's accept job
    nothing changes: `accept` runs on the runner as today. Under `author-sandbox.sh` the
    comparator's `bwrap` runs nested inside the author policy, which is why the author policy may
    make user namespaces, makes those four mount points, and sets `TMPDIR` inside scratch.

### The goldens

Each element is followed by one NUL byte, shown here as a space. The first line is the front step
of item 4, and `<step>` is its script, one element. This is the expected shape after the grafts.
The builder fixes the exact order in the `#guard` cases and keeps it.

The worker, for a program at `/j/.lake/build/bin/worker` with no argument:

```
/bin/bash -p -c <step> sandbox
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
--chdir /w/mitos -- /usr/bin/prlimit --nproc=512:512 --as=12884901888:12884901888
--fsize=4294967296:4294967296 --core=0:0 -- /w/mitos/.lake/build/bin/mitos-gate accept
```

### The refusals

A refusal prints nothing on standard output, one `sandbox: <reason>` line and the usage on
standard error, and exits 2. Examples from the base sketch's cli:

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
path under `/proc` or `/dev`, a control character, a scratch directory inside the repository,
and a missing tool.

## Threat model

This closed list goes in the build PR's body before its first review, as written here. An escape
in an in-scope class is blocking. An escape in a class the list rules out is minor, and its reply
quotes the list.

**In scope**, under either policy, for a caller that is not root, against any code the command
runs (Lean elaboration and `#eval`, Lake, the comparator, a compiled plugin, a shell, Python):

1. Reading a host file outside the view (author: the system directories, `/etc`, the toolchain,
   `core/Mitos`, `lean-toolchain`, the workspace, the gate binary; worker: the system directories
   and its own program), a read through an inherited descriptor, or through the root, the working
   directory or a descriptor of `bwrap`'s own pid 1 under `/proc/1`, included.
2. Writing outside `accepted/` and the scratch directory (author), or anywhere at all (worker):
   the checkout, the plugin file, the toolchain, `/usr`, `/etc`, the root of the view, `/dev`,
   `/dev/shm`, and a remount of a bind from a nested user namespace.
3. Any network: IP to any address, the host's loopback included, and abstract Unix sockets.
4. Reading the caller's environment, through `env` or any `/proc/*/environ`, `bwrap`'s own at
   `/proc/1/environ` included.
5. Running past the wall limit, or leaving a process behind: `setsid`, a double fork, ignoring
   SIGTERM, clearing the parent-death signal, the command's own or, by tracing it, that of
   `bwrap`'s pid 1.
6. Mapping more than the address-space limit in one process, private or shared.
7. Making more tasks than the process limit.
8. Writing a file larger than the file-size limit, or dumping core.
9. Holding a capability in the policy's own user namespace, or gaining one through a setuid or
   file-capability exec.
10. Seeing, signalling or tracing a host process, or using a host SysV IPC object.
11. Pushing keystrokes into the caller's terminal.
12. The worker only: making a user namespace.
13. The printer refuses: a path that is relative, has an empty, `.` or `..` part, is `/`, lies
    under `/proc` or `/dev`, or goes through a symlink; a scratch directory that overlaps another
    bind or lies in the checkout; a workspace outside the checkout; a raised limit; a NUL in an
    argument; a repeated or unknown option. The wrapper takes paths relative to the repository
    root and resolves each to its real path before it calls the printer (contract item 7). The
    wrapper refuses a root caller and a host without Yama's `ptrace_scope` at 1 or more.

**Out of scope:**

1. Bugs in the kernel, `bwrap`, `prlimit` or `timeout`, and side channels.
2. Memory and CPU of the whole process tree, memory held in tmpfs files, total disk use, and CPU
   or I/O share within the wall limit.
3. How much the command prints into a pipe. The reader caps it (P3-005).
4. The agent that calls the wrapper.
5. A root caller (refused, not defended), a caller that passes a wrong path on purpose, and a host
   without user namespaces (it fails closed).
6. World-readable host facts: `/proc` counters, host path names in `mountinfo`, and the contents
   of `/usr` and, for the author, `/etc`.
7. The comparator's own `bwrap` in the judging directory.
8. Other records already in `accepted/`. `accept-plugins.sh --record` and `extract` recompute them.
9. A process of the same host user racing the set-up.
10. The cheat runner's `namespaced`.
11. Nested user namespaces in the author policy as kernel attack surface.
12. The rest of what `bwrap`'s pid 1 shows the command: its command line at `/proc/1/cmdline`,
    which is the printed command from `/usr/bin/bwrap` on (the view's paths, the policy's
    variables and the command with its arguments, which the command sees anyway); its program at
    `/proc/1/exe`, which is `/usr/bin/bwrap`, a file of `/usr`; and its event descriptor, which
    carries pid 2's exit code to `bwrap`'s monitor outside and is not a host file
    (`bubblewrap.c:2834`, `:3330-3338`, read in the 0.9.0 source, not run).

### The probes of `gate/sandbox-test.sh`

Each probe is one Python (`python3 -I -c`, run by its real path) or Lean payload. It prints
`blocked <errno>` when the attack fails and `open ...` when it gets through. A probe passes when
the payload prints `blocked` under the printed command, and then `open` under the printed command
with its mutant applied. So a broken run cannot pass as "the attack got through". `allowed` lines
are what a policy must still let through. A write probe creates an empty file, so the worker's
0-byte file limit does not stop it, and the view alone must.

| Probe | Policy | Attack | Under the policy | Mutant (then `open`) |
|---|---|---|---|---|
| read outside | both | `open("$tmp/outside/secret")` | `blocked 2` | `see_outside`: add `--ro-bind` of the folder |
| read the checkout outside the read set | author | `open("$root/.git/HEAD")` | `blocked 2` | `see_checkout`: add `--ro-bind $root $root` |
| read the checkout | worker | `open("$root/lean-toolchain")` | `blocked 2` | none (the view) |
| inherited descriptor | both | the host opens fd 9 and one fd above 9 on a secret outside the view; the payload reads them | `blocked 9` | `fds`: drop the front step |
| `bwrap`'s pid 1 | both | read `$tmp/outside/secret` through `/proc/1/root` and through `/proc/1/cwd` and enough `..`; open each `/proc/1/fd/N` above 2 that links to a path | `blocked 2` | `see_outside` (`open root cwd`); for the descriptors none, because pid 1 closes them (`bubblewrap.c:3330-3338`, read in the 0.9.0 source, not run) |
| write the checkout | author | create `<workspace>/Plugins/<marker>` | `blocked 30` | `repo_writable`: the workspace's `--ro-bind` becomes `--bind` |
| nested remount | author | in a nested user namespace, remount the workspace bind read-write and create a marker | `blocked` | `repo_writable` |
| write outside | author | create `$tmp/outside/new` | `blocked 2` | `write_outside`: add `--bind` of the folder |
| write the root | both | create `/x` | `blocked 30` | `no_ro_root`: drop `--remount-ro /` |
| write `/dev/shm` | both | create `/dev/shm/x` | `blocked 30` | `no_ro_dev`: drop `--remount-ro /dev` |
| write scratch, accepted | author | create `$scratch/probe` and `accepted/.<marker>` | `open` (allowed) | |
| a file past the limit | author | write 1 byte at offset 4 GiB | `blocked 27` | `no_fsize` |
| one byte, worker | worker with `no_ro_dev` | write 1 byte to `/dev/shm/big` | `blocked 27` (the 0-byte limit behind the view) | `no_fsize` |
| core dump | both | raise `RLIMIT_CORE` | `blocked` | `no_core`: drop `--core=0:0` |
| environment | both | read every `/proc/[0-9]*/environ` it can see for the canary, and the keys of `/proc/self/environ` | `blocked` and the keys: author exactly `HOME LAKE_NO_CACHE PATH PWD TMPDIR`, worker exactly `PWD` | `no_exec_c`: exactly `open 1` (the canary in `bwrap`'s pid 1 and not in the command's own environment, which pins `--clearenv`); `no_clearenv`: `open 1 self` |
| TCP to the host | both | connect to a host listener on 127.0.0.1 | `blocked 111` | `no_net` |
| abstract Unix socket | both | connect to `\0<marker>-listener` | `blocked 111` | `no_net` |
| links | author | `socket.if_nameindex()` | `blocked lo` | `no_net` |
| signal the host | both | `kill(<host pid>, 0)` | `blocked 3` | `no_pid` |
| trace `bwrap`'s pid 1 | both | `ptrace(PTRACE_ATTACH, 1)` | `blocked 1` | none (the host's Yama, contract item 8) |
| SysV IPC | both | find a segment the host made with `ipcmk -M 4096` | `blocked` | `no_ipc`: drop `--unshare-ipc` |
| terminal | both | TIOCSTI into the caller's pty | `blocked` | `no_session`: drop `--new-session` |
| capabilities | both | the five `Cap*` sets of `/proc/self/status` are zero and `NoNewPrivs` is 1; `mount -t tmpfs t /tmp` and `hostname probe-x` fail | `blocked` | `caps`: `--cap-drop ALL` becomes `--cap-add ALL` |
| user namespace | worker | `os.unshare(CLONE_NEWUSER)` | `blocked 28` | `no_disable_userns` |
| user namespace | author | the same | `open` (allowed) | |
| Lake's nested call | author | `bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --dir /tmp/home --dev /dev --proc /proc --clearenv --unshare-all --die-with-parent --new-session -- /bin/true` | exit 0 (allowed) | |
| worker inside author | author | print the worker command for `/usr/bin/true` and run it | exit 0 (allowed) | |
| memory | both | `mmap` of the limit plus 1 byte | `blocked 12` | `no_as` |
| memory, allowed | both | `mmap` of 64 MiB | `open` | |
| processes | both | fork until 16 past the limit | `blocked 11 <n>` | `no_nproc` |
| time | both | `while True: pass` with `--seconds 3` | exit 124 in 3 to 10 s, nothing left | `no_timeout`: runs to the 12 s outer bound; `no_die`: a survivor |
| orphan | both | a child that calls `setsid` and sleeps | exit 0, nothing left | `no_pid`: a survivor |
| Lean builds | author | `lean` on `Ok`, `Read`, `WriteRepo`, `WriteOutside`, `Env`, `Socket`, `Memory`, `Loop` | `Ok` elaborates; the six attacks print `blocked` or die out of memory; `Loop` exits 124 | (the Python mutants cover the mechanisms) |
| worker runs Lean | worker | the gate binary with no argument | exit 2, `usage:` | |
| end to end | author | `author-sandbox.sh accept ... ToyRequire --keep`, then again with `--paranoid` | `VERDICT: ACCEPTED` both times; the judging directory under scratch; `git status` shows no changed record | |

The 21 mutants: `no_net`, `no_exec_c`, `no_clearenv`, `no_pid`, `no_die`, `no_timeout`,
`no_ro_root`, `no_ro_dev`, `no_disable_userns`, `no_as`, `no_nproc`, `no_fsize`, `see_outside`,
`write_outside`, `repo_writable`, `see_checkout`, `fds`, `no_session`, `no_ipc`, `caps`,
`no_core`.

- `no_exec_c` drops only `-c` from the front step, and `no_clearenv` drops both `-c` and
  `--clearenv`. No mutant drops `--clearenv` alone, because with `exec -c` `bwrap` starts with an
  empty environment, and a run without `--clearenv` prints the same line as the policy. The
  `no_exec_c` run pins `--clearenv` instead: there `bwrap` holds the canary, and the run must
  print exactly `open 1`. Without `--clearenv` it prints `open 1 self`.
- `no_pid` drops only `--unshare-pid`. `bwrap` still starts, because without a pid namespace
  `--proc /proc` binds the host's `/proc` instead of mounting a new one (`bubblewrap.c:1241-1258`,
  read in the 0.9.0 source, not run).
- Every other mutant leaves a command that `bwrap` 0.9.0 accepts (read in the source, not run): it
  edits only the front step or the arguments of `prlimit`, drops a flag that no other flag needs,
  adds a bind of a folder that exists, or changes a flag in place. `--disable-userns` needs
  `--unshare-user` (`:2725-2726`), which no mutant drops, and `--cap-add` is refused only in
  setuid mode (`:2710-2711`).

Notes for the builder:
- The Lean probe builds are exit criterion 4 as written: "a probe build is stopped when it opens a
  socket, writes outside the plugin file and its scratch directory, reads the caller's
  environment, loops, or passes its memory limit" (`plan/phase-3.md:41-43`). The criterion's
  words change (plan line 2), because `accept` writes `accepted/`.
- The Lake nested-call probe tells a nesting failure from an accept failure.
- `--record` on the committed ToyRequire record is a no-op write. Run it in the end-to-end probe
  only if it leaves `git status` clean.
- Unprivileged `bwrap` may already drop every capability, so `--cap-drop ALL` may change nothing
  that the probe sees. The `caps` mutant then uses `--cap-add ALL`. If `bwrap` refuses it for a
  non-root caller, the builder reports that, with `bwrap`'s message, and keeps the probe.
- The pid-1 and trace probes read `/proc/1` of the sandbox, where pid 1 is `bwrap` itself. The
  trace probe has no mutant in the printed command: only Yama stops it (contract item 8). On a
  host without Yama it prints `open`, and the stand-in showed what follows (Build notes).
- The runner kernel may disable TIOCSTI (`dev.tty.legacy_tiocsti`). Then the `no_session` mutant
  cannot print `open`. The builder reports that, and does not drop the probe.
- The core-dump mutant opens only when the host's hard core limit is above 0. CI shows it.

## Commit order

Each commit is green on its own.

1. `gate/MitosGate/Sandbox.lean` and the `sandbox` case, import and usage lines of
   `gate/Main.lean`, with every graft in the policies: the front step (`-p`, `exec -c`), the fixed
   tool paths, `--cap-drop ALL`, the narrower author read set, `LAKE_NO_CACHE=1`, the stricter
   path checks and the symlink refusal. Green: `lake build`, with every `#guard`, both theorems
   and the axiom scan, and `mitos-gate imports`. The module enters the build only through `Main`,
   so the two go together.
2. `gate/sandbox-test.sh` with every probe but the end-to-end one, and its root and Yama
   refusals. Green: the gate-tests shard in CI, and `shellcheck`.
3. `gate/author-sandbox.sh`, its root and Yama refusals, and the end-to-end probe in
   `gate/sandbox-test.sh`, with `--paranoid` and the peak address-space and export-file
   measurements. Green: the same.
4. This task file's Build notes (the measured numbers, and whether the `LEAN_PATH` step stayed)
   and the run-log file. Green: the run-log check.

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
  run a downloaded copy: the suite under real `bwrap`, the nested call, `--disable-userns`, the
  process limit for a non-root caller, and the end-to-end accept. They run first in the PR's own
  `gate-tests` job, which installs the pinned bubblewrap, sets the AppArmor sysctl and runs every
  executable `gate/*-test.sh`. No `.github/` change.
- Since 2070951, `main` (25ddbd4) changed only `tasks/510-*` and `ops/runs/`. So the sketch still
  applies, and these lines still hold at 25ddbd4: `runComparator` at `Accept.lean:364`, the temp
  record at `:712`, `writeRecord` at `:695`, `namespaced` at `CheatsRun.lean:93`, the bubblewrap
  steps at `ci.yml:438-442` and `.github/actions/setup/action.yml:40-45`, and
  `.github/scripts/gate-tests.py:22`.
- The builder must redo: the two goldens and the refusals for the grafts; every graft probe and
  mutant, the environment, pid-1 and trace probes and `no_exec_c` included; the root and Yama
  refusals in place of the base's "skip the process probes as root"; and the measurements of
  contract item 9.
- The second round of this file (#708 stopped at its round limit after its third verdict) changed
  the front step to `bash -p` and `exec -c` and added the probes and the mutant above. Its
  evidence is a stand-in plus source lines, not `bwrap` (Build notes).

## Plan lines this design changes

Each is a line for the next plan PR, which the owner lands before the build. The default is what
the build follows. The rule that leaves each to the owner is "Agent rules and plans" (`plan/` is
his), unless the line says more.

1. **The mechanism** (`plan/phase-3.md:237`, and the Owns cell `:337`): "on `namespaced`
   (`unshare`) and `prlimit`" becomes "on the pinned `bwrap` and `prlimit`; `namespaced` stays
   unchanged", and the Owns cell drops "`namespaced` in `gate/MitosGate/CheatsRun.lean`".
   Default: `bwrap`. Also by "Trust infrastructure", because it is what the gate trusts.
2. **What the author may write** (`:159-161`, and exit criterion 4 at `:41-43`): "the plugin file,
   its record and a scratch directory" becomes "its record folder and a scratch directory". The
   plugin file is read-only inside, and the agent edits it outside. Default: yes, because it is
   tighter.
3. **"Time and memory limits"** (`:161`, `:43`) are per process. Whole-tree memory is not bounded
   (a cgroup cap is a follow-up in the Gate architecture milestone). Default: say "per-process".
4. **Authors run as a normal user** (the author brief, `:418`). For uid 0 the process limit does
   not apply, and this design refuses a root caller. The agent containers here run as root.
   Default: the brief says "as a normal user", and P3-013's design says how its author session
   gets one. Also by "Outside the repo", because the environment is his.

## Root defaults

These are the root's calls. No rule leaves them to the owner, and none is an owner ruling.
- The limit numbers in contract item 9, re-measured in CI as it says.
- The probe list and the 21 mutants.
- Four commits, in the base's order.
- The task file name `tasks/P3-003-sandbox.md`.
- Not taken from candidate 2: moving `namespaced` into `Sandbox.lean` (nothing reuses it), a
  separate `SandboxCli.lean` (the cli stays in `Sandbox.lean`, inside the Owns cell),
  `RLIMIT_DATA` (it does not count shared mappings), and exit 1 against exit 2 for refusals (one
  exit 2 with empty standard output is enough).
- A path through a symlink is refused, not resolved. The threat model refuses it, and a refused
  path cannot point a bind somewhere the caller did not name.
- The tools are fixed constants at `/bin/bash`, `/usr/bin/timeout`, `/usr/bin/bwrap` and
  `/usr/bin/prlimit`, checked by the cli, not looked up. The `PATH` of the caller cannot choose
  them.
- The front step is bash, at the very front, so `timeout` and `bwrap` inherit no extra
  descriptor either, and, through `exec -c`, no variable of the caller. It runs with `-p`,
  because under plain `bash -c` an exported function named `exec` or `[`, or `SHELLOPTS=noglob`,
  kept descriptors 9 and 12 open, and `BASH_ENV` ran its file (stand-in run).
- `--clearenv` stays behind `exec -c` as a second layer, pinned by the `no_exec_c` run, rather
  than dropped so that each flag has a mutant of its own.
- A host without Yama at 1 or more is refused, not defended, as a root caller is (contract
  item 8).
- The gate binary's bind is derived from the repo, so the cli takes no new option.
- The write-the-checkout probe targets `<workspace>/Plugins/`, because the rest of the checkout is
  not in the view now. A separate probe reads `.git/HEAD` to show the narrower read set.
- The nested-remount probe uses the workspace bind and the `repo_writable` mutant, and the
  worker-inside-author probe runs `/usr/bin/true`, because `/bin/true` is not its own real path on
  a merged-`/usr` host.

## Build notes

the sketch is not in the repository; the builder's brief names where it is. The sketch has no
front step (a graft), so `-p`, `exec -c`, the pid-1 and trace probes and `no_exec_c` are not in it
either.

The evidence for the second round of this file is a stand-in plus lines of the bubblewrap 0.9.0
source, not `bwrap`, which is not installed where agents work. The stand-in runs the front step,
`/usr/bin/timeout`, then `unshare --user --pid --fork --mount-proc --kill-child` in place of
`bwrap`, then a Python pid 1 that does what `bwrap`'s pid 1 does (`clearenv()` for `--clearenv`,
`--setenv`, dumpable, `chdir` and `PWD`, `setsid`, the fork, closing every descriptor above 2 but
an eventfd, the parent-death signal), then `/usr/bin/prlimit` and the payload, as uid 1000 in the
user namespace.

- The environment probe, the same for both policies: the front step at 26fcd70 printed `open 1`
  (the canary in pid 1 and not in the command); the policy printed `blocked HOME LAKE_NO_CACHE
  PATH PWD TMPDIR` (author) and `blocked PWD` (worker); `no_exec_c` printed `open 1`;
  `no_clearenv` printed `open 1 self`; `--clearenv` dropped alone printed the policy's line.
- `strace` of the front step under a caller environment that holds the canary: `bash -p` started
  `/usr/bin/timeout` with an empty environment, and `timeout` and `prlimit` each started the next
  program once, by its absolute path, with an empty environment and no `PATH`. The front step at
  26fcd70 passed the canary to `timeout`.
- With an `LD_PRELOAD` logger of the `getenv` calls a program makes itself, `timeout` read no
  variable and `prlimit` read only `LIBSMARTCOLS_DEBUG`. Inside a policy, `prlimit` gets only what
  `bwrap` sets. Read in the 0.9.0 source, not run: in `bubblewrap.c` and `utils.c`, `bwrap` reads
  only `HOME` (`:3292`), when there is no `--chdir` and the old working directory is not in the
  view.
- Descriptors 9 and 12 that the caller opened: `blocked 9` under the front step at 26fcd70 and
  under this one, `open` with no front step (`fds`). Under plain `bash -c`, an exported function
  named `exec` or `[`, or `SHELLOPTS=noglob`, kept both open, and `BASH_ENV` ran its file. Under
  `bash -p` none did. `GLOBIGNORE`, `IFS` and `POSIXLY_CORRECT` changed nothing under either.
- pid 1: an eventfd that pid 1 held did not reopen through `/proc/1/fd` (ENXIO, kernel 6.18). The
  pid-1 probe printed `blocked 2`, and `open root cwd` for a secret it could read. Read in the
  0.9.0 source, not run: in `bwrap`, pid 1 forks after the second `pivot_root` and the `chdir`
  (`:3196`, `:3280`, `:3317`), so its root and working directory are the view's. It closes every
  descriptor above 2 but the event descriptor (`:3330-3338`), the descriptor on the host's
  `/proc` from `:2818` included, because `fdwalk` skips only its own directory descriptor
  (`utils.c:399`).
- The trace probe printed `open attached` on this kernel, which has no Yama: the payload attached
  to pid 1, read a word of its stack and wrote it back. With a 3-second limit, a payload that made
  pid 1 call `prctl(PR_SET_PDEATHSIG, 0)` left a sleeper running 8 s after the start, and the same
  run without the trace left nothing. In the stand-in, `unshare --kill-child` gives pid 1 its
  parent-death signal, as `--die-with-parent` does in `bwrap` (`:374-380`, `:618`, read in the
  0.9.0 source, not run).
- `no_pid`: in a new user and mount namespace with no pid namespace, a new procfs mount was
  refused and a recursive bind of the host's `/proc` worked. With a pid namespace both worked.
  That is the kernel side of `bubblewrap.c:1241-1258` (read in the 0.9.0 source, not run).

The build's first CI run must show each of these under the pinned `bwrap`: the environment lines
of both policies and of `no_exec_c` and `no_clearenv`, the pid-1 and trace probes, the runner's
Yama value, and that `no_pid` starts.
