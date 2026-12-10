# tasks/P3-005-worker.md

phase: 3
goal: `mitos-gate extract run` and `extract select` run an accepted plugin's worker, built in a judging directory and launched under the `worker` policy, only when the plugin's record, recomputed from gate 0's inputs, equals `accepted/<P>.json` byte for byte; the worker prints marks with no key, and the gate reads each key from bytes it holds
statement: none in the lock (tooling task). Gate theorems `Worker.Mark.parse_toJson`, `Worker.readSlice_eq_some_iff` and `Worker.Scope.ofTag?_tag`, standard axioms only
touches: gate/MitosGate/Worker.lean (new); gate/MitosGate/Accept.lean (`asPaths`, `pathClash`, `writeJudging` factored out of `judge`, `recordText` out of `writeRecord`, `validIdent` public; no change in behaviour); the `extract` case of gate/Main.lean with its import line and usage lines; gate-test/MitosGateTest/Suite/Extract.lean (new) and its entry in gate-test/MitosGateTest/Registry.lean; this file; ops/runs/2026-12-10/P3-005-worker-builder-1.json
must_not_touch: gate/MitosGate/GateId.lean, gate/MitosGate/Watch/, the other cases of gate/Main.lean, gate/MitosGate/Sandbox.lean, core/, examples/, statements.lock, models.lock, eval/cheats/, .github/, plan/, docs/, .claude/, CLAUDE.md
checks: lake build; lake test -- --suite MitosGateTest.Suite.Extract (needs a normal user, bwrap, unprivileged user namespaces, built core packages)
budget: 8 iterations · 6h wall · 1M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-005 in `plan/phase-3.md:314`, issue #666. Class B: it touches `gate/`, so the owner merges
  it.
- Waits for #663 and #664 (closed) and #1009 (sandbox PR2, merged as #1065). Sandbox PR3 (#1010) and PR4 (#1011) are not
  required: until `Sandbox.spawn` exists, a launch is `Sandbox.argv` and `IO.Process.spawn`, as
  `BuiltScan.readOne` does.
- P3-006 (#667) and P3-007 (#668) wait on this row and both edit `gate/MitosGate/Accept.lean`; they keep this order.
- Design posted on #666 before the build. One design, no arena.

## Design
depth: build. The crux was run before the design was written: in an accepted GoMod judging directory (`accept --keep`), a `lean_exe worker` was added and `lake build worker` ran under `bwrap --ro-bind <core packages>`. It built in 3 s because core's build leaves `*.c.o.export` files in every package, and the binary printed GoMod's facts under the printed `worker` command.
revisit_when: re-check after #1010 and #1011 merge (the launch moves to `Sandbox.spawn`); P3-007's contract (#668) is completed after this merges.

modules:
- `gate/MitosGate/Worker.lean`: the worker. Marks and their grammar, the trusted reading of keys, the program text, its build, its launch and the `extract` cli. About 500 lines. Layout of `BuiltScan.lean`.
- `gate/MitosGate/Accept.lean`: `asPaths`, `pathClash` and `writeJudging` (what `judge` wrote inline), `recordText` (what `writeRecord` built), `validIdent` public. `judge` and `writeRecord` call them, with the same output.
- `gate-test/MitosGateTest/Suite/Extract.lean`: the grammar, the key reading, the launch limits and the `extract` command, 116 checks.

types:
- `Worker.Kind` (`provides`, `requires`, `binds kind key`), `Worker.Scope`, `Worker.Mark` (kind, identKind, start, len, scope), `Worker.Fact` (a mark and its key)
- `Mark.toJson : Mark → Json`, `Mark.parse : Json → Except String Mark`
- `readSlice : ByteArray → Nat → Nat → Option String`, `readFacts : ByteArray → Array Mark → Except String (Array Fact)`
- `source : (plugin model : String) → String` (`WorkerMain.lean`), `lakefile : String → String`, `build : FilePath → FilePath → IO (Except String FilePath)`
- `Status` (`ok`, `timeout`, `exited n`, `inputTooLarge`, `outputTooLarge`, `badOutput why`), `statusOfExit`, `Caps`, `launch`, `parseMarks`, `runFile`, `runReads`
- `checkRecord : Accept.Config → IO (Except String Accept.Inputs)`, `withWorker`, `cli`

The worker program is `WorkerMain.lean` in the judging directory, with every name from `_root_`. `worker run` reads all of standard input, which must be UTF-8 (exit 3 otherwise), and prints one JSON line per fact of `_root_.<P>.extractor.run`. `worker reads` reads paths each followed by a NUL and prints `y` or `n` for each from `_root_.<Models.X>.reads`. One binary serves both commands, so `select` and `run` share a build.

The command line:
```
mitos-gate extract run    --workspace <dir> --plugin <P> [--mitos-root <dir>] [--seconds N] [--keep] <file>...
mitos-gate extract select --workspace <dir> [--plugin <P>]... [--mitos-root <dir>] [--seconds N] [--keep] -- <path>...
```
`run` prints one JSON line per file, in order: `{"file":..., "status":..., "marks":[{"kind","identKind","start","len","scope"}]}` (a `binds` mark also has `"target":{"kind","key"}`). It prints no key. Status is `ok`, `timeout`, `exit N`, `input-too-large`, `output-too-large` or `bad-output: <why>`; a status other than `ok` has no marks. `--keep` keeps the judging directory and prints its path. `select` asks every record under `accepted/` unless `--plugin` names some, and prints `<path><TAB><plugin>` for each path an accepted plugin's model reads. Exit: 0 when every file ended `ok`; 1 when one did not; 2 when nothing ran (usage, a record that differs, a failed build). A plugin is run only after `checkRecord`: it reads the record's `model`, runs gate 0 (`Accept.provenance`, its report captured so standard output stays the command's), recomputes `Accept.recordText` for `paranoid` false and true, and requires one to equal the file. The first differing field is named in the refusal.

Launch: `Sandbox.argv` of `Sandbox.workerPolicy program`, `--seconds` tightened (default 20, the policy's 300 is the ceiling), spawned with all three streams piped. A task writes the input and another reads standard output up to the cap (`BuiltScan.readCapped`); the first 2000 bytes of standard error are kept (`BuiltScan.drainKeep`). Caps: input 64 MiB, output 64 MiB. A launch past the output cap is killed.

statements:
- `Worker.Mark.parse_toJson : Mark.parse m.toJson = .ok m`
- `Worker.readSlice_eq_some_iff`: `readSlice bytes s l = some k ↔ s + l ≤ bytes.size ∧ String.fromUTF8? (bytes.extract s (s + l)) = some k`
- `Worker.Scope.ofTag?_tag`
- `#guard` on `statusOfExit`
- `Worker.bind_ok`, `rfl`, restates `Except` bind on `ok` (no library lemma is named for it; it keeps `parse_toJson`'s `simp` set small); standard axioms only

reuse: `Lean.Json` (`parse`, `compress`, `mkObj`, `getObjValAs?`, `getObjVal?`, `toJson`), `String.fromUTF8?`, `ByteArray.extract`, `String.toUTF8`, `IO.FS.withIsolatedStreams`, `IO.Process.spawn`; `BuiltScan.readCapped`, `BuiltScan.drainKeep`; `Sandbox.argv`, `Sandbox.workerPolicy`, `Policy.tighten`; `Accept.provenance`, `Accept.lakeArgv`, `Accept.lakeState`, `Accept.resolveJudgeLake`, `Accept.challenge`, `Accept.adequacyChallenge`, `Accept.modelModule`; in the suite `SandboxProbes.Host.check`, `live`, `reap`, `Workspace.runGate`. The `exact?` pass found no library lemma that closes `readSlice_eq_some_iff` (it is `by_cases` and `simp [readSlice]`), and `parse_toJson` follows `BuiltScan.factsFromJson_factsToJson`, by `rfl` on each `getObjValAs?` of the object `toJson` builds.

fixtures: `Suite.Extract`, by name:
- `Mark.parse` reads a mark, keeps each field, reads a binds target, ignores an extra key, and refuses each of 13 lines (an unknown scope or kind, a binds with no target, a target on a provides or a requires, a negative or fractional or string number, a missing key, a target with no key, a non-object, a non-JSON line)
- `readSlice` over `módulo/α`: ASCII, a whole character, a start or an end inside a character, the tail, past the end, the empty span at both ends; `readFacts` keys marks, refuses a mark that does not read, refuses bytes that are not UTF-8
- `a program over its time limit is stopped` (`bash` in a busy loop, 2 s, `timeout` status, nothing left running); `a program that prints past its cap is stopped` (`yes`); `true` ends ok with no marks; `false` is `exited 1`; an input past its cap is not launched; `echo`'s line is bad output
- `go.mod case <c>` for each of the 13 cases: the status is `ok` and the gate's reading of the marks gives the case's lines of `Models/GoMod/Corpus/expected.tsv` (as a sorted list, so a count counts)
- `extract run exits 2 after a one-byte plugin edit` (names `GoMod` and `plugin_sha256`, prints nothing), after a one-byte record edit (names `challenge_sha256`), with a `paranoid` that is not a boolean, with no record, with a plugin name that is not an identifier, with no file, and for `--seconds` 0, 301 and `x` (each before any build); a record whose `paranoid` is false is accepted (the other value of the recompute); `extract run` exits 1 and still prints a line for each file when one file is not UTF-8 (status `exit 3`, no marks)
- `extract select names each plugin whose model reads a path`: `go.mod` and `tools/cmd/go.mod` for GoMod, `deps.toy` for ToyRequire, and nothing for `notgo.mod`, `README.md` or `go.mod.orig`; with `--plugin GoMod` only GoMod is asked

threat_model:
- In scope, each with its statement or table: the mark grammar (`Mark.parse` and `parse_toJson`; the 13 refused lines); the trusted reading of a key (`readSlice_eq_some_iff`, and the character-boundary, past-the-end and empty cases); the status of a launch (`statusOfExit`, the time, cap and input fixtures); the record check (a plugin byte, a record byte, a missing record and a bad plugin name each refuse the run before any build).
- Out of scope, with the reason: a worker that prints a wrong mark (the consumer's `readFacts` or `Run.admit` refuses a span that does not read, and a span that reads but is wrong is gate 7's key comparison, P3-006); `readSlice` agreeing with core's `Span.text`, which the gate cannot import and which the boundary fixtures mirror, not a proof; an escape from the `worker` policy (`Suite.SandboxProbes`); compiled code that differs from the proved term (gate 2's built check read this source's build at accept, and the record pins the source; the rebuild is not scanned again); a toolchain or package that changed since accept (the record pins the toolchain string and core's manifest, not the built packages); an extra key a worker prints in a mark (ignored); two marks that are equal (the consumer's `Anchored` check, not the gate's); time and memory totals across files (each file has its own limit).
- Compiled code: `Mark.parse`, `readSlice` and `statusOfExit` are plain definitions, with no `implemented_by`, `extern`, `partial` or `unsafe`, so a theorem or a fixture reads what runs.

cut_line: ships `Worker.lean`, the `Accept.lean` factorings, the `extract` case, `Suite.Extract` and the measured times below. Leaves a cache of the built worker between calls, `Sandbox.spawn`, the anchoring of a binds target, an audit entry for `Worker` (`AuditRun.table` and `Suite.Audits` list every audit by hand), and P3-007's contract.

deferrals:
- To P3-006 (#667): it reuses `readFacts` for gate 7's key comparison and `runFile` for the budget.
- To P3-007 (#668): its contract is completed after this merges: the command line and the JSON line above are what its runner calls, once per plugin per run with every file as arguments.
- To a follow-up: a cache of the built worker (`select` then `run` builds twice); `Sandbox.spawn` when #1010 and #1011 merge.

owner_decisions: none new. The defaults (20 s per file, 64 MiB each way) and the exit codes are the builder's picks.

## Measured
Build and per-file time on the container this was built in (4 cores, 15 GB, Lean v4.36.0, core and packages built, `LAKE_NO_CACHE=1`, `extract run` on acme's GoMod, 3 runs each, wall time of the whole command):
- one file (`cobra`): 41.9 s (the first run after a test run that had evicted the page cache), 10.7 s, 10.8 s
- the 13 corpus files (largest 28 KB): 11.8 s, 11.4 s, 11.4 s
- so the build is about 10.5 s, and each file about 50 ms ((11.4 s − 10.8 s) / 12) including its `bwrap` start; the worker alone runs a small `go.mod` in 44 ms plain and 53 ms under the printed command
- `lake test -- --suite MitosGateTest.Suite.Extract`: 116 checks, 0 failed, 1 min 21 s on the last run; the first run, with 95 checks, took 14 min 28 s because it built the test driver and the gate

## Done when
- [x] `lake build` and `lake test -- --suite MitosGateTest.Suite.Extract` pass
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its statement or table
- [ ] CI green at the PR's head
