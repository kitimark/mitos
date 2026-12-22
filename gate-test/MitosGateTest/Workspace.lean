module

public import MitosGate.Util

@[expose] public section

/-!
The operating-system side of the suites: the gate binary that `lake test` built, child processes,
Git in a scratch repository, Lean probes, and an isolated copy of the core. A suite that writes
files does so under `IO.FS.withTempDir`, which removes the directory when the suite's block ends,
also when it throws.
-/

namespace MitosGateTest.Workspace

open System (FilePath)

/-- The gate binary. `lake test` builds it before the driver (`mitos-gate` is in the `needs` of the
`mitos-test` executable in `lakefile.toml`), and the driver runs from the repository root. -/
def gateBin (root : FilePath) : FilePath :=
  root / ".lake" / "build" / "bin" / "mitos-gate"

/-- The longest pause between two polls of a child in `runProc`, in milliseconds. -/
def pollCapMs : Nat := 20

/-- The pause after one of `ms`: twice as long, at most `pollCapMs`. -/
def nextPause (ms : Nat) : Nat := min (2 * ms) pollCapMs

theorem nextPause_le (ms : Nat) : nextPause ms ≤ pollCapMs := Nat.min_le_right _ _

/-- The `k`-th pause of `runProc`'s poll, from a first pause of 1 ms. -/
def pauseAt : Nat → Nat
  | 0 => 1
  | k + 1 => nextPause (pauseAt k)

/-- The pauses double until they reach the cap, and stay there. -/
theorem pauseAt_eq (k : Nat) : pauseAt k = min (2 ^ k) pollCapMs := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pauseAt, ih, nextPause, pollCapMs, Nat.pow_succ]
    omega

/-- Run `cmd` with no stdin and the given environment changes, and return its exit code and
output.

With `timeoutMs`, the child starts a session of its own. When it has not exited and closed both
streams in that time, its whole process group gets SIGKILL, once: `Child.kill` on a child spawned
with `setsid`, which `MitosGate.CheatsRun.runChild` documents and `Suite.CheatsRunner` pins on
Lean v4.36.0. The exit code is then the killed child's, and `stderr` ends with a line that names
the timeout.

It polls the child, first after 1 ms and then twice as long each time up to `pollCapMs`, so a child
that exits at once costs a few milliseconds rather than a fixed 100 ms sleep (#1168). It reaps the
child only with `tryWait`, so the process group it kills is never one whose leader was reaped. -/
def runProc (cmd : String) (args : Array String) (cwd : Option FilePath := none)
    (env : Array (String × Option String) := #[]) (timeoutMs : Option Nat := none) :
    IO IO.Process.Output := do
  MitosGate.flushParentStdoutBeforeChild
  let some limit := timeoutMs | IO.Process.output { cmd, args, cwd, env }
  let child ← IO.Process.spawn
    { cmd, args, cwd, env, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let start ← IO.monoMsNow
  let mut timedOut := false
  let mut code : UInt32 := 0
  let mut pause := 1
  repeat
    if (← IO.hasFinished out) && (← IO.hasFinished err) then
      if let some c ← child.tryWait then
        code := c
        break
    if !timedOut && (← IO.monoMsNow) - start ≥ limit then
      timedOut := true
      child.kill
    IO.sleep pause.toUInt32
    pause := nextPause pause
  let stdout ← IO.ofExcept (← IO.wait out)
  let stderr ← IO.ofExcept (← IO.wait err)
  let note := if timedOut then s!"\n{cmd} timed out after {limit} ms; its process group was killed\n" else ""
  return { exitCode := code, stdout, stderr := stderr ++ note }

/-- Run the gate binary of `root`. -/
def runGate (root : FilePath) (args : Array String) (cwd : Option FilePath := none)
    (env : Array (String × Option String) := #[]) (timeoutMs : Option Nat := none) :
    IO IO.Process.Output :=
  runProc (gateBin root).toString args cwd env timeoutMs

/-- Run Git in `dir` with a fixed identity, no signing and no hooks, and fail on a non-zero exit. -/
def git (dir : FilePath) (args : Array String) : IO String := do
  let out ← runProc "git" (#["-C", dir.toString, "-c", "user.name=mitos-test",
    "-c", "user.email=mitos-test@example.invalid", "-c", "commit.gpgsign=false",
    "-c", "core.hooksPath=/dev/null", "-c", "init.defaultBranch=main"] ++ args)
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git {args.toList.headD ""} failed (exit {out.exitCode}): {out.stderr}"
  return MitosGate.trim out.stdout

/-- Write `text` to `root / rel`, creating its directory. -/
def writeFile (root : FilePath) (rel : String) (text : String) : IO Unit := do
  let p := root / rel
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

/-- Run `cmd`, such as `chmod`, `ln` or `mv`, and fail with its error output unless it exits 0. -/
def runOk (cmd : String) (args : Array String) (cwd : Option FilePath := none) : IO Unit := do
  let out ← runProc cmd args cwd
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{cmd} {args} failed (exit {out.exitCode}): {out.stderr}"

/-- `part` occurs in `text`, as `grep -F` finds a pattern with no newline. -/
def has (text part : String) : Bool :=
  (text.splitOn part).length > 1

/-- `text` without its trailing newlines, as the shell's `$(...)` gives it. -/
def chomp (text : String) : String :=
  String.ofList (text.toList.reverse.dropWhile (· == '\n')).reverse

/-- The first entry named `name` that is not a directory, in the directories of `PATH` in order,
as the shell finds a command. -/
def findOnPath (name : String) : IO (Option FilePath) := do
  for dir in System.SearchPath.parse ((← IO.getEnv "PATH").getD "") do
    let p := dir / name
    if (← p.pathExists) && !(← p.isDir) then return some p
  return none

/-- Run the Lean file `file` with `lean --run`, bounded by a process-group timeout. The child
inherits the environment `lake test` gives the driver, whose `LEAN_PATH` reaches the gate's
modules and whose `PATH` holds the toolchain, with the given changes. -/
def runLean (file : FilePath) (timeoutMs : Nat) (args : Array String := #[])
    (cwd : Option FilePath := none) (env : Array (String × Option String) := #[]) :
    IO IO.Process.Output :=
  runProc "lean" (#["--run", file.toString] ++ args) cwd env (some timeoutMs)

/-- Give the scratch tree `dir` the core build of `src` as its own, by a link. The lock takes a
module for spec only from the core build of the tree it runs in. -/
def linkCoreBuild (src dir : FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / "core/.lake")
  runOk "ln" #["-s", (src / "core/.lake/build").toString, (dir / "core/.lake/build").toString]

/-- A copy of the repository's core in a scratch directory (`withIsolatedCore`). -/
structure IsolatedCore where
  /-- The copy's root, which holds what `mitos-gate lock` reads from the repository root. -/
  dir : FilePath
  /-- The repository the copy was made from, as a real path. -/
  root : FilePath

/-- How long one Lake or lock command on the copy may run. -/
def isolatedTimeoutMs : Nat := 1200000

/-- Run Lake in the copy's `core/`, the `mitos-core` workspace, with `LAKE_NO_CACHE=1` and no
inherited `LEAN_PATH`, so it reads and writes the copy's build and fetches nothing. -/
def IsolatedCore.lake (c : IsolatedCore) (args : Array String) : IO IO.Process.Output :=
  runProc "lake" args (some (c.dir / "core"))
    #[("LAKE_NO_CACHE", some "1"), ("LEAN_PATH", none)] (some isolatedTimeoutMs)

/-- Build `Mitos.Core.Spec`'s `.olean` in the copy, as `mitos-gate`'s `needs` builds it in the
repository, and fail with the end of Lake's output when the build fails. -/
def IsolatedCore.buildSpec (c : IsolatedCore) : IO Unit := do
  let out ← c.lake #["build", "+Mitos.Core.Spec:olean"]
  unless out.exitCode == 0 do
    let lines := (out.stdout ++ out.stderr).splitOn "\n"
    let tail := "\n".intercalate (lines.drop (lines.length - 40))
    throw <| IO.userError s!"lake build in the isolated core failed (exit {out.exitCode}):\n{tail}"

/-- `entry` lies in the repository's own core build, which a lock run on the copy must not read. -/
def IsolatedCore.namesLiveBuild (c : IsolatedCore) (entry : String) : Bool :=
  let live := (c.root / "core" / ".lake" / "build").toString
  entry == live || entry.startsWith (live ++ "/")

/-- The copy's core build, where a lock run on the copy reads the spec's `.olean` files. -/
def IsolatedCore.ownBuild (c : IsolatedCore) : String :=
  (c.dir / "core" / ".lake" / "build" / "lib" / "lean").toString

/-- `lp` when it may serve a lock run on the copy: no entry names the repository's own core build,
and one names the copy's (`checkLeanPath_eq_ok`). -/
def IsolatedCore.checkLeanPath (c : IsolatedCore) (lp : String) : Except String String :=
  let entries := System.SearchPath.parse lp
  match entries.find? (c.namesLiveBuild ·.toString) with
  | some bad => .error s!"the isolated LEAN_PATH names the repository's core build: {bad}"
  | none =>
    if entries.any (·.toString == c.ownBuild) then .ok lp
    else .error s!"the isolated LEAN_PATH does not name the copy's core build {c.ownBuild}: {lp}"

theorem IsolatedCore.checkLeanPath_eq_ok {c : IsolatedCore} {lp r : String} :
    c.checkLeanPath lp = .ok r ↔ r = lp ∧
      (∀ e ∈ System.SearchPath.parse lp, c.namesLiveBuild e.toString = false) ∧
      (System.SearchPath.parse lp).any (·.toString == c.ownBuild) = true := by
  unfold IsolatedCore.checkLeanPath
  cases hf : (System.SearchPath.parse lp).find? (c.namesLiveBuild ·.toString) with
  | some bad =>
    have hm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    simp only [hf, reduceCtorEq, false_iff, not_and]
    intro _ hall
    simp [hall bad hm] at hb
  | none =>
    simp only [hf]
    simp only [List.find?_eq_none, Bool.not_eq_true] at hf
    by_cases ha : (System.SearchPath.parse lp).any (·.toString == c.ownBuild) = true
    · simp only [ha, ite_true, Except.ok.injEq, and_true]
      exact ⟨fun h => ⟨h.symm, hf⟩, fun h => h.1.symm⟩
    · simp [ha]

/-- The `LEAN_PATH` that `lake env` gives in the copy's `core/`: the copy's core build, the shared
packages and the toolchain, refused as `checkLeanPath` says. -/
def IsolatedCore.leanPath (c : IsolatedCore) : IO String := do
  let out ← c.lake #["env", "printenv", "LEAN_PATH"]
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake env in the isolated core failed (exit {out.exitCode}): {out.stderr}"
  IO.ofExcept <| (c.checkLeanPath (MitosGate.trim out.stdout)).mapError IO.userError

/-- Run the repository's gate binary in the copy's root with the copy's `LEAN_PATH`, as
`mitos-gate lock` runs from the repository root. -/
def IsolatedCore.runGate (c : IsolatedCore) (leanPath : String) (args : Array String) :
    IO IO.Process.Output :=
  Workspace.runGate c.root args (some c.dir) #[("LEAN_PATH", some leanPath)]
    (some isolatedTimeoutMs)

/-- The manifests that `lock --check` reads beside the root's and core's. `Suite.LockPackageManifest`
holds this list to the gate's. -/
def dependentManifests : List String :=
  ["examples/acme", "eval/score", "eval/mutants", "eval/diff"].map (· ++ "/lake-manifest.json")

/-- Run `act` on a fresh copy of `root`'s core in a scratch directory, removed afterwards. The copy
holds the root and core `lakefile.toml` and `lake-manifest.json`, `dependentManifests`, `lean-toolchain`,
`statements.lock`, `core/Mitos/` and core's build, copied with their times, and
`core/.lake/packages` as a link to `root`'s packages, which every workspace shares. Lake in the
copy finds those packages built and writes only under the copy; the lock resolves the link to
the real package directories (`MitosGate.Lock.checkLeanPathEntries`). Nothing under `root` is
written. -/
def withIsolatedCore (root : FilePath) (act : IsolatedCore → IO α) : IO α := do
  let root ← IO.FS.realPath root
  IO.FS.withTempDir fun tmp => do
    let dir ← IO.FS.realPath tmp
    IO.FS.createDirAll (dir / "core" / ".lake")
    for rel in ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "statements.lock",
        "core/lakefile.toml", "core/lake-manifest.json", "core/Mitos", "core/.lake/build"] do
      let out ← runProc "cp" #["-a", (root / rel).toString, (dir / rel).toString]
      unless out.exitCode == 0 do
        throw <| IO.userError s!"could not copy {rel} into the isolated core: {out.stderr}"
    for rel in dependentManifests do MitosGate.copyFile (root / rel) (dir / rel)
    let packages := root / "core" / ".lake" / "packages"
    let link := dir / "core" / ".lake" / "packages"
    let linked ← runProc "ln" #["-s", packages.toString, link.toString]
    unless linked.exitCode == 0 do
      throw <| IO.userError s!"could not link {packages}: {linked.stderr}"
    act { dir, root }

end MitosGateTest.Workspace
