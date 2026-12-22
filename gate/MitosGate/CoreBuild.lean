module

public import MitosGate.CacheEntry
public import MitosGate.Util

/-!
# One build of core for every judgment

A judging directory requires core as the Lake package `judge_core` at `core/`, where the gate
mounts a build of it read-only. `ensure` makes that build once for each set of inputs. The inputs
are the format of this cache, the commit of the Lean that built the gate, the toolchain pin, core's
Lake manifest, the package's Lake files and every file of core that the judging directory used to
hold. The build is an entry of `CacheEntry` under `root`, so a change to any byte of those inputs
names another entry, and a lookup compares the whole inputs. Each judgment builds in a private
directory. Models can read data with `include_str`, so only the audited, pinned ToyRequire
closure and generated challenge can use an incremental build. For these the cheat runner
prepares one independent build per invocation and checks it against the separate export
build. Lake still checks each private copy against the workspace before any plugin runs.
-/

@[expose] public section

namespace MitosGate

/-- What a judged build reads that the gate built before it: core's built `packages` and the shared
build of core (`CoreBuild.ensure`), each by its real path. -/
structure Builds where
  packages : System.FilePath
  core     : System.FilePath

namespace CoreBuild

open System (FilePath)
open CacheEntry

/-- The layout of an entry and of `inputs`. A change to either changes it, so an entry of an older
gate is never read as one of this gate. -/
def format : String := "mitos-judge-core 1"

/-- The Lake package of the shared build, as the judging directory requires it. -/
def packageName : String := "judge_core"

/-- Its library: core's modules, `Mitos.Core` and those under it. -/
def libName : String := "JudgeCore"

/-- Where the judging directory requires the package and the gate mounts the build. -/
def mountDir : String := "core"

/-- What the build reads that the gate writes or pins, in a fixed order: the cache's format, the
commit of the Lean that built the gate, the toolchain pin, core's Lake manifest, the package's Lake
files, then each of core's files by its path. `files` writes exactly the last four kinds. -/
def inputs (githash toolchain coreManifest lakefile manifest : String)
    (core : Array (String × String)) : List (String × String) :=
  [("format", format), ("gate-lean-githash", githash), ("lean-toolchain", toolchain),
    ("core-lake-manifest", coreManifest), ("lakefile.toml", lakefile),
    ("lake-manifest.json", manifest)] ++ core.toList

/-- The files of the build's package, by their paths under the entry. -/
def files (toolchain lakefile manifest : String) (core : Array (String × String)) :
    List (String × String) :=
  [("lean-toolchain", toolchain), ("lakefile.toml", lakefile), ("lake-manifest.json", manifest)] ++
    core.toList

/-- The gate's variables that its own Lake runs keep: `PATH` and `LEAN_NUM_THREADS`, which Lake's
sandbox passes to the comparator's steps too, `HOME` and `ELAN_HOME`, by which the `lake` of an elan
install finds the toolchain, `TMPDIR`, and `LAKE_NO_CACHE`, which CI sets. -/
def lakeVars : List String :=
  ["PATH", "HOME", "ELAN_HOME", "TMPDIR", "LEAN_NUM_THREADS", "LAKE_NO_CACHE"]

/-- `bwrap`'s options that give a Lake run an environment of `lakeVars` only, each as `get` reads it,
and the `LEAN_ABORT_ON_PANIC` that Lake's sandbox sets. Lake records variables such as
`LEAN_GITHASH` in the traces of its builds and compiled configurations. Its sandbox clears them for
the comparator's steps, so with one set for the gate, those steps would find what the gate built out
of date and fail to write it on the read-only mounts. -/
def lakeEnv (get : String → Option String) : Array String :=
  #["--clearenv", "--setenv", "LEAN_ABORT_ON_PANIC", "1"] ++
    (lakeVars.filterMap fun n => (get n).map fun v => #["--setenv", n, v]).toArray.flatten

/-- The environment depends on no variable outside `lakeVars`. -/
theorem lakeEnv_congr {get get' : String → Option String}
    (h : ∀ n ∈ lakeVars, get n = get' n) : lakeEnv get = lakeEnv get' := by
  simp_all [lakeEnv, lakeVars, List.filterMap_cons]

#guard lakeEnv (fun n => if ["PATH", "HOME", "LEAN_GITHASH"].contains n then some (n ++ "!") else none) ==
  #["--clearenv", "--setenv", "LEAN_ABORT_ON_PANIC", "1", "--setenv", "PATH", "PATH!",
    "--setenv", "HOME", "HOME!"]

/-- `lakeEnv` of the gate's own environment. -/
def lakeOptions : IO (Array String) := do
  let vars ← lakeVars.mapM fun n => return (n, ← IO.getEnv n)
  return lakeEnv fun n => (vars.lookup n).join

/-- `bwrap`'s arguments to build the package in `entry` with no network, with core's built
`packages` mounted read-only at `entry/packages`, where the package's manifest puts them. It builds
the library's `.olean` files and, for the worker that gate 7 and `extract` link, its native
objects, so no judged build has to write in the entry. `options` are more options of `bwrap`. -/
def buildArgv (entry packages : FilePath) (options : Array String := #[]) : Array String :=
  #["--dev-bind", "/", "/", "--ro-bind", packages.toString, (entry / "packages").toString] ++
    options ++ #["--unshare-net", "--", "lake", "build", libName, s!"{libName}:static"]

#guard buildArgv "/e" "/p" == #["--dev-bind", "/", "/", "--ro-bind", "/p", "/e/packages",
  "--unshare-net", "--", "lake", "build", "JudgeCore", "JudgeCore:static"]

/-- The longest the build may run. -/
def buildSeconds : Nat := 1800

/-- An entry's name in `root`: the SHA-256 of its `inputs.json`. -/
def entryName (inputs : List (String × String)) : IO String :=
  sha256 (entryText inputs)

/-- `text` written to the new file `file` and flushed, so a failed write raises. -/
def writeNew (file : FilePath) (text : String) : IO Unit :=
  IO.FS.withFile file .writeNew fun h => do h.write text.toUTF8; h.flush

/-- The build of `inputs` under `root`, made from `files` when no entry serves it. An exclusive
lock on `root/<name>.lock` makes concurrent gates wait for one build. The entry's `inputs.json` is
written last, after the build and any preparation of the judging package's configurations.
The caller includes the preparation inputs in the key. An entry without a marker did not finish,
and it is removed and built again. An entry whose `inputs.json` holds other inputs is not used.
Returns the entry's real path, or what went wrong. -/
def ensure (root packages : FilePath) (inputs : List (String × String))
    (files : List (String × String)) (prepare : FilePath → IO Unit := fun _ => pure ()) :
    IO (Except String FilePath) := do
  IO.FS.createDirAll root
  -- bwrap reads a relative mount target against the sandbox's root, not the working directory.
  let root ← IO.FS.realPath root
  let name ← entryName inputs
  let entry := root / name
  IO.FS.withFile (root / s!"{name}.lock") .append fun lock => do
    lock.lock
    try
      let stored := entry / "inputs.json"
      if ← stored.pathExists then
        if cacheHit (← IO.FS.readFile stored) inputs then return .ok (← IO.FS.realPath entry)
        return .error s!"the core build {entry} holds other inputs"
      if ← entry.pathExists then IO.FS.removeDirAll entry
      IO.FS.createDir entry
      IO.FS.createDir (entry / "packages")
      for (rel, text) in files do
        let path := entry / rel
        if let some p := path.parent then IO.FS.createDirAll p
        writeNew path text
      let argv := #["--kill-after=10", toString buildSeconds, "bwrap"] ++
        buildArgv entry (← IO.FS.realPath packages) (← lakeOptions)
      let r ← runOutput "timeout" argv entry
      unless r.exitCode == 0 do
        return .error s!"core does not build (exit {r.exitCode}): {r.stdout ++ r.stderr}"
      prepare entry
      writeNew stored (entryText inputs)
      return .ok (← IO.FS.realPath entry)
    finally
      lock.unlock

end CoreBuild

end MitosGate
