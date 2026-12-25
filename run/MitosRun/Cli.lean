module

public import MitosRun.Pipeline
public import MitosRun.Arguments
public import MitosRun.Sha256
public import MitosRun.Verify

@[expose] public section

/-!
Arguments, the snapshot file and terminal output for mitos and mitos-run. A pipeline abort exits 2.
A finished scan with failed files or refused marks exits 1.
-/

namespace MitosRun

open Mitos

def flagNames : List String :=
  ["--repos", "--out", "--workspace", "--mitos-root", "--gate", "--clones", "--worker-cache",
    "--result-cache", "--jobs"]

/-- `--flag value` pairs: each flag one of `flagNames`, each at most once, each with a value that
is not empty and does not start with `--`. -/
def parseFlags : List String → List (String × String) → Except String (List (String × String))
  | [], acc => .ok acc.reverse
  | [f], _ => .error s!"{f} needs a value"
  | f :: v :: rest, acc =>
    if !flagNames.contains f then .error s!"unknown argument {f}"
    else if acc.any (·.1 == f) then .error s!"{f} is given twice"
    else if v.isEmpty || v.startsWith "--" then .error s!"{f} needs a value"
    else parseFlags rest ((f, v) :: acc)

def usageFor (program scan : String) : String :=
  s!"usage: {program} {scan} --repos <tsv> --out <dir> [--workspace <dir>] [--mitos-root <dir>] \
    [--gate <exe>] [--clones <dir>] [--worker-cache <dir>] [--result-cache <dir>] [--jobs <1..4>]"

def usage : String := usageFor "mitos-run" "graph"

def parseArgs : List String → Except String Args
  | "graph" :: rest => do
    let kv ← parseFlags rest []
    let get (f : String) : Option System.FilePath := (kv.lookup f).map System.FilePath.mk
    let some repos := get "--repos" | throw "--repos is required"
    let some out := get "--out" | throw "--out is required"
    if (get "--result-cache").isSome && (get "--gate").isSome then
      throw "--result-cache requires the built-in gate path"
    let jobs ← match kv.lookup "--jobs" with
      | none | some "4" => pure 4
      | some "1" => pure 1
      | some "2" => pure 2
      | some "3" => pure 3
      | _ => throw "--jobs must be 1, 2, 3 or 4"
    return { repos, out, jobs, workspace := (get "--workspace").getD "examples/acme",
             mitosRoot := (get "--mitos-root").getD ".", gate := get "--gate",
             clones := get "--clones", workerCache := get "--worker-cache",
             resultCache := get "--result-cache" }
  | _ => .error usage

/-- The text of a message with every character outside printable ASCII replaced by `?`, so that no
text a repository, a worker or git holds can steer the terminal. -/
def printable (s : String) : String :=
  s.map fun c => if 0x20 ≤ c.toNat && c.toNat ≤ 0x7e then c else '?'

theorem printable_length (s : String) : (printable s).length = s.length := by
  simp [printable, String.length_map]

/-- The file that a scan writes in its `--out` directory. -/
def snapshotName : String := "snapshot.jsonl"

/-- Write the snapshot through a temporary file and a rename, so a partial one never stays. -/
def writeSnapshot (out : System.FilePath) (s : Snapshot) : IO Unit := do
  let some bytes := encode s
    | throw (IO.userError "the scan gives no snapshot that its reader would accept")
  let tmp := out / (snapshotName ++ ".tmp")
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp (out / snapshotName)

/-- The whole run: `.aborted` when any phase or the write fails, an IO error included; then no snapshot
stays. -/
def graphRun (a : Args) : IO Outcome := do
  let r ← try ExceptT.run (snapshotPhases a) catch e => pure (.error s!"{e}")
  match r with
  | .error why => return .aborted why
  | .ok s =>
    try
      let t0 ← IO.monoMsNow
      writeSnapshot a.out s
      IO.eprintln s!"mitos-run: phase write: {(← IO.monoMsNow) - t0} ms"
      return .finished s
    catch e =>
      for f in [snapshotName, snapshotName ++ ".tmp"] do
        try IO.FS.removeFile (a.out / f) catch _ => pure ()
      return .aborted s!"{e}"

/-- What a scan found, in one line. The benchmarks read the counts (`tools/Bench/observe.py`). -/
def summary (v : View) : String :=
  let files := v.snapshot.files.length - v.skipped.length - v.excluded.length
  s!"{files} files, {v.failed.length} failed, {v.skipped.length} skipped, {v.excluded.length} excluded, " ++
    s!"{v.observations.length} observations, {v.edges.length} edges, {v.unresolved.length} unresolved"

/-- Read a saved snapshot once and show what `lines` says of it. No repository or worker is needed. An
unreadable file exits 1. One that is no snapshot of this version exits 2, and so does a refusal. -/
def showSnapshot (lines : Snapshot → Except String (List String)) (file : String) : IO UInt32 := do
  match ← (IO.FS.readBinFile file).toBaseIO with
  | .error why => IO.eprintln (printable s!"cannot read snapshot {file}: {why}"); return 1
  | .ok bytes =>
    match readSnapshot bytes with
    | .error why => IO.eprintln (printable why); return 2
    | .ok s =>
      match lines s with
      | .error why => IO.eprintln (printable why); return 2
      | .ok ls =>
        for line in ls do IO.println (printable line)
        return 0

/-- Show a response: its document or its text on standard output, the message of an error on standard error,
and the exit status of `Query.Response.exit`. -/
def emit (json : Bool) (r : Query.Response) : IO UInt32 := do
  if let .error e := r then IO.eprintln (printable s!"mitos: {e.code.code}: {e.message}")
  let out ← IO.getStdout
  if json then
    let some b := Impl.Query.print r
      | IO.eprintln "mitos: the answer has a number above 2^53 - 1, so it has no JSON"; return 2
    out.write b
  else if let .result r := r then
    for line in Answer.lines r do out.putStrLn (printable line)
  out.flush
  return r.exit.toUInt32

/-- The offline commands. Each reads just the named file. -/
def offline (args : List String) : IO UInt32 := do
  match Arguments.plan args with
  | .help text => IO.println text; return 0
  | .refuse json why => emit json (.error ⟨.invalidRequest, why⟩)
  | .show file _ .imports => showSnapshot (fun s => .ok (importLines (view s))) file
  | .show file _ (.impact q context all) => showSnapshot (Impact.lines q context all) file
  | .show file json (.query q scopes) =>
    match ← (IO.FS.readBinFile file).toBaseIO with
    | .error why => emit json (.error ⟨.unreadableSnapshot, s!"cannot read snapshot {file}: {why}"⟩)
    | .ok bytes => emit json (Answer.answer bytes q scopes)

/-- `mitos-run graph`: the exit code is `Outcome.exitCode`, and the snapshot is written only when the run
finished. The benchmark still reads the answers through `mitos-run providers <file>`, which prints what
`mitos graph` does. -/
def graphMain (args : List String) : IO UInt32 := do
  if let ["providers", file] := args then return ← offline ["graph", "--snapshot", file]
  match parseArgs args with
  | .error e => IO.eprintln (printable e); return 2
  | .ok a =>
    let o ← graphRun a
    match o with
    | .aborted why => IO.eprintln s!"mitos-run: {printable why}"
    | .finished s =>
      let v := view s
      IO.println s!"mitos-run: {summary v}, exit {o.exitCode}"
      if let some what := v.outside then IO.println (printable s!"mitos-run: {what}")
    return o.exitCode

def verifyUsage : String :=
  "mitos verify <snapshot.jsonl> --repos <tsv> [--rescan] [--clones <dir>] [--worker-cache <dir>] " ++
  "[--workspace <dir>] [--mitos-root <dir>] [--jobs <1..4>]"

/-- Reuse scan's flag checks. Only the fresh temporary directory is an output.
No user-supplied result cache or alternate gate may enter verification. -/
def verifyArgs (out : System.FilePath) (args : List String) : Except String (Args × Bool) := do
  let a ← parseArgs (["graph", "--out", out.toString] ++ args.erase "--rescan")
  if a.gate.isSome || a.resultCache.isSome then
    throw "verify does not accept --gate or --result-cache"
  return (a, args.contains "--rescan")

theorem verifyArgs_safe {out : System.FilePath} {args : List String} {a : Args} {mode : Bool}
    (h : verifyArgs out args = .ok (a, mode)) :
    a.gate = none ∧ a.resultCache = none ∧ mode = args.contains "--rescan" := by
  simp only [verifyArgs, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp_all

/-- IO glue. Read the snapshot once and put temporary scan output in a fresh directory. The identity
names the bytes that were checked, and nothing marks the file as verified. -/
def verifyMain (file : String) (args : List String) : IO UInt32 := do
  if file.isEmpty || file.startsWith "--" then
    IO.eprintln verifyUsage
    return 2
  try
    IO.FS.withTempDir fun tmp => do
      let input : RunM (Bool × ByteArray × Snapshot × Snapshot) := do
        let (a, replay) ← orAbort "arguments" (verifyArgs (tmp / "scan") args)
        let bytes ← IO.FS.readBinFile file
        let s ← orAbort "snapshot" (readSnapshot bytes)
        return (replay, bytes, s, ← Verify.expected a replay s)
      match ← input.run with
      | .error msg => IO.eprintln s!"mitos verify: {printable msg}"; return 2
      | .ok (replay, bytes, s, fresh) =>
        unless Verify.accepts s fresh do
          IO.eprintln <| "mitos verify: " ++ (if replay then "rescan" else "supplied observations") ++
            s!": {printable (Verify.diagnosis s fresh)}"
          return 1
        if replay then
          IO.println "Full rescan matched all selected inputs with the result cache disabled."
        else
          IO.println "Verified supplied observations only. Completeness requires --rescan."
        IO.println s!"sha256:{Sha256.hex bytes}"
        let v := view s
        IO.println (summary v)
        if let some why := v.uncovered then IO.println why
        if let some what := v.outside then IO.println (printable what)
        return 0
  catch e =>
    IO.eprintln s!"mitos verify: {printable e.toString}"
    return 2

/-- `scan` and `verify` check their own arguments, cache restrictions included. The other commands are offline. -/
def productMain : List String → IO UInt32
  | "verify" :: file :: args => verifyMain file args
  | ["verify"] => do IO.eprintln verifyUsage; return 2
  | "scan" :: args => graphMain ("graph" :: args)
  | args => offline args

theorem productMain_verify (file : String) (args : List String) :
    productMain ("verify" :: file :: args) = verifyMain file args := rfl

/-- All flag lists, including invalid ones, select exactly the existing IO action. -/
theorem productMain_scan (args : List String) :
    productMain ("scan" :: args) = graphMain ("graph" :: args) := rfl

end MitosRun
