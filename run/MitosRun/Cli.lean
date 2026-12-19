module

public import MitosRun.Pipeline
public import MitosRun.Queries
public import MitosRun.Verify

@[expose] public section

/-!
Arguments, report files and terminal output for mitos and mitos-run. A pipeline abort exits 2.
A finished report with failed files, refused readings or unmet expectations exits 1.
-/

namespace MitosRun

open Mitos

def flagNames : List String :=
  ["--repos", "--out", "--workspace", "--mitos-root", "--gate", "--clones", "--pinned", "--expect",
    "--worker-cache", "--result-cache", "--jobs"]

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
    [--gate <exe>] [--clones <dir>] [--pinned <corpus> [--expect <tsv>]] [--worker-cache <dir>] [--result-cache <dir>] [--jobs <1..4>] \
    | {program} providers <graph.json>"

def usage : String := usageFor "mitos-run" "graph"

def parseArgs : List String → Except String Args
  | "graph" :: rest => do
    let kv ← parseFlags rest []
    let get (f : String) : Option System.FilePath := (kv.lookup f).map System.FilePath.mk
    let some repos := get "--repos" | throw "--repos is required"
    let some out := get "--out" | throw "--out is required"
    if (get "--expect").isSome && (get "--pinned").isNone then throw "--expect needs --pinned"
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
             clones := get "--clones", pinned := get "--pinned", expect := get "--expect",
             workerCache := get "--worker-cache", resultCache := get "--result-cache" }
  | _ => .error usage

/-- The text of a message with every character outside printable ASCII replaced by `?`, so that no
text a repository, a worker or git holds can steer the terminal. -/
def printable (s : String) : String :=
  s.map fun c => if 0x20 ≤ c.toNat && c.toNat ≤ 0x7e then c else '?'

theorem printable_length (s : String) : (printable s).length = s.length := by
  simp [printable, String.length_map]

/-- Write `graph.md`, then `graph.json` through a temporary file and a rename, so a partial
`graph.json` never stays. -/
def writeOutputs (out : System.FilePath) (rep : Report) : IO Unit := do
  IO.FS.writeFile (out / "graph.md") (renderMd rep)
  let tmp := out / "graph.json.tmp"
  IO.FS.writeFile tmp ((Lean.toJson (GraphJson.ofReport rep)).compress ++ "\n")
  IO.FS.rename tmp (out / "graph.json")

/-- The whole run: `.aborted` when any phase before the graph, or a write after it, fails, an IO
error included; then no `graph.json` and no `graph.md` stay. -/
def graphRun (a : Args) : IO Outcome := do
  let r ← try ExceptT.run (graphPhases a) catch e => pure (.error s!"{e}")
  match r with
  | .error why => return .aborted why
  | .ok rep =>
    try
      timed' "write" (writeOutputs a.out rep)
      return .finished rep
    catch e =>
      for f in ["graph.md", "graph.json", "graph.json.tmp"] do
        try IO.FS.removeFile (a.out / f) catch _ => pure ()
      return .aborted s!"{e}"
where
  timed' (name : String) (x : IO Unit) : IO Unit := do
    let t0 ← IO.monoMsNow
    x
    IO.eprintln s!"mitos-run: phase {name}: {(← IO.monoMsNow) - t0} ms"

/-- `mitos-run graph`: the exit code is `Outcome.exitCode`; graph.json and graph.md are written
only when the run finished. -/
def graphMain (args : List String) : IO UInt32 := do
  if let ["providers", file] := args then
    match (← (readText file).run) >>= readProviders with
    | .error why => IO.eprintln (printable why); return 2
    | .ok lines =>
      for line in lines do IO.println (printable line)
      return 0
  match parseArgs args with
  | .error e => IO.eprintln (printable e); return 2
  | .ok a =>
    let o ← graphRun a
    match o with
    | .aborted why => IO.eprintln s!"mitos-run: {printable why}"
    | .finished rep => IO.println (printable s!"mitos-run: {rep.graph.facts.length} facts, {rep.graph.evidence.length} edges, exit {o.exitCode}")
    return o.exitCode

def verifyUsage : String :=
  "mitos verify <graph.json> --repos <tsv> [--rescan] [--clones <dir>] [--worker-cache <dir>] " ++
  "[--workspace <dir>] [--mitos-root <dir>] [--pinned <corpus> [--expect <tsv>]] [--jobs <1..4>]"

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

/-- IO glue. Read the report once and put temporary scan output in a fresh directory. -/
def verifyMain (file : String) (args : List String) : IO UInt32 := do
  if file.isEmpty || file.startsWith "--" then
    IO.eprintln verifyUsage
    return 2
  try
    IO.FS.withTempDir fun tmp => do
      let input : RunM (Bool × GraphJson × Report) := do
        let (a, replay) ← orAbort "arguments" (verifyArgs (tmp / "scan") args)
        let some text := String.fromUTF8? (← IO.FS.readBinFile file)
          | throw "graph.json is not UTF-8"
        let g ← orAbort "graph.json" ((Lean.Json.parse text).bind Verify.decode)
        let checked ← Verify.expected a replay g
        return (replay, g, checked)
      match ← input.run with
      | .error msg => IO.eprintln s!"mitos verify: {printable msg}"; return 2
      | .ok (replay, g, checked) =>
        unless Verify.accepts g checked do
          IO.eprintln s!"mitos verify: {if replay then "rescan" else "supplied facts"}: {Verify.diagnosis g checked}"
          return 1
        if replay then
          IO.println "Full rescan matched all selected inputs with the result cache disabled."
        else
          IO.println "Verified supplied facts only. Completeness requires --rescan."
        IO.println s!"{g.facts.length} facts, {g.edges.length} edges, {g.unresolved.length} unresolved"
        if !g.skipped.isEmpty || g.notUtf8Paths != 0 then
          IO.println s!"Incomplete coverage: {g.skipped.length} skipped, {g.notUtf8Paths} non-UTF8 paths."
        return 0
  catch e =>
    IO.eprintln s!"mitos verify: {printable e.toString}"
    return 2

def productUsage : IO UInt32 := do
  IO.eprintln (usageFor "mitos" "scan" ++
    " | mitos consumers <key> --report <graph.json>" ++
    " | mitos explain <consumer> <provider> --report <graph.json> | " ++ verifyUsage)
  return 2

/-- File and terminal glue. No repository or worker is needed for a query. -/
def queryMain (q : Query.Request) (file : String) : IO UInt32 := do
  if file.isEmpty || file.startsWith "--" then return ← productUsage
  match ← (IO.FS.readFile file).toBaseIO with
  | .error why => IO.eprintln (printable s!"cannot read report {file}: {why}"); return 1
  | .ok text =>
    match readGraphJson text with
    | .error why => IO.eprintln (printable why); return 2
    | .ok g =>
      for line in Query.lines q g do IO.println (printable line)
      return 0

/-- One parser owns all scan options, including cache restrictions. Offline
queries read just the named file. Verification requires trusted inputs. -/
def productMain : List String → IO UInt32
  | "verify" :: file :: args => verifyMain file args
  | "scan" :: args => graphMain ("graph" :: args)
  | ["providers", file] => graphMain ["providers", file]
  | ["consumers", key, "--report", file] =>
    if key.isEmpty || key.startsWith "--" then productUsage else queryMain (.consumers key) file
  | ["explain", c, p, "--report", file] =>
    if validName c && validName p then queryMain (.explain c p) file else productUsage
  | _ => productUsage

theorem productMain_verify (file : String) (args : List String) :
    productMain ("verify" :: file :: args) = verifyMain file args := rfl

/-- All flag lists, including invalid ones, select exactly the existing IO action. -/
theorem productMain_scan (args : List String) :
    productMain ("scan" :: args) = graphMain ("graph" :: args) := rfl

theorem productMain_providers (file : String) :
    productMain ["providers", file] = graphMain ["providers", file] := rfl

theorem productMain_consumers (key file : String) (h : key.isEmpty = false)
    (hf : key.startsWith "--" = false) :
    productMain ["consumers", key, "--report", file] = queryMain (.consumers key) file := by
  simp [productMain, h, hf]

theorem productMain_explain (c p file : String) (hc : validName c = true) (hp : validName p = true) :
    productMain ["explain", c, p, "--report", file] = queryMain (.explain c p) file := by
  simp [productMain, hc, hp]

end MitosRun
