module

import MitosRun
import Score.GoEnv
meta import Score.GoEnv
meta import MitosRun.Pipeline

namespace GoEnvBench

open Mitos MitosRun Score.GoEnv

/-!
A paired experiment, never a scan mode. Only full execution writes the requested
report. The other interval estimates the cost if the owner were to permit eliding
some launches. Its results live in a private temporary directory until comparison.
-/

/-- SHA-256 of the entire accepted GoEnv record. The gate checks that record against
the plugin, model lock, core, both challenges, manifest and toolchain during select.
Other accepted records still run in full, even if the plugin has the same name. -/
def record := "427e6ec1de02ebca9b5b27f859e99a6172509162a6ab532d20b1fe0ad0b015f6"

def covered (plugin digest version : String) : Bool :=
  plugin == "GoEnv" && digest == record && version == "4.36.0"

theorem covered_iff {plugin digest version : String} :
    covered plugin digest version ↔
      plugin = "GoEnv" ∧ digest = record ∧ version = "4.36.0" := by
  simp [covered, and_assoc]

/-- Only a selected, successfully decoded, bounded source can reach this search. -/
def absent (s : Source) : Bool :=
  s.text.utf8ByteSize ≤ maxBlobBytes && !candidate s.text

theorem absent_iff {s : Source} :
    absent s ↔ s.text.utf8ByteSize ≤ maxBlobBytes ∧ candidate s.text = false := by
  simp [absent]

/-- A mark from the exact extractor implies a byte infix in the very blob decoded
by the runner, including when the surrounding text is non-ASCII or invalid Go. -/
theorem mark_bytes {b : ByteArray} {s : String} {m : Run.Mark}
    (hb : decodeBlob b = .ok s) (hm : m ∈ (GoEnv.extractor.run s).map markOf) :
    ∃ pre post : ByteArray, b = pre ++ "Getenv".toUTF8 ++ post ∨
      b = pre ++ "LookupEnv".toUTF8 ++ post := by
  obtain ⟨f, hf, _⟩ := List.mem_map.mp hm
  rw [← decodeBlob_bytes _ _ hb]
  exact candidate_bytes (holds_candidate (GoEnv.mem_run.mp hf))

def emptyRow (s : Source) : ResultCache.Row := judgeOne "GoEnv" s ⟨s.work, "ok", []⟩

/-- This equality is about the extractor's mathematical output. It cannot prove a
worker will start, exit successfully or meet its timeout. Always run the control. -/
theorem absent_row {s : Source} (h : absent s) :
    judgeOne "GoEnv" s ⟨s.work, "ok", (GoEnv.extractor.run s.text).map markOf⟩ =
      emptyRow s := by
  rw [run_empty (absent_iff.mp h).2]
  rfl

/-- Negative predictions apply only to a successful kernel result. An actual
failed worker cannot produce the predicted row, including a timeout. -/
theorem failed_distinct (s : Source) (r : Ran) (h : r.status ≠ "ok") :
    judgeOne "GoEnv" s r ≠ emptyRow s := by
  intro eq
  have sameEnd := congrArg (fun row : ResultCache.Row => row.1.ends) eq
  simp [emptyRow, judgeOne_fst_ends, h, marksProblem] at sameEnd

def plan (xs : List Source) := xs.map fun s => (s, absent s)

def slots (ps : List (Source × Bool)) :=
  ps.map fun (s, yes) => if yes then some (emptyRow s) else none

def jobs (ps : List (Source × Bool)) := (ps.filter fun p => !p.2).map Prod.fst

/-- Rebuilding ordered rows from the remaining responses preserves every position
when the predicted rows agree. This premise is checked by full execution. -/
theorem restore (xs : List Source) (f : Source → ResultCache.Row)
    (ok : ∀ s, absent s → f s = emptyRow s) :
    ResultCache.fill (slots (plan xs)) ((jobs (plan xs)).map f) = some (xs.map f) := by
  have js : jobs (plan xs) = xs.filter fun s => !absent s := by
    simp [jobs, plan, List.filter_map, Function.comp_def]
  have eq : slots (plan xs) = xs.map (fun s => if absent s then some (f s) else none) := by
    rw [slots, plan, List.map_map]
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply]
    split
    · rename_i h
      rw [ok s h]
    · rfl
  rw [js, eq, ResultCache.fill_partition]
  rfl

/-- For the pinned implementation and model, supplying the successful extractor
results at just the remaining positions reconstructs the entire list of rows. -/
theorem projection_exact {plugin digest version : String} (h : covered plugin digest version)
    (xs : List Source) :
    let run := fun s : Source =>
      judgeOne plugin s ⟨s.work, "ok", (GoEnv.extractor.run s.text).map markOf⟩
    plugin = "GoEnv" ∧ digest = record ∧ version = "4.36.0" ∧
      ResultCache.fill (slots (plan xs)) ((jobs (plan xs)).map run) = some (xs.map run) := by
  obtain ⟨rfl, rfl, rfl⟩ := covered_iff.mp h
  exact ⟨rfl, rfl, rfl, restore xs _ fun _ yes => absent_row yes⟩

/-- IO glue for one independent scan, with no alternate gate or result cache.
Use the runner's ordinary selection, staging, duplicate retries and file checks. -/
def projection (a : Args) : RunM Gathered := do
  let p ← prepare a
  let mut judged := #[]
  let written ← IO.mkRef ({} : Std.HashSet String)
  for ((plugin, digest), (srcs, _)) in p.base.plugins.zip p.files do
    let fresh := fun (xs : List Source) => do
      stageOnce written xs
      if !covered plugin digest Lean.versionString then runAll p.setting plugin xs a.jobs
      else
        let ps := plan xs
        let pending := jobs ps
        let rows ← runAll p.setting plugin pending a.jobs
        let some result := ResultCache.fill (slots ps) rows | throw "GoEnv projection count mismatch"
        IO.eprintln s!"goenv-bench: projected {xs.length - pending.length} of {xs.length} launches"
        pure result
    let rows ← timed s!"run {plugin}" (runDistinct plugin srcs fresh)
    judged := judged ++ rows.toArray
  p.finish a judged.toList

/-- IO glue. The observation examines full rows only, after timing. No failure
or refusal supplies a source for a prediction. -/
def observe (g : Gathered) : RunM Unit := do
  unless g.plugins.any (fun (p, d) => covered p d Lean.versionString) do
    IO.eprintln "goenv-bench: no matching proof coverage, full execution only"
    return
  let mut sources : Array Source := #[]
  let mut marks := 0
  for (fr, row) in g.judged do
    if fr.plugin != "GoEnv" then continue
    if let some (s, ms) := row then
      if absent s && !ms.isEmpty then throw "GoEnv mark on a predicted absence"
      sources := sources.push s
      marks := marks + ms.length
  let distinct := firstBy (·.text) sources.toList
  let n := (distinct.filter absent).length
  IO.eprintln s!"goenv-bench: observed {distinct.length} distinct successes, {n} absences, {marks} readings"

structure Sample where
  readings : List Run.Reading
  code : UInt32
  json : ByteArray
  md : ByteArray

def same (a b : Sample) : Bool :=
  a.code == b.code && a.readings == b.readings && a.json.data == b.json.data &&
    a.md.data == b.md.data

theorem same_iff {a b : Sample} :
    same a b ↔ a.code = b.code ∧ a.readings = b.readings ∧
      a.json.data = b.json.data ∧ a.md.data = b.md.data := by
  simp [same, and_assoc]

/-- Both intervals include preparation, all plugins, assembly and both writes.
Re-reading and comparing the reports is outside the measured intervals. -/
def measure (a : Args) (project : Bool) : RunM Sample := do
  let start ← IO.monoMsNow
  let g ← if project then projection a else gather a
  let r ← timed "assemble" (pure (assemble g))
  writeOutputs a.out r
  let elapsed := (← IO.monoMsNow) - start
  IO.eprintln s!"goenv-bench: {if project then "projection" else "full"} {elapsed} ms"
  unless project do observe g
  return ⟨readingsAll g, (Outcome.finished r).exitCode, ← IO.FS.readBinFile (a.out / "graph.json"),
    ← IO.FS.readBinFile (a.out / "graph.md")⟩

/-- Catch either scan's IO errors independently so both controls run on failure too. -/
def sample (a : Args) (project : Bool) : IO (Except String Sample) := do
  try (measure a project).run catch e => return .error e.toString

/-- Always return an error for a mismatched projection. Never expose its graph. -/
def compareSamples (full trial : Sample) : Except String UInt32 :=
  if same full trial then .ok full.code else .error "projection differs from full execution"

theorem compareSamples_ok {full trial : Sample} {code : UInt32} :
    compareSamples full trial = .ok code ↔ same full trial ∧ full.code = code := by
  unfold compareSamples
  split <;> simp_all

/-- Argument and process glue. No cache of results or alternate gate in either arm. -/
def bench (mode : String) (args : List String) : RunM UInt32 := do
  -- Check the live pin before a long trial. Even unrelated model proofs can
  -- change the shared model lock. A scan still uses the gate and full fallback.
  if mode == "check" && args.isEmpty then
    let digest ← recordDigest "examples/acme" "GoEnv"
    unless covered "GoEnv" digest Lean.versionString do
      throw "GoEnv benchmark coverage is stale. Check the acceptance record and toolchain."
    IO.println "GoEnv record and Lean version match the benchmark."
    return 0
  let a ← orAbort "arguments" (parseArgs ("graph" :: args))
  if a.gate.isSome || a.resultCache.isSome then throw "no --gate or --result-cache in this benchmark"
  if mode == "observe" then return (← measure a false).code
  if mode != "full-first" && mode != "project-first" then
    throw "expected observe, full-first or project-first"
  if ← a.out.pathExists then throw "--out takes a new directory"
  -- Put the two timed scans on the same filesystem, under sibling paths.
  let (base, trial) ← (IO.FS.withTempDir fun tmp => do
    let full := { a with out := tmp / "full" }
    let b := { a with out := tmp / "projection" }
    if mode == "full-first" then
      let base ← sample full false
      return (base, ← sample b true)
    else
      let trial ← sample b true
      return (← sample full false, trial) : IO (Except String Sample × Except String Sample))
  let base ← orAbort "full" base
  if let some dir := a.out.parent then IO.FS.createDirAll dir
  IO.FS.createDir a.out
  IO.FS.writeBinFile (a.out / "graph.md") base.md
  IO.FS.writeBinFile (a.out / "graph.json.tmp") base.json
  IO.FS.rename (a.out / "graph.json.tmp") (a.out / "graph.json")
  let trial ← orAbort "projection" trial
  let code ← orAbort "comparison" (compareSamples base trial)
  IO.eprintln "goenv-bench: identical ordered readings, exit codes, graph.json and graph.md"
  return code

-- Regression fixtures run at elaboration in the evaluation lane.
#guard covered "GoEnv" record "4.36.0"
#guard !covered "GoEnv" record "4.36.1"
#guard !covered "GoEnv" (record ++ "0") "4.36.0"
#guard !covered "GoImport" record "4.36.0"
#guard !covered "GoEnv" "" "4.36.0"
#guard !candidate "package p; /* unclosed"
#guard !candidate "import \"os\"; os.Get/* comment */env(\"x\")"
#guard candidate "/* LookupEnv */"
#guard candidate "import δ \"os\"; δ.Getenv(\"雪\")"
#guard candidate "import . \"os\"; LookupEnv(\"Ω\")"
#guard (decodeBlob ⟨#[0xff]⟩).toOption.isNone
#guard (decodeBlob (ByteArray.mk (Array.replicate (maxBlobBytes + 1) 0))).toOption.isNone

end GoEnvBench

public def main (args : List String) : IO UInt32 := do
  try
    match ← (GoEnvBench.bench (args.headD "") args.tail).run with
    | .ok n => return n
    | .error e => IO.eprintln (MitosRun.printable e); return 2
  catch e =>
    IO.eprintln (MitosRun.printable e.toString)
    return 2
