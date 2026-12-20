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

/-- Bind the omitted launches to the actual plan. The final reports alone need
not identify the text of a file with zero readings. -/
def omitted (ps : List (Source × Bool)) : List String :=
  (ps.filter Prod.snd).map (·.1.text)

theorem omitted_plan (xs : List Source) :
    omitted (plan xs) = (xs.filter absent).map (·.text) := by
  simp [omitted, plan, List.filter_map, Function.comp_def]

/-- Evidence from the independent full scan, in first-occurrence order, like
`runDistinct`. Count only successful, empty results covered by the proof. -/
def confirmed (plugins : List (String × String)) (version : String)
    (rows : List ResultCache.Row) : List String :=
  if plugins.any (fun (p, d) => covered p d version) then
    firstBy id (rows.filterMap fun
      | (fr, some (s, [])) =>
        if fr == (emptyRow s).1 && absent s then some s.text else none
      | _ => none)
  else []

theorem confirmed_sound {plugins version rows text} (h : text ∈ confirmed plugins version rows) :
    ("GoEnv", record) ∈ plugins ∧ version = "4.36.0" ∧
    (∃ s, emptyRow s ∈ rows ∧ s.text = text ∧ absent s) ∧ GoEnv.extractor.run text = [] := by
  unfold confirmed at h
  split at h
  · rename_i hc
    obtain ⟨⟨p, d⟩, hp, hd⟩ := List.any_eq_true.mp hc
    obtain ⟨rfl, rfl, rfl⟩ := covered_iff.mp hd
    have keys (xs : List String) : text ∈ firstBy id xs ↔ text ∈ xs := by
      simpa using firstBy_keys id text xs
    rw [keys, List.mem_filterMap] at h
    obtain ⟨⟨fr, row⟩, hr, hm⟩ := h
    match row with
    | none | some (_, _ :: _) => contradiction
    | some (s, []) =>
      simp only [Option.ite_some_none_eq_some, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, ha⟩, rfl⟩ := hm
      exact ⟨hp, rfl, ⟨s, hr, rfl, ha⟩, run_empty (absent_iff.mp ha).2⟩
  · contradiction

/-- IO glue for one independent scan, with no alternate gate or result cache.
Use the runner's ordinary selection, staging, duplicate retries and file checks. -/
def projection (a : Args) : RunM (Gathered × List String) := do
  let p ← prepare a
  let mut judged := #[]
  let written ← IO.mkRef ({} : Std.HashSet String)
  let trace ← IO.mkRef ([] : List String)
  for ((plugin, digest), (srcs, _)) in p.base.plugins.zip p.files do
    let fresh := fun (xs : List Source) => do
      stageOnce written xs
      if !covered plugin digest Lean.versionString then runAll p.setting plugin xs a.jobs
      else
        let ps := plan xs
        let pending := jobs ps
        let rows ← runAll p.setting plugin pending a.jobs
        let some result := ResultCache.fill (slots ps) rows | throw "GoEnv projection count mismatch"
        trace.modify (· ++ omitted ps)
        IO.eprintln s!"goenv-bench: projected {xs.length - pending.length} of {xs.length} launches"
        pure result
    let rows ← timed s!"run {plugin}" (runDistinct plugin srcs fresh)
    judged := judged ++ rows.toArray
  return (← p.finish a judged.toList, ← trace.get)

/-- IO glue. The observation examines full rows only, after timing. No failure
or refusal supplies a source for a prediction. -/
def observe (g : Gathered) : RunM (List String) := do
  unless g.plugins.any (fun (p, d) => covered p d Lean.versionString) do
    IO.eprintln "goenv-bench: no matching proof coverage, full execution only"
    return []
  let mut sources : Array Source := #[]
  let mut marks := 0
  for (fr, row) in g.judged do
    if fr.plugin != "GoEnv" then continue
    if let some (s, ms) := row then
      if absent s && !ms.isEmpty then throw "GoEnv mark on a predicted absence"
      sources := sources.push s
      marks := marks + ms.length
  let distinct := firstBy (·.text) sources.toList
  let texts := confirmed g.plugins Lean.versionString g.judged
  IO.eprintln s!"goenv-bench: observed {distinct.length} distinct successes, {texts.length} absences, {marks} readings"
  return texts

structure Sample where
  readings : List Run.Reading
  code : UInt32
  json : ByteArray
  md : ByteArray
  texts : List String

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
  let (g, trace) ← if project then projection a else do pure (← gather a, [])
  let r ← timed "assemble" (pure (assemble g))
  writeOutputs a.out r
  let elapsed := (← IO.monoMsNow) - start
  IO.eprintln s!"goenv-bench: {if project then "projection" else "full"} {elapsed} ms"
  let texts ← if project then pure trace else observe g
  return ⟨readingsAll g, (Outcome.finished r).exitCode, ← IO.FS.readBinFile (a.out / "graph.json"),
    ← IO.FS.readBinFile (a.out / "graph.md"), texts⟩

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

/-- Keep the full exit code. The flag means evidence for review only. Two
identical failures or two full runs cannot qualify a projection. -/
def assess (full trial : Sample) : Except String (UInt32 × Bool) := do
  let code ← compareSamples full trial
  if code != 0 then return (code, false)
  if full.texts != trial.texts then throw "projected inputs differ from confirmed empty results"
  return (code, !trial.texts.isEmpty)

theorem assess_iff {full trial : Sample} {code : UInt32} {review : Bool} :
    assess full trial = .ok (code, review) ↔
      same full trial ∧ full.code = code ∧ (code = 0 → full.texts = trial.texts) ∧
      review = (code == 0 && !trial.texts.isEmpty) := by
  by_cases h : same full trial
  · by_cases hc : full.code = 0
    · by_cases ht : full.texts = trial.texts <;>
        simp [assess, compareSamples, h, hc, ht, Except.bind, bind, pure, Except.pure] <;> grind
    · simp [assess, compareSamples, h, hc, Except.bind, bind, pure, Except.pure]
      grind
  · simp [assess, compareSamples, h, Except.bind, bind]

/-- With the control fields supplied by `measure`, a qualifying pair has no
failed or refused file, and every omitted text has an actual empty control row. -/
theorem review_control {full trial : Sample} {code : UInt32} {g : Gathered} {version : String}
    (hc : full.code = (Outcome.finished (assemble g)).exitCode)
    (ht : full.texts = confirmed g.plugins version g.judged)
    (h : assess full trial = .ok (code, true)) :
    (∀ fr ∈ g.judged.map Prod.fst, ∃ n, fr.ends = .read n) ∧
    (∀ text ∈ trial.texts, (∃ s, emptyRow s ∈ g.judged ∧ s.text = text ∧ absent s) ∧
      GoEnv.extractor.run text = []) := by
  obtain ⟨_, he, heq, ok⟩ := assess_iff.mp h
  have zero : code = 0 := by
    by_contra ne
    simp [ne] at ok
  obtain ⟨_, eq, clean⟩ := Outcome.exitCode_eq_zero_iff.mp (hc.symm.trans (he.trans zero))
  cases eq
  refine ⟨(assemble_clean_iff.mp clean).2.1, ?_⟩
  rw [← heq zero, ht]
  exact fun _ hm => (confirmed_sound hm).2.2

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
  let (code, review) ← orAbort "comparison" (assess base trial)
  IO.eprintln "goenv-bench: identical ordered readings, exit codes, graph.json and graph.md"
  if review then
    IO.eprintln s!"goenv-bench: {trial.texts.length} confirmed omissions for review only"
  else
    IO.eprintln "goenv-bench: no qualifying projection"
  IO.eprintln "goenv-bench: production requires full execution"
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

namespace Regression

def src : Source := ⟨⟨"repo", "", "rev", ""⟩, "f.go", "package p", "0"⟩
def duplicate := { src with path := "other.go", work := "1" }
def pins := [("GoEnv", record)]
def timedOut := judgeOne "GoEnv" src ⟨src.work, "timeout", []⟩
def refused : ResultCache.Row := ({ (emptyRow src).1 with ends := .refused .repeated }, none)

#guard confirmed pins "4.36.0" [emptyRow src, emptyRow duplicate] == omitted (plan [src])
#guard confirmed pins "4.36.0" [emptyRow src, emptyRow duplicate] == [src.text]
#guard confirmed [] "4.36.0" [emptyRow src] == []
#guard confirmed [("GoEnv", record ++ "0")] "4.36.0" [emptyRow src] == []
#guard confirmed pins "4.36.1" [emptyRow src] == []
#guard confirmed pins "4.36.0" [timedOut, refused] == []
#guard confirmed pins "4.36.0" [emptyRow {src with text := "/* Getenv */"}] == []

def clean : Sample := ⟨[], 0, ⟨#[]⟩, ⟨#[]⟩, [src.text]⟩
def unclean := { clean with code := 1 }
def noProjection := { clean with texts := [] }

#guard (assess clean clean).toOption == some (0, true)
#guard (assess unclean unclean).toOption == some (1, false)
#guard (assess noProjection noProjection).toOption == some (0, false)
#guard (assess unclean clean).toOption.isNone
#guard (assess clean noProjection).toOption.isNone
#guard (assess clean { clean with texts := ["package q"] }).toOption.isNone
#guard (assess clean { clean with texts := [src.text, src.text] }).toOption.isNone
#guard (assess { clean with texts := ["p", "q"] } { clean with texts := ["q", "p"] }).toOption.isNone
#guard (assess clean { clean with json := ⟨#[0]⟩ }).toOption.isNone
#guard (assess clean { clean with md := ⟨#[0]⟩ }).toOption.isNone

end Regression

end GoEnvBench

public def main (args : List String) : IO UInt32 := do
  try
    match ← (GoEnvBench.bench (args.headD "") args.tail).run with
    | .ok n => return n
    | .error e => IO.eprintln (MitosRun.printable e); return 2
  catch e =>
    IO.eprintln (MitosRun.printable e.toString)
    return 2
