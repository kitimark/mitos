module

public import MitosRun
public import Score.Sources
meta import MitosRun.Pipeline

@[expose] public section

namespace Score.LiteralBench

open Mitos MitosRun

/-!
A paired experiment, never a scan mode. Only full execution writes the requested
snapshot. The other interval estimates the cost if the owner were to permit eliding
some launches. Its results live in a private temporary directory until comparison.
-/

/-- Each executable supplies one fixed target. The runner still submits every plugin
to the gate. Only the exact plugin, the digest of the sources that define the compiled extractor
(`Score.Sources.digest`) and the Lean version covered by this experiment can use the prediction in
its trial arm. -/
structure Target where
  plugin : String
  sources : String
  version : String
  candidate : String → Bool
  extractor : Extractor
  run_empty : ∀ {s}, candidate s = false → extractor.run s = []

variable (t : Target)

def covered (plugin digest version : String) : Bool :=
  plugin == t.plugin && digest == t.sources && version == t.version

theorem covered_iff {plugin digest version : String} :
    covered t plugin digest version ↔
      plugin = t.plugin ∧ digest = t.sources ∧ version = t.version := by
  simp [covered, and_assoc]

/-- Only a selected, successfully decoded, bounded source can reach this search. -/
def absent (s : Source) : Bool :=
  s.text.utf8ByteSize ≤ maxBlobBytes && !t.candidate s.text

theorem absent_iff {s : Source} :
    absent t s ↔ s.text.utf8ByteSize ≤ maxBlobBytes ∧ t.candidate s.text = false := by
  simp [absent]

/-- The row does not depend on the declaration: an empty reply has no mark to refuse. -/
def emptyRow (s : Source) : Row :=
  judgeOne ⟨t.plugin, t.sources, []⟩ s ⟨s.work, "ok", []⟩

/-- This equality is about the extractor's mathematical output. It cannot prove a
worker will start, exit successfully or meet its timeout. Always run the control. -/
theorem absent_row {p : Plugin} (hp : p.name = t.plugin) {s : Source} (h : absent t s) :
    judgeOne p s ⟨s.work, "ok", (t.extractor.run s.text).map Observation.mark⟩ =
      emptyRow t s := by
  rw [t.run_empty ((absent_iff t).mp h).2, emptyRow, ← hp]
  rfl

/-- Negative predictions apply only to a successful kernel result. An actual
failed worker cannot produce the predicted row, including a timeout. -/
theorem failed_distinct (p : Plugin) (s : Source) (r : Ran) (h : r.status ≠ "ok") :
    judgeOne p s r ≠ emptyRow t s := by
  intro eq
  have sameEnd := congrArg Row.ends eq
  simp [emptyRow, judgeOne, h, problem, marksProblem, undeclared] at sameEnd

def plan (xs : List Source) := xs.map fun s => (s, absent t s)

def slots (ps : List (Source × Bool)) :=
  ps.map fun (s, yes) => if yes then some (emptyRow t s) else none

def jobs (ps : List (Source × Bool)) := (ps.filter fun p => !p.2).map Prod.fst

/-- Rebuilding ordered rows from the remaining responses preserves every position
when the predicted rows agree. This premise is checked by full execution. -/
theorem restore (xs : List Source) (f : Source → Row)
    (ok : ∀ s, absent t s → f s = emptyRow t s) :
    ResultCache.fill (slots t (plan t xs)) ((jobs (plan t xs)).map f) = some (xs.map f) := by
  have js : jobs (plan t xs) = xs.filter fun s => !absent t s := by
    simp [jobs, plan, List.filter_map, Function.comp_def]
  have eq : slots t (plan t xs) = xs.map (fun s => if absent t s then some (f s) else none) := by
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
theorem projection_exact {plugin : Plugin} {digest version : String}
    (h : covered t plugin.name digest version)
    (xs : List Source) :
    let run := fun s : Source =>
      judgeOne plugin s ⟨s.work, "ok", (t.extractor.run s.text).map Observation.mark⟩
    plugin.name = t.plugin ∧ digest = t.sources ∧ version = t.version ∧
      ResultCache.fill (slots t (plan t xs)) ((jobs (plan t xs)).map run) = some (xs.map run) := by
  obtain ⟨name, sources, version⟩ := (covered_iff t).mp h
  exact ⟨name, sources, version, restore t xs _ fun _ yes => absent_row t name yes⟩

/-- Bind the omitted launches to the actual plan. The final snapshots alone need
not identify the text of a file with zero marks. -/
def omitted (ps : List (Source × Bool)) : List String :=
  (ps.filter Prod.snd).map (·.1.text)

theorem omitted_plan (xs : List Source) :
    omitted (plan t xs) = (xs.filter (absent t)).map (·.text) := by
  simp [omitted, plan, List.filter_map, Function.comp_def]

/-- Evidence from the independent full scan, in first-occurrence order, like
`runDistinct`. Count only successful, empty results covered by the proof. -/
def confirmed (plugins : List (String × String)) (version : String)
    (rows : List Row) : List String :=
  if plugins.any (fun (p, d) => covered t p d version) then
    firstBy id (rows.filterMap fun r =>
      if r.plugin == t.plugin && r.ends == .read [] && absent t r.src then some r.src.text else none)
  else []

theorem confirmed_sound {plugins version rows text} (h : text ∈ confirmed t plugins version rows) :
    (t.plugin, t.sources) ∈ plugins ∧ version = t.version ∧
    (∃ s, emptyRow t s ∈ rows ∧ s.text = text ∧ absent t s) ∧ t.extractor.run text = [] := by
  unfold confirmed at h
  split at h
  · rename_i hc
    obtain ⟨⟨p, d⟩, hp, hd⟩ := List.any_eq_true.mp hc
    obtain ⟨rfl, rfl, rfl⟩ := (covered_iff t).mp hd
    have keys (xs : List String) : text ∈ firstBy id xs ↔ text ∈ xs := by
      simpa using firstBy_keys id text xs
    rw [keys, List.mem_filterMap] at h
    obtain ⟨⟨plugin, s, ends⟩, hr, hm⟩ := h
    simp only [Option.ite_some_none_eq_some, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := hm
    exact ⟨hp, rfl, ⟨s, hr, rfl, ha⟩, t.run_empty ((absent_iff t).mp ha).2⟩
  · contradiction

/-- The target's plugin with the digest of its sources in the workspace that a scan read. The scan
gives the gate the digest it began with, so a file edited after that stops the scan. -/
def live (a : Args) : IO (List (String × String)) := do
  return [(t.plugin, ← Sources.digest a.mitosRoot t.plugin)]

/-- Only this separate program emits timing and observation lines. -/
def note (message : String) : IO Unit :=
  IO.eprintln s!"{t.plugin.toLower}-bench: {message}"

/-- IO glue for one independent scan, with no alternate gate or result cache.
Use the runner's ordinary selection, staging, duplicate retries and file checks. -/
def projection (a : Args) : RunM (Gathered × List String) := do
  let p ← prepare a
  let pins ← live t a
  let compiled := pins.any fun (p, d) => covered t p d Lean.versionString
  let mut judged := #[]
  let written ← IO.mkRef ({} : Std.HashSet String)
  let trace ← IO.mkRef ([] : List String)
  for (plugin, xs) in p.base.plugins.zip p.selected do
    let srcs := asked xs
    let fresh := fun (xs : List Source) => do
      stageOnce written xs
      if plugin.name != t.plugin || !compiled then runAll p.setting plugin xs a.jobs
      else
        let ps := plan t xs
        let pending := jobs ps
        let rows ← runAll p.setting plugin pending a.jobs
        let some result := ResultCache.fill (slots t ps) rows
          | throw s!"{t.plugin} projection count mismatch"
        trace.modify (· ++ omitted ps)
        note t s!"projected {xs.length - pending.length} of {xs.length} launches"
        pure result
    let rows ← timed s!"run {plugin.name}" (runDistinct plugin srcs fresh)
    judged := judged.push rows
  return (← p.finish judged.toList, ← trace.get)

/-- The rows of a run, one for each file that a worker was given. -/
def ran (g : Gathered) : List Row :=
  g.items.filterMap fun | .ran r => some r | .left _ => none

theorem mem_ran {g : Gathered} {r : Row} : r ∈ ran g ↔ .ran r ∈ g.items := by
  simp only [ran, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i <;> cases h
    exact hi
  · exact fun h => ⟨_, h, rfl⟩

/-- IO glue. The observation examines full rows only, after timing. No failure
or refusal supplies a source for a prediction. -/
def observe (a : Args) (g : Gathered) : RunM (List String) := do
  let pins ← live t a
  unless pins.any (fun (p, d) => covered t p d Lean.versionString) do
    note t "no matching proof coverage, full execution only"
    return []
  let mut sources : Array Source := #[]
  let mut marks := 0
  for row in ran g do
    if row.plugin != t.plugin then continue
    if let .read ms := row.ends then
      if absent t row.src && !ms.isEmpty then throw s!"{t.plugin} mark on a predicted absence"
      sources := sources.push row.src
      marks := marks + ms.length
  let distinct := firstBy (·.text) sources.toList
  let texts := confirmed t pins Lean.versionString (ran g)
  note t s!"observed {distinct.length} distinct successes, {texts.length} absences, {marks} readings"
  return texts

structure Sample where
  readings : List Run.Reading
  code : UInt32
  snapshot : ByteArray
  texts : List String

def same (a b : Sample) : Bool :=
  a.code == b.code && a.readings == b.readings && a.snapshot.data == b.snapshot.data

theorem same_iff {a b : Sample} :
    same a b ↔ a.code = b.code ∧ a.readings = b.readings ∧
      a.snapshot.data = b.snapshot.data := by
  simp [same, and_assoc]

/-- Both intervals include preparation, all plugins, assembly and the write.
Re-reading and comparing the snapshots is outside the measured intervals. -/
def measure (a : Args) (project : Bool) : RunM Sample := do
  let start ← IO.monoMsNow
  let (g, trace) ← if project then projection t a else do pure (← gather a, [])
  let s ← timed "assemble" do
    let some s := g.saved | throw "a row does not hold what the runner checked of it"
    return s
  writeSnapshot a.out s
  let elapsed := (← IO.monoMsNow) - start
  note t s!"{if project then "projection" else "full"} {elapsed} ms"
  let texts ← if project then pure trace else observe t a g
  return ⟨readingsAll g, (Outcome.finished s).exitCode, ← IO.FS.readBinFile (a.out / snapshotName), texts⟩

/-- Catch either scan's IO errors independently so both controls run on failure too. -/
def sample (a : Args) (project : Bool) : IO (Except String Sample) := do
  try (measure t a project).run catch e => return .error e.toString

/-- Always return an error for a mismatched projection. Never expose its snapshot. -/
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
    {pins : List (String × String)}
    (hc : full.code = (Outcome.finished g.snapshot).exitCode)
    (ht : full.texts = confirmed t pins version (ran g))
    (h : assess full trial = .ok (code, true)) :
    (∀ row ∈ ran g, ∃ ms, row.ends = .read ms) ∧
    (∀ text ∈ trial.texts, (∃ s, emptyRow t s ∈ ran g ∧ s.text = text ∧ absent t s) ∧
      t.extractor.run text = []) := by
  obtain ⟨_, he, heq, ok⟩ := assess_iff.mp h
  have zero : code = 0 := by
    by_contra ne
    simp [ne] at ok
  obtain ⟨_, eq, clean⟩ := Outcome.exitCode_eq_zero_iff.mp (hc.symm.trans (he.trans zero))
  cases eq
  refine ⟨fun row hr => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := file_mem (n := 0) (mem_ran.1 hr)
    have := clean_iff.1 clean _ hn
    cases he : row.ends with
    | read ms => exact ⟨ms, rfl⟩
    | failed | refused => simp [Item.file, Row.file, he, Snapshot.File.isFailed] at this
  rw [← heq zero, ht]
  exact fun _ hm => (confirmed_sound t hm).2.2

/-- The runner derives its default gate from the root argument. Changing
the root would redirect that gate just as an explicit override would. -/
def admissible (a : Args) : Bool :=
  a.gate.isNone && a.mitosRoot.toString == "." && a.resultCache.isNone

theorem admissible_iff {a : Args} :
    admissible a ↔ a.gate = none ∧ a.mitosRoot.toString = "." ∧ a.resultCache = none := by
  simp [admissible, and_assoc]

/-- Argument and process glue. No cache of results or alternate gate in either arm. -/
def bench (mode : String) (args : List String) : RunM UInt32 := do
  -- Check that this build has the workspace's extractor before a long trial. A scan still uses
  -- the gate and full fallback.
  if mode == "check" && args.isEmpty then
    let digest ← Sources.digest "." t.plugin
    unless covered t t.plugin digest Lean.versionString do
      throw s!"{t.plugin} benchmark coverage is stale. Build it again from this checkout and toolchain."
    IO.println s!"{t.plugin} sources and Lean version match the benchmark."
    return 0
  let a ← orAbort "arguments" (parseArgs ("graph" :: args))
  unless admissible a do
    throw "use the repository root and its default gate without --result-cache"
  if mode == "observe" then return (← measure t a false).code
  if mode != "full-first" && mode != "project-first" then
    throw "expected observe, full-first or project-first"
  if ← a.out.pathExists then throw "--out takes a new directory"
  -- Put the two timed scans on the same filesystem, under sibling paths.
  let (base, trial) ← (IO.FS.withTempDir fun tmp => do
    let full := { a with out := tmp / "full" }
    let b := { a with out := tmp / "projection" }
    if mode == "full-first" then
      let base ← sample t full false
      return (base, ← sample t b true)
    else
      let trial ← sample t b true
      return (← sample t full false, trial) : IO (Except String Sample × Except String Sample))
  let base ← orAbort "full" base
  if let some dir := a.out.parent then IO.FS.createDirAll dir
  IO.FS.createDir a.out
  let tmp := a.out / (snapshotName ++ ".tmp")
  IO.FS.writeBinFile tmp base.snapshot
  IO.FS.rename tmp (a.out / snapshotName)
  let trial ← orAbort "projection" trial
  let (code, review) ← orAbort "comparison" (assess base trial)
  note t "identical ordered readings, exit codes and snapshots"
  if review then
    note t s!"{trial.texts.length} confirmed omissions for review only"
  else
    note t "no qualifying projection"
  note t "production requires full execution"
  return code

def cli (t : Target) (args : List String) : IO UInt32 := do
  try
    match ← (bench t (args.headD "") args.tail).run with
    | .ok n => return n
    | .error e => IO.eprintln (MitosRun.printable e); return 2
  catch e =>
    IO.eprintln (MitosRun.printable e.toString)
    return 2

-- Regression fixtures run at elaboration in the evaluation lane.
#guard (decodeBlob ⟨#[0xff]⟩).toOption.isNone
#guard (decodeBlob (ByteArray.mk (Array.replicate (maxBlobBytes + 1) 0))).toOption.isNone

namespace Regression

def normal : Args := { repos := "test.tsv", out := "out" }
#guard admissible normal
#guard !admissible { normal with gate := some "elsewhere" }
#guard !admissible { normal with mitosRoot := "other" }
#guard !admissible { normal with resultCache := some "results" }

def src : Source := ⟨⟨"repo", "", "rev", ""⟩, "f.go", "package p", "0", .source, "blob"⟩
def duplicate := { src with path := "other.go", work := "1" }

/-- Each target exercises the same controls with a different plugin and literal. -/
def controlCases (target : Target) (other literal : String) : Bool :=
  let pin : Plugin := ⟨target.plugin, target.sources, []⟩
  let pins := [(target.plugin, target.sources)]
  let row := emptyRow target
  let timedOut := judgeOne pin src ⟨src.work, "timeout", []⟩
  let refused := { row src with ends := .refused .repeated }
  let wrong := judgeOne { pin with name := other } src ⟨src.work, "ok", []⟩
  let texts := confirmed target pins target.version
  texts [row src, row duplicate] == omitted (plan target [src]) &&
  texts [row src, row duplicate] == [src.text] &&
  confirmed target [] target.version [row src] == [] &&
  confirmed target [(target.plugin, target.sources ++ "0")] target.version [row src] == [] &&
  confirmed target pins "4.36.0" [row src] == [] &&
  texts [timedOut, refused, wrong] == [] &&
  texts [row {src with text := literal}] == []

def reading : Run.Reading :=
  ⟨"repo", "rev", "f.go", "import \"x\"", .extractor "GoImport", .source, [],
    ⟨"go.import", [("package", ⟨8, 1⟩)]⟩⟩

def clean : Sample := ⟨[], 0, ⟨#[]⟩, [src.text]⟩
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
#guard (assess clean { clean with readings := [reading] }).toOption.isNone
#guard (assess clean { clean with snapshot := ⟨#[0]⟩ }).toOption.isNone

end Regression

end Score.LiteralBench
