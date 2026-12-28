module

import Lean.Data.Json
import Std.Time.Format

/-!
Read two saved GitHub REST responses from a trusted source. This local tool
measures runner use. Only the publisher verifies the comparison and PR head.
-/
namespace Bench.Hosted

open Lean (FromJson ToJson Json)

structure Request where
  pr : Nat
  comment : Nat
  run : Nat
  base : String

structure Repository where
  full_name : String
  deriving FromJson

structure Run where
  id : Nat
  repository : Repository
  path : String
  event : String
  display_title : String
  head_branch : String
  head_sha : String
  run_attempt : Nat
  status : String
  conclusion : String
  created_at : String
  deriving FromJson

structure Job where
  id : Nat
  name : String
  run_id : Nat
  run_attempt : Nat
  head_sha : String
  status : String
  conclusion : String
  labels : List String
  started_at : String
  completed_at : String
  deriving FromJson

structure Jobs where
  total_count : Nat
  jobs : List Job
  deriving FromJson

def matchesRun (q : Request) (r : Run) : Bool :=
  r.repository.full_name == "kitimark/mitos" && r.path == ".github/workflows/bench.yml" &&
  r.event == "issue_comment" && r.head_branch == "main" &&
  r.display_title == s!"Sample PR {q.pr} request {q.comment}" &&
  r.id == q.run && r.head_sha == q.base && r.run_attempt == 1 &&
  r.status == "completed" && r.conclusion == "success"

def matchesJob (q : Request) (j : Job) : Bool :=
  j.labels == ["ubuntu-24.04"] && j.run_id == q.run && j.head_sha == q.base &&
  j.run_attempt == 1 && j.status == "completed" && j.conclusion == "success"

def select (q : Request) (r : Run) (page : Jobs) : Option (Job × Job) := do
  let m ← page.jobs.find? (·.name == "measure")
  let p ← page.jobs.find? (·.name == "publish")
  if matchesRun q r && page.total_count == 2 && page.jobs.length == 2 &&
      m.id != p.id && matchesJob q m && matchesJob q p then some (m, p) else none

theorem select_bound {q r page m p} (h : select q r page = some (m, p)) :
    r.id = q.run ∧ r.head_sha = q.base ∧ r.run_attempt = 1 ∧ r.conclusion = "success" ∧
    ∀ j ∈ [m, p], j.run_id = q.run ∧ j.head_sha = q.base ∧ j.run_attempt = 1 ∧
      j.conclusion = "success" := by
  simp only [select, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · cases h
    rename_i ok
    simp only [matchesRun, matchesJob, Bool.and_eq_true, beq_iff_eq] at ok
    grind
  · contradiction

structure Cost where
  beforeMeasureSeconds : Nat
  measureSeconds : Nat
  betweenJobsSeconds : Nat
  publishSeconds : Nat
  elapsedSeconds : Nat
  runnerSeconds : Nat
  estimatedRunnerMinutes : Nat
  deriving ToJson

def minutes (seconds : Nat) := (seconds + 59) / 60

theorem rounded_up (s : Nat) : s ≤ minutes s * 60 ∧ minutes s * 60 < s + 60 := by
  unfold minutes
  omega

/-- GitHub reports UTC timestamps in whole seconds. Keep both gaps out of runner time. -/
def cost (created ms me ps pe : Int) : Option Cost :=
  if created ≤ ms ∧ ms ≤ me ∧ me ≤ ps ∧ ps ≤ pe then
    let m := (me - ms).toNat
    let p := (pe - ps).toNat
    some ⟨(ms - created).toNat, m, (ps - me).toNat, p, (pe - created).toNat,
      m + p, minutes m + minutes p⟩
  else none

theorem accounted {created ms me ps pe c} (h : cost created ms me ps pe = some c) :
    c.elapsedSeconds = c.beforeMeasureSeconds + c.runnerSeconds + c.betweenJobsSeconds ∧
    c.runnerSeconds = c.measureSeconds + c.publishSeconds ∧
    c.estimatedRunnerMinutes = minutes c.measureSeconds + minutes c.publishSeconds := by
  unfold cost at h
  split at h
  · cases h
    exact ⟨by dsimp; omega, rfl, rfl⟩
  · contradiction

def stamp (s : String) : Option Int := do
  let d ← (Std.Time.DateTime.fromISO8601String s).toOption
  if s.endsWith "Z" && d.toISO8601String == s then
    some d.toTimestamp.toSecondsSinceUnixEpoch.val
  else none

theorem stamp_utc {s t} (h : stamp s = some t) :
    s.endsWith "Z" ∧ ∃ d : Std.Time.DateTime, d.toISO8601String = s ∧
      d.toTimestamp.toSecondsSinceUnixEpoch.val = t := by
  simp only [stamp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, _, h⟩ := h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨ok.1, d, ok.2, Option.some.inj h⟩
  · contradiction

def report (q : Request) (run jobs : String) : Option Cost := do
  let r : Run ← (Json.parse run >>= Lean.fromJson?).toOption
  let page ← (Json.parse jobs >>= Lean.fromJson? (α := Jobs)).toOption
  let (m, p) ← select q r page
  cost (← stamp r.created_at) (← stamp m.started_at) (← stamp m.completed_at)
    (← stamp p.started_at) (← stamp p.completed_at)

theorem report_source {q run jobs c} (h : report q run jobs = some c) :
    ∃ r page m p, (Json.parse run >>= Lean.fromJson?).toOption = some r ∧
      (Json.parse jobs >>= Lean.fromJson?).toOption = some page ∧
      select q r page = some (m, p) := by
  simp only [report, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, page, hp, ⟨m, p⟩, selected, _⟩ := h
  exact ⟨r, page, m, p, hr, hp, selected⟩

end Bench.Hosted

-- Local IO glue. No token, network calls, checkout or artifact access.
public def main (args : List String) : IO UInt32 := do
  let [pr, comment, run, base, runFile, jobsFile] := args
    | IO.eprintln "usage: lean --run tools/Bench/Hosted.lean PR COMMENT RUN BASE run.json jobs.json"
      return 2
  let some n := pr.toNat? | return 2
  let some c := comment.toNat? | return 2
  let some r := run.toNat? | return 2
  unless n > 0 && c > 0 && r > 0 && base.length == 40 do return 2
  let some result := Bench.Hosted.report ⟨n, c, r, base⟩
      (← IO.FS.readFile runFile) (← IO.FS.readFile jobsFile)
    | IO.eprintln "No cost report. Check request, run, base, both job results and timestamps."
      return 1
  IO.println (Lean.toJson result).pretty
  return 0
