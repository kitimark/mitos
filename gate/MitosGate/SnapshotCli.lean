module

public import Lean.Data.Json
public import MitosGate.Snapshot.Fields
public import MitosGate.Speech.Syntax

@[expose] public section

open Lean (Json)

namespace MitosGate.SnapshotCli

open Snapshot
open Land (Sha Gate)
open Speech (Stamp)

def load (dir : System.FilePath) (name : String) : IO (Option Json) := do
  let p := dir / (name ++ ".json")
  unless ← p.pathExists do return none
  try
    return (Json.parse (← IO.FS.readFile p)).toOption
  catch _ => return none

def field (k : String) (j : Json) : Option Json := (j.getObjVal? k).toOption

def str (k : String) (j : Json) : Option String := (field k j).bind (·.getStr?.toOption)

def nat (k : String) (j : Json) : Option Nat := (field k j).bind (·.getNat?.toOption)

def bool (k : String) (j : Json) : Option Bool := (field k j).bind (·.getBool?.toOption)

def arr (j : Json) : Option (List Json) := j.getArr?.toOption.map Array.toList

def strNullAsEmpty (k : String) (j : Json) : Option String :=
  match field k j with
  | some .null => some ""
  | some (.str s) => some s
  | _ => none

def stamp (k : String) (j : Json) : Option Stamp := (str k j).bind (Speech.stamp? ·.toList)

/-- `gh api --paginate --slurp`: a list of one or more pages, each a list. -/
def pages (j : Json) : Option (List Json) := do
  let ps ← arr j
  if ps.isEmpty then none else (ps.mapM arr).map List.flatten

def stacksOf (j : Json) : Option (List Nat) := do
  let stacks ← pages j
  let prs ← stacks.mapM fun s => (field "pull_requests" s).bind arr >>= (·.mapM (nat "number"))
  return prs.flatten

def runNamed (repo : String) (check : Nat) (url : String) : Option Nat :=
  match url.splitOn "/" with
  | ["https:", "", "github.com", o, n, "actions", "runs", run, "job", job] =>
    if s!"{o}/{n}" == repo && job == toString check && !run.isEmpty && run.all Char.isDigit then
      run.toNat?
    else none
  | _ => none

def runOf (repo : String) (j : Json) (check : Nat) : Option Nat := do
  let runs ← ((← arr j).mapM fun p => (field "check_runs" p).bind arr).map List.flatten
  let c ← runs.find? (nat "id" · == some check)
  runNamed repo check (← str "details_url" c)

def jobsOf (attempt : Nat) (j : Json) : Option (List (Nat × String)) := do
  let ps ← arr j
  let total ← nat "total_count" (← ps.head?)
  let jobs ← (ps.mapM fun p => do
    unless nat "total_count" p == some total do none
    (field "jobs" p).bind arr).map List.flatten
  unless jobs.length == total do none
  jobs.mapM fun c => do
    unless nat "run_attempt" c == some attempt do none
    return (← nat "id" c, ← strNullAsEmpty "conclusion" c)

def checksOf (j : Json) : Option (List Check) := do
  let ps ← arr j
  let first ← ps.head?
  let total ← nat "total_count" first
  let runs ← (ps.mapM fun p => do
    unless nat "total_count" p == some total do none
    (field "check_runs" p).bind arr).map List.flatten
  unless runs.length == total do none
  runs.mapM fun c => do
    let app ← match field "app" c with
      | some .null => some ""
      | some a => str "slug" a
      | none => none
    return ⟨← nat "id" c, ← str "name" c, app, ← str "head_sha" c, ← str "status" c,
      ← strNullAsEmpty "conclusion" c⟩

private def ordinaryRun (repo : String) (number : Nat) (head main : Sha) (replayBase : Option Sha)
    (c : Check) (protection checks run : Json) : Option (Nat × Nat) := do
  let required ← field "required_status_checks" protection
  let requiredApps ← match field "checks" required with
    | none => some []
    | some rows => arr rows
  let rawChecks ← (← arr checks).mapM fun page => (field "check_runs" page).bind arr
  let rawCheck ← rawChecks.flatten.find? (fun row => nat "id" row == some c.id)
  let appId ← ((field "app" rawCheck).bind (nat "id")).filter (0 < ·)
  unless requiredApps.all (fun row => str "context" row == some "gate" &&
    ((field "app_id" row).bind (·.getInt?.toOption)).any (fun id => id == -1 || id == Int.ofNat appId)) do none
  let runId ← runOf repo checks c.id
  let attempt ← nat "run_attempt" run
  unless 0 < c.id && 0 < runId && 0 < attempt && nat "id" run == some runId &&
    str "path" run == some ".github/workflows/ci.yml" && str "event" run == some "pull_request" &&
    str "head_sha" run == some head && (field "repository" run).bind (str "full_name") == some repo &&
    (field "head_repository" run).bind (str "full_name") == some repo do none
  let prs ← (field "pull_requests" run).bind arr
  let [pr] := prs.filter (nat "number" · == some number) | none
  let base ← (field "base" pr).bind (str "sha")
  unless (base == main || replayBase == some base) &&
    (field "head" pr).bind (str "sha") == some head && (field "base" pr).bind (str "ref") == some "main" do none
  return (runId, attempt)

private def ordinaryJobs (runId attempt : Nat) (head : Sha) (c : Check) (j : Json) :
    Option (List (Nat × String)) := do
  let jobs ← jobsOf attempt j
  unless (jobs.map Prod.fst).Nodup && jobs.contains (c.id, c.conclusion) do none
  let rows ← (← arr j).mapM fun page => (field "jobs" page).bind arr
  unless rows.flatten.all (fun row => nat "run_id" row == some runId && str "head_sha" row == some head &&
    str "status" row == some "completed") do none
  let job ← rows.flatten.find? (nat "id" · == some c.id)
  unless str "name" job == some "gate" do none
  return jobs

private def completedConclusion (s : String) : Bool :=
  ["success", "failure", "cancelled", "skipped", "neutral", "timed_out", "stale",
   "action_required", "startup_failure"].contains s

@[no_expose]
def exactHeadCi (dir : System.FilePath) (repo : String) (number : Nat) (head main : Sha)
    (replayBase : Option Sha) : IO Gate := do
  let k := toString number
  let some checks ← load dir s!"ordinary-checks-{k}" | return .pending
  let some cs := checksOf checks | return .pending
  unless (cs.map (·.id)).Nodup do return .pending
  let some c := newest (cs.filter (isGate head)) | return .missing
  let some protection ← load dir "protection" | return .pending
  let some run ← load dir s!"ordinary-run-{k}" | return .pending
  let some (runId, attempt) := ordinaryRun repo number head main replayBase c protection checks run | return .pending
  unless str "status" run == some "completed" && c.status == "completed" do return .pending
  let some result := str "conclusion" run | return .pending
  unless completedConclusion result && completedConclusion c.conclusion do return .pending
  let some jobs := (← load dir s!"ordinary-jobs-{k}").bind (ordinaryJobs runId attempt head c) | return .pending
  unless jobs.all (fun job => 0 < job.1 && completedConclusion job.2) do return .pending
  if result == "failure" && ["success", "skipped"].contains c.conclusion &&
      jobs.any (fun job => job.1 != c.id && job.2 == "failure") then return .failure
  if c.conclusion == "success" && result != "success" then return .pending
  if result == "success" && ["failure", "cancelled", "timed_out"].contains c.conclusion then return .pending
  let mut notes := #[]
  if result == "cancelled" && attempt < rerunLimit && ["failure", "cancelled"].contains c.conclusion then
    for (id, jc) in jobs do
      if jc == "cancelled" then
        let some rows := (← load dir s!"ordinary-notes-{k}-{id}").bind pages | return .pending
        let some ns := rows.mapM (fun row => (str "message" row).filter (!·.isEmpty)) | return .pending
        notes := notes ++ ns.toArray
  return gateRead head [c] (some (.completed c.id head attempt result (jobs.map Prod.fst) notes.toList))

end MitosGate.SnapshotCli
