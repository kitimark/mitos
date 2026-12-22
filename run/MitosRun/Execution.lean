module

public import MitosRun.WorkerResponse

@[expose] public section

/-!
Run one plugin at a time. Within each path-list budget, give contiguous groups of
files to independent gate calls and collect their responses in input order. The gate retains
its per-file sandbox, acceptance checks and worker cache.
-/

namespace MitosRun

open Mitos

abbrev RunM := ExceptT String IO

def orAbort {α : Type} (ctx : String) : Except String α → RunM α
  | .ok a => pure a
  | .error e => throw s!"{ctx}: {e}"

/-- Where the run calls the gate and reads the workspace. -/
structure Setting where
  gate : String
  ws : System.FilePath
  root : System.FilePath
  work : System.FilePath
  /-- `extract`'s `--cache`: each plugin's worker is built once for `select` and `run`, and not at
  all when a cache that outlives the run already holds it. -/
  cache : System.FilePath

/-- One slot is implicit. Split the remaining work evenly, rounding up the first group. -/
def splitJobs {α : Type} : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | k + 1, x :: xs =>
    let width := xs.length / (k + 2)
    (x :: xs.take width) :: splitJobs k (xs.drop width)

theorem splitJobs_flatten {α : Type} (extra : Nat) (xs : List α) :
    (splitJobs extra xs).flatten = xs := by
  induction extra generalizing xs with
  | zero => cases xs <;> simp [splitJobs]
  | succ k ih => cases xs <;> simp [splitJobs, ih]

theorem splitJobs_bound {α : Type} (extra : Nat) (xs : List α) :
    (splitJobs extra xs).length ≤ extra + 1 := by
  induction extra generalizing xs with
  | zero => cases xs <;> simp [splitJobs]
  | succ k ih =>
    cases xs with
    | nil => simp [splitJobs]
    | cons x xs =>
      simp only [splitJobs, List.length_cons]
      exact Nat.succ_le_succ (ih _)

/-- Avoid paying for an extra gate invocation for fewer than 48 files per slot.
The largest measured configuration is four slots. A small nonempty chunk still runs once. -/
def jobGroups {α : Type} (jobs : Nat) (xs : List α) : List (List α) :=
  splitJobs (min (min jobs 4) (xs.length / 48) - 1) xs

theorem jobGroups_flatten {α : Type} (jobs : Nat) (xs : List α) :
    (jobGroups jobs xs).flatten = xs := splitJobs_flatten _ _

theorem jobGroups_bound {α : Type} (jobs : Nat) (xs : List α) (h : 0 < jobs) :
    (jobGroups jobs xs).length ≤ min jobs 4 := by
  unfold jobGroups
  apply Nat.le_trans (splitJobs_bound _ _)
  omega

/-- IO glue. Wait for every started gate before propagating an error. Traversing the handles
in input order keeps both the results and the choice of the first error deterministic. -/
def runGroups {α β : Type} (groups : List α) (act : Nat → α → IO β) : IO (List β) := do
  match groups with
  | [] => return []
  | [x] => return [← act 0 x]
  | _ =>
    let tasks ← groups.zipIdx.mapM fun (group, i) => IO.asTask (act i group) .dedicated
    let results ← tasks.mapM fun t => do pure (← IO.wait t)
    results.mapM IO.ofExcept

/-- The existing path budget still bounds each group. Each concurrent gate reads its own
NUL-separated path list. Apply the same protocol checks to every response. -/
def runAll (s : Setting) (plugin : Plugin) (srcs : List Source) (jobs : Nat := 4) :
    RunM (List (FileRow × Option (Source × List Run.Mark))) := do
  let mut out : Array (FileRow × Option (Source × List Run.Mark)) := #[]
  for c in chunks listBudget (fun (x : Source) => listCost x.work) srcs do
    let results ← runGroups (jobGroups jobs c) fun i group => do
      let paths := s.work / s!"{plugin.name}.run.{i}"
      let called ← extractRun s.gate s.ws s.root s.cache plugin.name plugin.digest paths
        (group.map (·.work))
      return settle plugin group called
    for result in results do
      out := out ++ (← orAbort "" result).toArray
  return out.toList

end MitosRun
