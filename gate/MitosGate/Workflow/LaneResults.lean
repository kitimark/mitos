module

public import MitosGate.Workflow.Units
public import MitosGate.Workflow.UnitCache.Ledger
public import MitosGate.Base.Text
meta import MitosGate.Workflow.Units
meta import MitosGate.Workflow.UnitCache.Ledger
meta import MitosGate.Base.Text

@[expose] public section

/-!
Which units passed or failed in one CI run, by the results of its jobs as GitHub lists them
(`plan/ci-cache.md`, Receipts). Nothing that the run itself wrote is read, since a pull request could
write it.

A lane runs many units, so a red lane counts as a failure of each of them. That empties the ledger more
often than it has to, and never keeps a receipt that a failure proves wrong.
-/

namespace MitosGate.Workflow.LaneResults

open Units UnitCache CiSelect Base.Text

/-- A job's name and its conclusion. -/
abbrev Job := String × String

/-- One run. `conclusion` is GitHub's, of the whole run, and `null` while a job is still open. -/
structure Run where
  id : Nat
  time : Nat
  conclusion : String
  jobs : List Job
  deriving DecidableEq, Repr

/-- The lanes of `ci.yml` that run the unit called `name`: one lane, or the shards of one family. -/
def lanes (name : String) : List String :=
  match name with
  | "check/core-contract" | "check/run-boundary" => ["core"]
  | "check/kernel" => ["kernel"]
  | "check/oracles" => ["eval"]
  | "check/gate-tests" => ["gate-tests-0"]
  | "check/run" => ["run-tests-0"]
  | _ => match segments name with
    | "eval" :: "mutants" :: _ => ["eval-1"]
    | "eval" :: "fixtures" :: _ => ["eval"]
    | "eval" :: "cheats" :: _ => ["cheat-shard-0", "cheat-shard-1", "cheat-shard-2"]
    | "examples" :: _ => ["accept", "accept-0"]
    | _ => ["lean-tests-0", "lean-tests-1", "lean-tests-2", "lean-tests-3"]

/-- The nightly's job that runs the checks on a cold tree. It is no lane, so its failure counts as a
failure of every unit, and its pass as a pass of none. -/
def cold : String := "full"

/-- The job `gate` succeeded, which needs `prove` and so every lane. The run itself can still be open, because
a job that only warns can outlast the merge. -/
def Run.green (r : Run) : Bool := r.jobs.contains ("gate", "success")

def ran (r : Run) (name : String) : List Job :=
  r.jobs.filter fun j => (lanes name).any fun l => j.1 == s!"lane ({l})"

/-- The unit's lanes ran and succeeded, in a run whose `gate` did. -/
def passed (r : Run) (name : String) : Bool :=
  r.green && !(ran r name).isEmpty && (ran r name).all (·.2 == "success")

/-- A job that runs the unit ended in failure or ran out of time. A cancelled job shows nothing. -/
def failed (r : Run) (name : String) : Bool :=
  (ran r name ++ r.jobs.filter (·.1 == cold)).any fun j => j.2 == "failure" || j.2 == "timed_out"

/-- The receipts that the run gives `us`, the units of the files it tested, with their keys. -/
def passes (r : Run) (us : List (String × String)) : List Ledger.Receipt :=
  (us.filter (passed r ·.1)).map fun (unit, key) => ⟨unit, key, r.time, r.id⟩

theorem mem_ran {j : Job} : j ∈ ran r n ↔ j ∈ r.jobs ∧ ∃ l ∈ lanes n, j.1 = s!"lane ({l})" := by
  rw [ran, List.mem_filter, List.any_eq_true]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => beq_iff_eq

/-- **A unit passed when `gate` did, one of its lanes ran, and each of them that ran succeeded.** -/
theorem passed_iff : passed r n = true ↔ r.green = true ∧
    (∃ j ∈ r.jobs, ∃ l ∈ lanes n, j.1 = s!"lane ({l})") ∧
      ∀ j ∈ r.jobs, (∃ l ∈ lanes n, j.1 = s!"lane ({l})") → j.2 = "success" := by
  rw [passed, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact exists_congr fun j => mem_ran
  · exact forall_congr' fun j => by rw [mem_ran, and_imp, beq_iff_eq]

/-- **A run of `ci.yml` gives no unit both a pass and a failure.** -/
theorem not_failed_of_passed (h : passed r n = true) (hc : ∀ j ∈ r.jobs, j.1 ≠ cold) :
    failed r n = false := by
  have good : ∀ j ∈ ran r n, j.2 = "success" := fun j hj =>
    (passed_iff.mp h).2.2 j (mem_ran.mp hj).1 (mem_ran.mp hj).2
  rw [failed, List.any_eq_false]
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · rw [good j hj]; decide
  · obtain ⟨hj, e⟩ := List.mem_filter.mp hj
    exact absurd (beq_iff_eq.mp e) (hc j hj)

/-- **A receipt comes only from a unit of the tested files whose lanes passed.** -/
theorem mem_passes : x ∈ passes r us ↔
    ∃ u ∈ us, passed r u.1 = true ∧ x = ⟨u.1, u.2, r.time, r.id⟩ := by
  rw [passes, List.mem_map]
  exact exists_congr fun u => by rw [List.mem_filter, and_assoc, eq_comm (b := x)]

theorem failed_iff : failed r n = true ↔
    ∃ j ∈ r.jobs, (j.1 = cold ∨ ∃ l ∈ lanes n, j.1 = s!"lane ({l})") ∧
      (j.2 = "failure" ∨ j.2 = "timed_out") := by
  rw [failed, List.any_eq_true]
  refine exists_congr fun j => ?_
  rw [List.mem_append, mem_ran, List.mem_filter, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    ← and_or_left, and_assoc, or_comm (a := ∃ l ∈ lanes n, _)]

/-- The text of a run: a line with its id, its end in Unix seconds and its conclusion, then a line for
each job with its name and conclusion. Fields are parted by tabs. -/
def Run.render (r : Run) : String :=
  s!"{r.id}\t{r.time}\t{r.conclusion}\n" ++ String.join (r.jobs.map fun j => s!"{j.1}\t{j.2}\n")

/-- The run that a text stands for, or nothing when `Run.render` would not write that text. -/
def Run.read (text : String) : Option Run := do
  let head :: rest := linesOf text | none
  let [id, time, conclusion] := splitStr '\t' head | none
  let some "" := rest.getLast? | none
  let jobs ← rest.dropLast.mapM fun l => match splitStr '\t' l with
    | [name, conclusion] => some (name, conclusion)
    | _ => none
  let r : Run := ⟨← parseNatStr id, ← parseNatStr time, conclusion, jobs⟩
  if r.render = text then some r else none

/-- **Every character of the text is accounted for**, so no line is dropped or read as another. -/
theorem Run.render_of_read (h : Run.read text = some r) : r.render = text := by
  unfold Run.read at h
  split at h
  · split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, _, -, _, -, h⟩ := h
        split at h
        · next e => exact Option.some.inj h ▸ e
        · cases h
      · cases h
    · cases h
  · cases h

/-- What the job summary says of an update. -/
def report (us : List Entry) (keyless : List String) (new refuted : List Ledger.Receipt) : List String :=
  let kept := us.filter fun u => new.any (·.unit == u.name)
  let absent := us.filter fun u => !new.any (·.unit == u.name)
  ["### Receipts of CI units", "",
    s!"{kept.length} of {us.length} units of main have a receipt, for {minutes kept} of {minutes us} \
      minutes of tests. A pull request skips the suites of lake test, the plugins, the cheat cases and \
      the run/ suites that have one (plan/ci-cache.md)."] ++
    (if absent.isEmpty then [] else
      ["", s!"No receipt: {", ".intercalate (absent.map fun u => s!"`{u.name}`")}"]) ++
    (if keyless.isEmpty then [] else
      ["", s!"No key: {", ".intercalate (keyless.map fun n => s!"`{n}`")}"]) ++
    refuted.flatMap fun r => ["", s!"**The ledger was emptied:** `{r.unit}` failed with the key that \
      run {r.run} passed it with."]

/-! ## Fixtures -/

namespace Fixture


def pr : Run :=
  ⟨7, 100, "success", [("build", "success"), ("lane (core)", "success"), ("lane (eval)", "success"),
    ("lane (lean-tests-0)", "success"), ("lane (lean-tests-1)", "success"), ("gate", "success")]⟩

def suite : String := "gate-test/MitosGateTest/Suite/Imports.lean"

#guard passed pr "check/core-contract" && passed pr suite && passed pr "eval/fixtures/toy"
#guard !passed pr "check/kernel" && !failed pr "check/kernel" && !passed pr "eval/cheats/admit"
#guard !passed { pr with jobs := pr.jobs.erase ("gate", "success") } suite
#guard !passed { pr with jobs := ("gate", "failure") :: pr.jobs.erase ("gate", "success") } suite
-- A warning that is still open, or that failed, takes no pass away.
#guard passed { pr with conclusion := "null", jobs := ("mutants-warn", "null") :: pr.jobs } suite
-- A run that was cancelled after a job failed still shows the failure, and no pass.
#guard failed { pr with conclusion := "cancelled", jobs := [("lane (kernel)", "failure")] } "check/kernel"
#guard !passed { pr with conclusion := "cancelled", jobs := pr.jobs.erase ("gate", "success") } suite
#guard !passed { pr with jobs := ("lane (lean-tests-2)", "cancelled") :: pr.jobs } suite
#guard failed { pr with jobs := ("lane (lean-tests-2)", "failure") :: pr.jobs } suite
#guard !failed { pr with jobs := ("lane (eval-1)", "failure") :: pr.jobs } "check/oracles"
#guard failed { pr with jobs := [("full", "failure")] } "check/kernel"
#guard !passed { pr with jobs := [("full", "success")] } "check/kernel"
#guard Run.read "7\t100\tsuccess\nbuild\tsuccess\nlane (core)\tfailure\n" ==
  some ⟨7, 100, "success", [("build", "success"), ("lane (core)", "failure")]⟩
#guard Run.read "7\t100\tsuccess\nbuild\tsuccess" == none && Run.read "" == none
#guard Run.read "7\t100\tsuccess\nbuild\n" == none && Run.read "7\tx\tsuccess\n" == none

end Fixture

end MitosGate.Workflow.LaneResults
