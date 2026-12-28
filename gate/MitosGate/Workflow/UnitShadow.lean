module

public import MitosGate.Workflow.LaneResults
meta import MitosGate.Workflow.LaneResults

@[expose] public section

/-!
What a cache of every unit would skip in a run, against what failed in it (`plan/ci-cache.md`, Shadow mode). GitHub
says which jobs failed, and a job runs many units and other steps. So a red job is a suspect when it ran a unit whose
key the ledger held. A person reads its log: either the unit failed, and a skip would have hidden that, or something
else in the job did.
-/

namespace MitosGate.Workflow.UnitShadow

open UnitCache LaneResults

section

variable {held : List (String × String)}

/-- The job ended in failure or ran out of time, as `LaneResults.failed` reads it. -/
def red (j : Job) : Bool := j.2 == "failure" || j.2 == "timed_out"

/-- The job runs the unit. The nightly's cold job counts for every unit. -/
def runs (j : Job) (unit : String) : Bool :=
  j.1 == cold || (lanes unit).any fun l => j.1 == s!"lane ({l})"

/-- The red jobs that run a unit which would have been skipped. -/
def suspects (r : Run) (held : List (String × String)) : List Job :=
  r.jobs.filter fun j => red j && held.any (runs j ·.1)

/-- **A unit failed exactly when a red job runs it.** So the two readings of a run agree. -/
theorem failed_iff_red : LaneResults.failed r n = true ↔ ∃ j ∈ r.jobs, red j = true ∧ runs j n = true := by
  rw [LaneResults.failed_iff]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [red, runs, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, List.any_eq_true, and_comm]
  exact and_congr_right fun _ => or_congr_right
    (exists_congr fun _ => and_congr_right fun _ => beq_iff_eq.symm)

theorem mem_suspects : j ∈ suspects r held ↔ j ∈ r.jobs ∧ red j = true ∧ ∃ u ∈ held, runs j u.1 = true := by
  rw [suspects, List.mem_filter, Bool.and_eq_true, List.any_eq_true]

/-- **A run with no suspect failed in no unit that would have been skipped, and the other way round.** -/
theorem suspects_eq_nil : suspects r held = [] ↔ ∀ u ∈ held, LaneResults.failed r u.1 = false := by
  constructor
  · intro h u hu
    rw [← Bool.not_eq_true, failed_iff_red]
    rintro ⟨j, hj, hr, hn⟩
    exact List.not_mem_nil (h ▸ mem_suspects.mpr ⟨hj, hr, u, hu, hn⟩)
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
    obtain ⟨hj, hr, u, hu, hn⟩ := mem_suspects.mp hj
    exact absurd (failed_iff_red.mpr ⟨j, hj, hr, hn⟩) (by rw [h u hu]; decide)

/-- One line for a run: its id, its conclusion, its units with a key, those that a cache would skip, and the
suspects, by those of them that `ran`. Fields are parted by tabs. -/
def line (r : Run) (us held ran : List (String × String)) : String :=
  let bad := suspects r (held.filter ran.contains)
  "\t".intercalate [toString r.id, r.conclusion, toString us.length, toString held.length,
    if bad.isEmpty then "-" else ", ".intercalate (bad.map (·.1))]

end

/-! ## Fixtures -/

namespace Fixture

def kernel : String × String := ("check/kernel", "k1")
def contract : String × String := ("check/core-contract", "k2")
def boundary : String × String := ("check/run-boundary", "k3")
def plugin : String × String := ("examples/acme/Plugins/A.lean", "k4")
def table : List (String × String) := [kernel, contract, boundary, plugin]

def run : Run := ⟨7, 100, "failure",
  [("lane (kernel)", "failure"), ("lane (core)", "success"), ("lane (accept-0)", "timed_out"), ("rules", "failure")]⟩

#guard suspects run [kernel] == [("lane (kernel)", "failure")] && suspects run [contract, boundary] == []
#guard suspects run [plugin] == [("lane (accept-0)", "timed_out")] && suspects run [] == []
#guard line run table [kernel, contract] table == "7\tfailure\t4\t2\tlane (kernel)"
-- A unit that the run itself skipped is no suspect.
#guard line run table [kernel, contract] [contract] == "7\tfailure\t4\t2\t-"
#guard line run table [contract] table == "7\tfailure\t4\t1\t-"
#guard suspects { run with jobs := [(cold, "failure")] } [plugin] == [(cold, "failure")]

end Fixture

end MitosGate.Workflow.UnitShadow
