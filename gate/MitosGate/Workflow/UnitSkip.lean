module

public import MitosGate.Workflow.LaneResults
meta import MitosGate.Workflow.LaneResults

@[expose] public section

/-!
Which units a pull request's run skips, and what such a run can add to the ledger (`plan/ci-cache.md`, Skipping).
A run can skip every unit. A skipped unit did not run, so its green lane is no new pass:
else a receipt could renew itself for ever, or come back after a failure emptied the ledger.
-/

namespace MitosGate.Workflow.UnitSkip

open UnitCache CiSelect Units
open Ledger (Receipt)

/-- The units that the run skips. `us` are the units of its files with their keys. `alike` says that the command
`units`, which holds the table and makes the views, is the one of the base commit. -/
def skips (now : Nat) (alike : Bool) (ledger : List Receipt) (us : List (String × String)) : List String :=
  if alike then (Ledger.held now ledger us).map (·.1) else []

/-- **A skipped unit has a receipt that counts, for its own name and the key that it has now.** -/
theorem mem_skips : n ∈ skips now alike ledger us ↔
    alike = true ∧ ∃ k, (n, k) ∈ us ∧ ∃ r ∈ ledger, r.covers now (n, k) = true := by
  cases alike <;> simp [skips, Ledger.held]

/-- The receipt is for this name and key, whether or not it still counts. -/
def names (r : Receipt) (u : String × String) : Bool := r.unit == u.1 && r.key == u.2

/-- The units of a run that skipped by the ledger `used`, without those that it can have skipped. -/
def ran (used : List Receipt) (us : List (String × String)) : List (String × String) :=
  us.filter fun u => !used.any (names · u)

/-- **No skipped unit counts as one that ran.** -/
theorem not_mem_ran (hr : r ∈ used) (hc : r.covers now u = true) :
    u ∉ ran used us := by
  obtain ⟨-, h1, h2⟩ := Ledger.covers_iff.mp hc
  intro h
  have := (List.mem_filter.mp h).2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  exact this r hr (by simp [names, h1, h2])

/-- **A run gives a unit no receipt when the ledger it used had one for the same key.** -/
theorem new_of_mem_passes (h : x ∈ LaneResults.passes r (ran used us))
    (hr : y ∈ used) : ¬(y.unit = x.unit ∧ y.key = x.key) := by
  obtain ⟨u, hu, -, rfl⟩ := LaneResults.mem_passes.mp h
  rintro ⟨h1, h2⟩
  have := (List.mem_filter.mp hu).2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  exact this y hr (by simp_all [names])

/-! ## Fixtures -/

namespace Fixture

def suite : String := "gate-test/MitosGateTest/Suite/Imports.lean"
def us : List (String × String) := [(suite, "k1"), ("tools/PRTest/Suite/Land.lean", "k2"), ("check/kernel", "k3")]
def old : List Receipt := [⟨suite, "k1", 100, 7⟩, ⟨"check/kernel", "k3", 100, 7⟩]

#guard skips 200 true old us == [suite, "check/kernel"]
#guard skips 200 false old us == []
#guard skips 200 true old [(suite, "k9"), ("check/kernel", "k9")] == []
#guard skips (100 + Ledger.life) true old us == []
-- A receipt of another unit, though with this key.
#guard skips 200 true [⟨"tools/PRTest/Suite/Land.lean", "k1", 100, 7⟩] us == []
#guard (ran old us).map (·.1) == ["tools/PRTest/Suite/Land.lean"] && ran [] us == us
-- Four suites always run, one for each lane of `lake test`. A lane without a suite fails (`lean_test_shards`).
#guard always.length == 4

end Fixture

end MitosGate.Workflow.UnitSkip
