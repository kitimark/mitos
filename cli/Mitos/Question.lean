module

public import Mitos.Answer

@[expose] public section

/-!
# A question, which is only data
-/

set_option autoImplicit false

namespace Mitos

structure Question where
  name : String
  says : String
  steps : Steps
  /-- The points that count as answers. -/
  ends : List String
  /-- The points that have to lead on. One that does not is an answer too: "no check reads this file". -/
  mustLead : List String := []

/-- What was reached, had to lead on, and did not. It is printed before the answers. -/
def Answer.stuck (a : Answer) (q : Question) : List State :=
  (a.states.filter fun s => q.mustLead.contains s.point && !a.hops.any (·.before == s)).eraseDups

theorem Answer.mem_stuck {a : Answer} {q : Question} {s : State} :
    s ∈ a.stuck q ↔ s ∈ a.states ∧ s.point ∈ q.mustLead ∧ ∀ h ∈ a.hops, h.before ≠ s := by
  simp [Answer.stuck, List.mem_eraseDups]

end Mitos
