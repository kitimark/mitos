module

@[expose] public section

namespace MitosProtocol

/-- A plugin name or one component of its model path: `[A-Za-z][A-Za-z0-9_]*`.
This wire format is narrower than Lean's identifier syntax. -/
def validIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun x => x.isAlphanum || x == '_'

/-- An initial ASCII letter, with only letters, digits and underscores anywhere. -/
theorem validIdent_iff (s : String) :
    validIdent s = true ↔
      (∃ first tail, s.toList = first :: tail ∧ first.isAlpha = true) ∧
      ∀ c ∈ s.toList, c.isAlphanum = true ∨ c = '_' := by
  unfold validIdent
  cases s.toList with
  | nil => simp
  | cons first tail =>
    cases h : first.isAlpha <;> simp [h, Char.isAlphanum, List.all_eq_true]

end MitosProtocol
