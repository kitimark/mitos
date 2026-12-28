import Demo.Proofs

namespace Demo.Parts
open Demo.Impl

abbrev short : Nat → Nat := pick

def count (n : Nat) : Nat := go n
where
  go : Nat → Nat
    | 0 => pick 0
    | n + 1 => go n

structure Config where
  size : Nat := pick 5

class Has (n : Nat) where
  val : Nat

instance : Has (pick 1) := ⟨pick 2⟩

def bounded : Fin 5 := ⟨pick 4, by unfold pick; decide⟩

variable (h : Spec.Keeps pick)

include h in
theorem uses_variable : (0 : Nat) = 0 := rfl

theorem no_variable : (0 : Nat) = 0 := rfl

example : pick 6 = 6 := rfl

local notation "aim" => Demo.Impl.pick

def noted : Nat := aim 7

#guard pick 8 == 8

axiom assumed : Spec.Keeps pick

private theorem hidden : pick 9 = 9 := rfl

@[simp] theorem marked : pick 10 = 10 := rfl

theorem rewritten : (10 : Nat) = pick 10 := by simp

end Demo.Parts
