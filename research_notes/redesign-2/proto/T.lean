@[simp] theorem f0 (n : Nat) : n + 0 = n := rfl
def len : List Nat → Nat | [] => 0 | _ :: t => len t + 1
@[implemented_by len] def len2 (l : List Nat) : Nat := l.length
instance : Inhabited (Nat → Nat) := ⟨fun x => x⟩
theorem t1 (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]
theorem t2 (a b : Nat) : a + b = b + a := by omega
theorem t3 (a b : Nat) (h : a = b) : b = a := by grind
def main : IO Unit := IO.println (toString (len2 [1, 2]))
#eval len [1,2,3]
