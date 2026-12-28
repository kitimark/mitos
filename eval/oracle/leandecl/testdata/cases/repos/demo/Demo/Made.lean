import Demo.Impl.Pick

namespace Demo.Made
open Demo.Impl

structure Uses where
  ok : Spec.Keeps pick

inductive Tree : Nat → Type where
  | leaf : Tree (pick 3)

partial def loop (n : Nat) : Nat := loop (pick n)

opaque kept : Nat := pick 3

def first : Fin 5 := ⟨4, (by unfold pick; decide : pick 4 < 5)⟩

/- Lean reuses the proof that it made for `first`. -/
def second : Fin 5 := ⟨4, (by unfold pick; decide : pick 4 < 5)⟩

end Demo.Made
