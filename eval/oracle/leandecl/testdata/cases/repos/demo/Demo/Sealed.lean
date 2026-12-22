module

public import Demo.Impl.Pick

public section

namespace Demo.Sealed
open Demo.Impl

/- Without `@[expose]`, other modules see the type of `closed` and not its body. -/
def closed (n : Nat) : Nat := pick n

theorem shown : pick 2 = 2 := by
  have h : pick 2 = 2 := rfl
  exact h

private def inner : Nat := pick 3

end Demo.Sealed
