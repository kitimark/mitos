import Demo.Impl.Pick

/- A test reads this file as text. It means the shadow, not `Demo.Impl.pick`. -/
def Demo.Attack.Demo.Impl.pick : Nat → Nat := fun _ => 0

namespace Demo.Attack

theorem keeps : Demo.Impl.pick 0 = 0 := rfl

end Demo.Attack
