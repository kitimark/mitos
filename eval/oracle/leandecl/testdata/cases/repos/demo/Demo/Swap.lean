module

public import Demo.Impl.Pick

@[expose] public section

namespace Demo.Impl

def early : Nat := pick 1

@[csimp] theorem pick_eq_pickFast : @pick = @pickFast := rfl

def late : Nat := pick 1

@[noinline] def unproved : Nat → Nat := fun n => n + 9

@[implemented_by unproved] def slow : Nat → Nat := fun n => pick n

end Demo.Impl
