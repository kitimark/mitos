module

public import Demo.Swap

@[expose] public section

namespace Demo.Caller
open Demo.Impl

def swapped : Nat := pick 1

def fresh : Nat → Nat := slow

theorem unswapped : pick 1 = 1 := rfl

end Demo.Caller
