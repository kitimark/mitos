module

public import Demo.Spec

@[expose] public section

namespace Demo.Impl

@[noinline] def pick : Nat → Nat := fun n => n + 5

/-- `pick` is a prefix of these two names, and neither is a use of it. -/
@[noinline] def pickFast : Nat → Nat := fun n => n + 0

def pick' : Nat → Nat := fun n => n

def spare : Nat := 7

end Demo.Impl

namespace Demo.Othr

def pick : Nat → Nat := fun n => n + 1

end Demo.Othr
