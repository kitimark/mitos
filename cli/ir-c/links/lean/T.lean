@[extern "mix_up"] opaque mixUp (n : UInt32) : IO UInt32

@[noinline] def inner (n : UInt32) : IO Unit := IO.println s!"lean got {n}"

@[export lean_side] def leanSide (n : UInt32) : IO UInt32 := do inner n; return n + 1

def main : IO Unit := do
  let r ← mixUp 20
  IO.println s!"{r}"
