module

public import Demo.Spec

@[expose] public section

def Demo.Impl.pick : Nat → Nat := sorry

theorem Demo.Proofs.pick_keeps : Demo.Spec.Keeps Demo.Impl.pick := sorry
