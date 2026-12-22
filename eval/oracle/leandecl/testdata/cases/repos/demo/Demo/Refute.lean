import Demo.Impl.Pick

/-- This holds only when `Demo.Impl.Pick` is the file of the mutant tree. -/
theorem Demo.Refute.pick_keeps : ¬ Demo.Spec.Keeps Demo.Impl.pick := by
  unfold Demo.Spec.Keeps
  decide
