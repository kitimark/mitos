import Demo.Impl.Pick

/-- This module does not import `Demo.Swap`, so its compiled code calls `pick`. -/
def Demo.near : Nat := Demo.Impl.pick 1
