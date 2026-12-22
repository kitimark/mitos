import Demo.Impl.Pick

open Demo.Impl

-- Demo.Impl.pick in a line comment, with an open quote "
/- Demo.Impl.pick, /- and pick once more -/ pick again -/

/-- Demo.Impl.pick in a doc comment. -/
def Demo.documented : Nat := pick 1 -- pick

def Demo.plain : String := "-- Demo.Impl.pick \" /- pick"
def Demo.raw : String := r#"Demo.Impl.pick "pick" 1"#
def Demo.filled : String := s!"pick {pick 2} pick"
def Demo.quote : Char × Nat := ('"', pick 3)

def Demo.template (p : String) : String :=
  s!"theorem {p}.keeps : Demo.Spec.Keeps Demo.Impl.pick := sorry"

def Demo.sample : String := "error: Challenge/Pick.lean:9:8: Unknown identifier `Demo.Impl.pick`"
