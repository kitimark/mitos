import Acts

/-! # The names that act in one source -/

set_option autoImplicit false

open Lean Registered

/-- What a command uses that looks at many declarations: `#grind_lint` tries each theorem for `grind`, and `#lint` looks at its
own file, or at more with `in`. The second part says that it can be each registered name. -/
def Project.lints (p : Project) (a : Acts) (i : Nat) (commands : List String) : List Name × Bool := Id.run do
  let mut names := []
  let mut all := false
  for c in commands do
    let words := wordsOf c
    if words.contains "grind_lint" then names := a.grind ++ names
    if words.contains "lint" then
      if words.contains "in" then all := true
      names := (a.needs.toList.map (·.1)).filter (fun n => (p.homes.getD n #[]).contains i) ++ names
  return (names, all)

/-- Where a registered name can act, in the file `i`, which `can` only use what it imports. -/
def Project.here (p : Project) (a : Acts) (i : Nat) (can : Name → Bool) (n : Name) : Bool :=
  can n && (!a.local_.contains n || (p.homes.getD n #[]).contains i)

/-- The names that act in a source which writes the names `start` and uses `more`, in the file `i`. It `can` only use what it imports. -/
def Project.acting (p : Project) (a : Acts) (i : Nat) (can : Name → Bool) (start : List Name) (more : List Name := []) : List Name :=
  a.acting can (p.here a i can) start more
