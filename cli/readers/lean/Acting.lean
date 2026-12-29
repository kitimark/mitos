import Acts

/-! # The names that act in one source -/

set_option autoImplicit false

open Lean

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

/-- The names that act in a source which writes the names `start` and uses `more`, in the file `i`. It `can` only use what it imports. -/
def Project.acting (p : Project) (a : Acts) (i : Nat) (can : Name → Bool) (start : List Name) (more : List Name := []) : List Name := Id.run do
  let here (n : Name) : Bool := can n && (!a.local_.contains n || (p.homes.getD n #[]).contains i)
  let mut acting : Std.HashSet Name := .ofList (more.filter can)
  -- What can be in a term of the source, and what can run while Lean reads it.
  let mut terms : Std.HashSet Name := {}
  let mut ran : Std.HashSet Name := {}
  -- Those that have one of their names, by the next one that they need.
  let mut later : Std.HashMap Name (List (Name × List Name)) := {}
  let mut todo := (start ++ more).map (·, true)
  for n in a.always do
    if here n then
      acting := acting.insert n
      todo := (n, !a.runs.contains n) :: todo
  while !todo.isEmpty do
    let (n, isTerm) :: rest := todo | break
    todo := rest
    if ran.contains n && (!isTerm || terms.contains n) || !can n then continue
    unless ran.contains n do
      ran := ran.insert n
      for q in a.quotes.getD n [] ++ a.writes.getD n [] do
        if can q then
          acting := acting.insert q
          todo := (q, true) :: todo
      unless isTerm do todo := (a.has.getD n []).foldl (fun t x => (x, false) :: t) todo
    if isTerm then
      terms := terms.insert n
      todo := (a.has.getD n []).foldl (fun t x => (x, true) :: t) todo
      for (m, others) in later.getD n [] ++ a.first.getD n [] do
        match others.dropWhile terms.contains with
        | [] =>
          if !acting.contains m && here m then
            acting := acting.insert m
            todo := (m, true) :: todo
        | x :: xs => later := later.insert x ((m, xs) :: later.getD x [])
  return acting.toList
