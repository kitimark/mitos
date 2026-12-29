import Links

/-! # Declarations that Lean makes from others -/

set_option autoImplicit false

open Lean

/-- An attribute such as `@[to_additive b]` on `a` makes `b` a copy of `a`, and nothing in `b` says so. But Lean gives `b` the
place of the attribute. So a declaration that is written inside of another one depends on it, and one that is written in an
`attribute` command depends on what that command names. One that says nothing of its origin could come from each one of its file. -/
def Project.sayCopies (p : Project) (u : File) (w : Usages) (seen : Std.HashSet (Name × Name)) : IO Unit := do
  let link (n d : Name) : IO Unit := unless seen.contains (n, d) do say [("rel", "states"), ("from", p.shown u n), ("to", p.shown u d), ("at", p.place u n none)]
  let placed := u.spans.toList.filterMap fun (n, d) => if p.known.contains n then some (n, d.range.pos, d.range.endPos) else none
  let sorted := (placed.toArray.qsort fun (_, a, b) (_, c, d) => a.lt c || (a == c && d.lt b)).toList
  -- The ones that are around the next one, from the inside out.
  let mut around : List (Name × Position × Position) := []
  for (n, a, b) in sorted do
    around := around.dropWhile fun (_, _, e) => e.lt b
    for (m, c, e) in around do
      -- The parts of a type say themselves what they need. They are written inside of it, and a copy only has a name below it.
      let isPart := around.any fun (t, c, e) => t == n.getPrefix && t != m && !(c == a && e == b)
      -- A helper such as `m.go` is one too, but it stands behind the name of `m`, and an attribute stands before it.
      let isHelper := (plain m).isPrefixOf (plain n) && (u.spans[m]?.all fun s => s.selectionRange.pos.lt a)
      unless (c == a && e == b) || isHelper || isPart do link n m
    around := (n, a, b) :: around
  -- A command of the project can make a copy too. Its place is the whole command, and Lean does not say who names what in it.
  for (d, l) in w.loose do
    let dst := p.known.owner d.toName
    if p.own.contains d.toName then
      for (n, a, b) in placed do if a.line ≤ l && l ≤ b.line && dst != n && !(plain n).isPrefixOf (plain dst) then link n dst
  let lines := u.r.code.splitOn "\n"
  let indent (l : String) : Nat := l.length - l.trimAsciiStart.copy.length
  for (line, i) in lines.zipIdx do
    if (line.splitOn "attribute").length > 1 then
      let first := i + 1
      -- What stands below it with more space in front belongs to it.
      let last := first + ((lines.drop first).takeWhile fun l => l.trimAscii.isEmpty || indent l > indent line).length
      let within (l : Nat) : Bool := first ≤ l && l ≤ last
      for (n, a, _) in placed do if within a.line then
        for (d, l) in w.loose do
          let dst := p.known.owner d.toName
          if within l && p.own.contains d.toName && dst != n then link n dst
  -- A public part of a private declaration has the name without the module.
  let users := Std.HashSet.ofList (u.spans.toList.map fun (n, _) => plain n)
  let mut first := true
  for c in u.r.mod.constants do
    -- Nobody writes a name with `_@` in it, or one that Lean makes for itself, such as `_proof_1`.
    if p.known.contains (p.known.owner c.name) || u.spans.contains c.name || c.name.hasMacroScopes || has (toString c.name) "_@" ||
      c.name.isInternalDetail || (prefixes c.name).any (·.isInternalDetail) then continue
    let uses := (p.usesOf c).map fun (_, d) => plain d
    let origin (n : Name) : Bool := uses.contains n || users.contains n
    unless (prefixes (plain c.name)).any origin do
      let g := s!"declarations of {u.r.path}"
      if first then say [("group", g), ("in", .arr #[(u.r.path : Json)])]
      first := false
      say [("rel", "states"), ("from", p.shown u c.name), ("among", g), ("hole", s!"{p.shown u c.name} was made from something in {u.r.path}, and Lean does not say from what")]
where
  plain (n : Name) : Name := (privateToUserName? n).getD n
  prefixes : Name → List Name
    | .str p _ | .num p _ => p :: prefixes p
    | .anonymous => []
