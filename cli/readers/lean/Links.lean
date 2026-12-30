import Usages

/-! # Who uses what -/

set_option autoImplicit false

open Lean

/-- What `c` uses, by relation. For a shared part of another declaration it is what that part uses. -/
def Project.usesOf (p : Project) (c : ConstantInfo) : List (String × Name) := Id.run do
  let value := match c with
    | .thmInfo v => v.value.getUsedConstants.toList.map ("proves", ·)
    | .defnInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .opaqueInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .inductInfo v => v.ctors.map ("states", ·)
    | _ => []
  let src := p.known.owner c.name
  let mut out := #[]
  let mut seen : Std.HashSet (String × Name) := {}
  let mut todo := c.type.getUsedConstants.toList.map ("states", ·) ++ value
  while !todo.isEmpty do
    let (rel, d) :: rest := todo | break
    todo := rest
    if seen.contains (rel, d) then continue
    seen := seen.insert (rel, d)
    match p.shared[d]? with
    | some parts => if p.known.owner d == src then out := out.push (rel, d) else todo := parts.map (rel, ·) ++ todo
    | none => out := out.push (rel, d)
  return out.toList

/-- Who uses what: first what the compiled files say, then what only the source names. This gives the pairs that it said. -/
def Project.sayLinks (p : Project) (u : File) (w : Usages) : IO (Std.HashSet (Name × Name)) := do
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut linked : Std.HashSet (Name × Name × String) := {}
  for c in u.r.mod.constants do
    let src := p.known.owner c.name
    for (rel, d) in p.usesOf c do
      if p.own.contains d then
        let dst := p.known.owner d
        if dst != src && !linked.contains (src, dst, rel) then
          linked := linked.insert (src, dst, rel)
          seen := seen.insert (src, dst)
          let l := w.inside[(src, toString d)]?.orElse fun _ => w.inside[(src, toString dst)]?
          say [("rel", rel), ("from", p.shown u src), ("to", p.shown u dst), ("at", p.place u src l)]
  -- What the source names and the compiled files do not keep.
  for ((src, d), l) in w.inside do
    let dn := d.toName
    if p.own.contains dn then
      let dst := p.known.owner dn
      if dst != src && !seen.contains (src, dst) then
        seen := seen.insert (src, dst)
        say [("rel", "names"), ("from", p.shown u src), ("to", p.shown u dst), ("at", s!"{u.r.path}:{l}")]
  let mut once : Std.HashSet Name := {}
  for (d, l) in w.loose do
    let dst := p.known.owner d.toName
    if p.own.contains d.toName && !once.contains dst then
      once := once.insert dst
      say [("rel", "names"), ("from", u.r.path), ("to", p.shown u dst), ("at", s!"{u.r.path}:{l}")]
  return seen
