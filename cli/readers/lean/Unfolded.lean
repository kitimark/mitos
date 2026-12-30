import Links
import Unfolds

/-! # Instances that Lean unfolds, and that leave no name behind -/

set_option autoImplicit false

open Lean Registered

/-- An instance that Lean unfolds while it reads a declaration leaves nothing in it. It can be missing in each declaration that gets to
what the instance needs, in a file that Lean says has taken something of that module, or in its own file. -/
def Project.sayUnfolded (p : Project) (a : Acts) (f : Unfolds) (u : File) (w : Usages) : IO Unit := do
  let taken := ((tookFrom u.r.mod).getD #[]).foldl (init := (∅ : Std.HashSet String)) fun s m => s.insert (toString m)
  let can (n : Name) : Bool := (p.homes[n]?).all (·.any u.below.contains)
  let here (n : Name) : Bool := (p.homes.getD n #[]).any fun i => i == u.i || u.below.contains i && ((p.nodes[i]?).bind (·.2.2.1)).any fun m => taken.contains (toString m)
  let hints := f.hints.filter can
  let locals := f.locals.getD u.i []
  let coercions := f.coercions.toList.filter here ++ hints
  -- Lean writes down only the coercion, and not what it asked for.
  let coercions := coercions ++ (if coercions.isEmpty then [] else f.asked.toList.filter can) ++ (locals.filter (·.2)).map (·.1)
  -- Lean says nothing of what `deriving` copies.
  let mayCopy := has u.r.code "deriving" || has u.r.code "inferInstanceAs"
  let copied := (if mayCopy then f.instances.toList.filter can else []) ++ coercions ++ locals.map (·.1)
  if copied.isEmpty then return
  let types := u.r.mod.constants.filterMap fun c => if c matches .inductInfo _ then u.spans[c.name]? else none
  let place (n : Name) := (u.spans[n]?).map (·.range.pos)
  -- A `deriving` can stand below what it is for, and each class in a line of its own.
  let blocks := (commandsOf (u.r.code.splitOn "\n").toArray).map fun (l, t) => (l, l + (t.splitOn "\n").length, has t "deriving")
  let derives (n : Name) : Bool := (u.spans[n]?).any fun s => blocks.any fun (a, b, is) => is && a ≤ s.range.pos.line && s.range.pos.line < b
  let isLocal := Std.HashSet.ofList (locals.map (·.1))
  let copies (d : Name) : Bool :=
    -- An instance that a type derives has all that it uses.
    let ofType := u.spans[d]?.any fun s => types.any fun t => t.range.pos.lt s.range.pos && !t.range.endPos.lt s.range.endPos
    -- For `inferInstanceAs` through the parent of a class, Lean writes down the class and not the instance.
    has (u.textOf d) "inferInstanceAs" || f.instances.contains d && derives d && !ofType
  let copying := if mayCopy then Std.HashSet.ofList (u.named.toList.filter copies) else {}
  if coercions.isEmpty && copying.isEmpty then return
  let mut starts : Std.HashMap Name (List Name) := {}
  -- All that is in the terms of a declaration, also from a library.
  let mut terms : Std.HashMap Name (Std.HashSet Name) := {}
  for c in u.r.mod.constants do
    let n := p.known.owner c.name
    terms := terms.alter n fun s => some ((s.getD {}).insertMany (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
      match c with | .inductInfo v => v.ctors.toArray | _ => #[]))
    starts := starts.insert n ((p.usesOf c).map (fun (_, d) => p.known.owner d) ++ starts.getD n [])
  for ((d, n), _) in w.inside do starts := starts.insert d (p.known.owner n.toName :: starts.getD d [])
  -- What a coercion leaves can only get lost in a proof, or in a type that is written for a term, as in `(x : t)`.
  let keeps (text : String) (isType : Bool) : Bool :=
    let value := ":=".intercalate ((text.splitOn ":=").drop 1)
    !(wordsOf text).any ["by", "show", "from", "calc"].contains && (isType || !value.contains ':')
  -- What acts in each declaration, whatever it writes, is found once.
  let before := a.before can (p.here a u.i can)
  for d in u.named do
    -- A later file can have a part of `f` that Lean made there, such as `f.eq_1`. What Lean unfolded in `f` is said where `f` is.
    unless u.spans.contains d || p.homes[d]?.all (·.contains u.i) do continue
    let text := u.textOf d
    let copies := copying.contains d
    let these := if copies then copied else coercions
    if these.isEmpty then continue
    let known := a.after can (p.here a u.i can) before (starts.getD d []) []
    let inside := terms.getD d {}
    let isType := (u.spans[d]?).any fun s => types.any fun t => !s.range.pos.lt t.range.pos && !t.range.endPos.lt s.range.endPos
    let all := keeps text isType
    let isGone (n : Name) : Bool := all && (f.left[n]?).any fun left => !left.isEmpty && !left.any inside.contains
    let these := these.filter (!isGone ·)
    let isLater (n : Name) : Bool := match place n, place d with | some x, some y => y.lt x | _, _ => false
    -- Nothing uses what stands below it.
    let names := these.filter fun n => n != d && (known.contains (.act n) || isLocal.contains n) && !isLater n
    -- What a coercion asks for is of no use without one.
    let names := if copies || names.any (!f.asked.contains ·) then names else []
    unless names.isEmpty do
      let g := s!"unfolded in {p.shown u d}"
      say [("group", g), ("names", .arr (names.map fun n => (p.shown u n : Json)).toArray)]
      for rel in ["states", "computes", "proves"] do
        say [("rel", rel), ("from", p.shown u d), ("among", g), ("hole", s!"{p.shown u d} can have an instance that Lean unfolds, and then nothing says so")]
