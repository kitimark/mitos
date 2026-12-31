import Links
import Cli.Registered.Runs

/-! # What a compiled program runs that no term names

The compiler keeps `export`, `extern`, `implemented_by`, `csimp` and what `initialize` makes in the compiled file, and this reads the entries as they are.
Nothing of the project runs for it. What follows from them is in `Cli/Registered/Runs.lean`, and the proofs are next to it. -/

set_option autoImplicit false

open Lean Registered

/-- Types that hold a value which code can change. -/
def cells : List Name := [``ST.Ref, ``IO.Ref, `IO.Mutex, `Std.Mutex, `Std.BaseMutex, `IO.Promise, `IO.CancelToken]

/-- The references of Lean itself, taken from the Lean that builds the reader. A `builtin_` attribute puts a function of the project into one of them. -/
elab "cellsOfLean" : term => do
  let names := (← getEnv).constants.fold (init := []) fun out n c => if c.type.isAppOf ``IO.Ref || c.type.isAppOf ``ST.Ref then n :: out else out
  return toExpr names

def cellsOfLeanList : List Name := cellsOfLean

/-- Data of Lean with no code in it, if its arguments have none. -/
def isData (n : Name) : Bool := [``Nat, ``Int, ``Fin, ``Bool, ``Char, ``String, ``Unit, ``PUnit, ``Float, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Name, ``Level, ``Expr,
  ``Syntax, ``List, ``Array, ``ByteArray, ``Option, ``Prod, ``Sum, ``Except, ``NameSet, ``NameMap, ``Json, ``Std.HashSet, ``Std.HashMap, ``Std.TreeMap, ``BEq, ``Hashable,
  ``instBEqOfDecidableEq, ``instHashableNat, ``instHashableString].contains n || cells.contains n

/-- The parts of a type: its constants, those in the declarations of the project that it names, and whether one of them is a function. -/
partial def partsOfType (find : Name → Option ConstantInfo) (type : Expr) : Std.HashSet Name × Bool := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut code := false
  let mut todo := [type]
  while !todo.isEmpty do
    let t :: rest := todo | break
    todo := rest
    if (t.find? (·.isForall)).isSome then code := true
    for n in t.getUsedConstants do
      if seen.contains n then continue
      seen := seen.insert n
      match find n with
      | some (.inductInfo v) =>
        for c in v.ctors do
          let mut t := ((find c).map (·.type)).getD (mkConst ``Unit)
          let mut i := 0
          while t.isForall do
            -- The first ones are the arguments of the type.
            if i ≥ v.numParams then todo := t.bindingDomain! :: todo
            (t, i) := (t.bindingBody!, i + 1)
      | some (.defnInfo v) => todo := v.value :: todo
      | _ => pure ()
  return (seen, code)

/-- Whether a value can put something into `ref`: it is there in another place than behind a function that only reads. -/
def onlyReads (ref : Name) (value : Expr) : Bool :=
  let reads := [``ST.Ref.get, ``ST.Prim.Ref.get, ``ST.Ref.ptrEq, ``ST.Prim.Ref.ptrEq]
  let rest := value.replace fun e =>
    if e.isApp && e.getAppFn.constName?.any reads.contains && e.getAppArgs.any (·.isConstOf ref) then some (mkConst ``Unit) else none
  !rest.getUsedConstants.contains ref

/-- What the compiler keeps of one file. -/
structure Kept where
  externs : List (Name × List String) := []
  exports : List (String × Name) := []
  instead : List (Name × Name) := []
  csimp : List (Name × Name) := []
  /-- What `initialize` makes, each with the function that makes it. -/
  made : List (Name × Name) := []
  /-- What runs before `main`. -/
  first : List Name := []

def keptIn (mod : ModuleData) : Kept :=
  let words (t : String) : List String := ((t.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.copy)).filter (· != "")
  let made := (entries regularInitAttr.ext mod ++ entries builtinInitAttr.ext mod).toList
  { externs := (entries externAttr.ext mod).toList.map fun (f, d) => (f, d.entries.flatMap fun | .standard _ s => [s] | .inline _ s => words s | _ => [])
    exports := (entries exportAttr.ext mod).toList.map fun (f, c) => (toString c, f)
    instead := (entries Compiler.implementedByAttr.ext mod).toList
    csimp := (scopedEntries Compiler.CSimp.ext mod).toList.map fun e => (e.fromDeclName, e.thmName)
    made := made.filter (!·.2.isAnonymous)
    first := made.map fun (d, f) => if f.isAnonymous then d else f }

/-- The words of each file with code in C or in another language that is linked by C names. -/
def nativeWords (root : String) : IO (Array (String × Std.HashSet String)) := do
  let endings := ["c", "h", "cc", "hh", "cpp", "hpp", "cxx", "hxx", "inc", "m", "mm", "rs", "zig", "s", "S"]
  let list ← run root "git" (#["ls-files", "-z", "--cached", "--others", "--exclude-standard"] ++ endings.toArray.map ("*." ++ ·))
  (((list.splitOn "\x00").filter (· != "")).eraseDups.toArray).filterMapM fun f => do
    let .ok text ← (IO.FS.readFile s!"{root}/{f}").toBaseIO | return none
    return some (f, .ofList ((text.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.copy)))

def Project.sayRuns (p : Project) (root : String) (files : Array File) : IO Unit := do
  let kept := files.map fun u => (u, keptIn u.r.mod)
  let all {α : Type} (f : Kept → List α) : List α := kept.toList.flatMap fun (_, k) => f k
  let homeOf (n : Name) : Option File := (p.homes[n]?).bind fun is => is.findSome? fun i => files.find? (·.i == i)
  let said ← IO.mkRef (∅ : Std.HashSet (Name × Name))
  let link (u : File) (f g : Name) : IO Unit := do
    let (f, g) := (p.known.owner f, p.known.owner g)
    if f == g || !p.own.contains g || (← said.get).contains (f, g) then return
    said.modify (·.insert (f, g))
    say [("rel", "runs"), ("from", p.shown u f), ("to", p.shown u g), ("at", p.place u f none)]
  let near (n : Name) (act : File → IO Unit) : IO Unit := do if let some u := homeOf n then act u
  -- C names, straight and through code in C.
  let (externs, exports) := (all (·.externs), all (·.exports))
  let pairs := joined externs exports
  for (f, g) in pairs do near f (link · f g)
  unless exports.isEmpty do
    let texts ← nativeWords root
    let direct := Std.HashSet.ofList (pairs.map (·.1))
    let every := texts.foldl (init := (∅ : Std.HashSet String)) fun s (_, ws) => s.union ws
    for ((f, gs), k) in (throughC (externs.filter fun (f, _) => !direct.contains f) exports every).zipIdx do
      near f fun u => do
        if k == 0 then say [("group", "exported to C"), ("names", .arr (gs.map fun g => (p.shown u (p.known.owner g) : Json)).toArray)]
        say [("rel", "runs"), ("from", p.shown u (p.known.owner f)), ("among", "exported to C"),
          ("hole", s!"{p.shown u (p.known.owner f)} is code in C, and that can call what is exported with a C name")]
    for (path, ws) in texts do for (c, g) in exports do if ws.contains c then
      near g fun u => say [("rel", "runs"), ("from", path), ("to", p.shown u (p.known.owner g)), ("hole", s!"{path} has the C name {c}")]
  for (f, g) in all (·.instead) ++ all (·.made) do near f (link · f g)
  -- A `csimp` theorem changes each definition below it that names what it replaces.
  let mut replaced : Std.HashMap Name (List Name) := {}
  for (f, t) in all (·.csimp) do replaced := replaced.insert f (t :: replaced.getD f [])
  -- What can be in a reference, if that can be a function.
  let infos := files.foldl (init := (∅ : Std.HashMap Name ConstantInfo)) fun m u => u.r.mod.constants.foldl (fun m c => m.insert c.name c) m
  let refs := Std.HashSet.ofList ((all (·.made)).map (·.1) |>.filter fun r => (infos[r]?).any fun c =>
    let (parts, code) := partsOfType (infos[·]?) c.type
    cells.any parts.contains && (code || parts.any fun n => !isData n && !infos.contains n))
  let inits := Std.HashSet.ofList (all (·.first))
  let refs := refs.insertMany cellsOfLeanList
  let mut uses := #[]
  for u in files do
    for c in u.r.mod.constants do
      if c matches .thmInfo _ then continue
      let some value := c.value? (allowOpaque := true) | continue
      for d in value.getUsedConstants do
        if refs.contains d then uses := uses.push (c.name, d, onlyReads d value)
        for t in replaced.getD d [] do
          let below := match u.spans[t]?, u.spans[p.known.owner c.name]? with
            | some a, some b => a.range.pos.lt b.range.pos
            | _, _ => true
          if (p.homes.getD t #[]).any u.below.contains && below then link u c.name t
  let ofLean := Std.HashSet.ofList cellsOfLeanList
  for (r, user) in filled uses.toList do
    if !ofLean.contains r then near r (link · r user)
    -- A reference of Lean has no name here, so who reads it leads to who fills it. Only `initialize` counts: any function of Lean could.
    else if inits.contains user then for (reader, q, _) in uses do if q == r && reader != user then near reader (link · reader user)
  -- A `builtin_` attribute gives a function of the project to one of Lean, and that puts it into a reference.
  let given := (all (·.first)).filter fun f => (toString f |>.splitOn "_regBuiltin").length > 1
  unless given.isEmpty do
    say [("group", "given to Lean"), ("names", .arr (given.map fun f => (Json.str ((homeOf f).elim (toString f) (p.shown · (p.known.owner f))))).toArray)]
    for reader in Std.HashSet.ofList ((uses.toList.filter fun (_, r, _) => ofLean.contains r).map fun (n, _, _) => p.known.owner n) do
      near reader fun u => say [("rel", "runs"), ("from", p.shown u reader), ("among", "given to Lean"), ("hole", s!"{p.shown u reader} uses a reference of Lean, and an attribute can have put a function of the project there")]
  -- A program runs what `initialize` has in each file that it imports, and then `main`.
  for u in files do
    if u.r.mod.constNames.contains `main then
      for (v, k) in kept do if u.below.contains v.i then for f in k.first do link u `main f

-- Only a value that does no more than read `r` does not count.
#guard onlyReads `r (mkApp2 (mkConst ``ST.Ref.get) (mkConst `x) (mkConst `r)) && !onlyReads `r (mkApp (mkConst ``ST.Ref.set) (mkConst `r)) &&
  !onlyReads `r (mkApp (mkConst `f) (mkApp (mkConst ``ST.Ref.get) (mkApp (mkConst `g) (mkConst `r))))
