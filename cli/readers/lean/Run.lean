import Said
import Cli.Registered.Runs

/-!
# What a compiled program runs

The compiler keeps the code of each declaration in a small language (`Lean.IR`), and it has put there what `implemented_by`, `csimp`, instances and specialisation change. So this
only translates. An `extern` and an `export` are symbols, as C has them.
-/

set_option autoImplicit false

open Lean Registered

/-! ## Who runs whom -/

/-- Each function that the code names, also one that is only handed on. -/
partial def calledIn (b : IR.FnBody) (out : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ (.fap f ..) b | .vdecl _ _ (.pap f ..) b => calledIn b (out.push f)
  | .jdecl _ _ v b => calledIn b (calledIn v out)
  | .case _ _ _ alts => alts.foldl (fun out a => calledIn a.body out) out
  | b => if b.isTerminal then out else calledIn b.body out

/-- A function that only the compiler made, such as `List.map._at_.f.spec_0` for the caller `f`, or `f._closed_1`, which another function with the same constant shares. So what is
in it counts, and not its name. `f._redArg` is `f` without some arguments. -/
partial def Project.isMade (p : Project) (n : Name) : Bool :=
  !p.own n && match n with
    | .str q s => if ["_redArg", "_boxed"].contains s then p.isMade q else true
    | _ => true

/-- What the compiler and `initialize` tie together, by C names and by attributes. -/
structure Tied where
  externs : List (Name × List String) := []
  exports : List (String × Name) := []
  /-- The second one runs in place of the first one, or makes its value. -/
  instead : List (Name × Name) := []
  csimp : List (Name × Name) := []
  /-- What `initialize` gives a value. -/
  made : List Name := []
  /-- What runs before `main`. -/
  first : List Name := []

def tiedIn (m : Source) : Tied :=
  let words (t : String) : List String := ((t.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.copy)).filter (· != "")
  let inits := (entries (Name × Name) regularInitAttr.ext.name m.data ++ entries (Name × Name) builtinInitAttr.ext.name m.data).toList
  { externs := (entries (Name × ExternAttrData) externAttr.ext.name m.data).toList.map fun (f, d) => (f, d.entries.flatMap fun | .standard _ s => [s] | .inline _ s => words s | _ => [])
    exports := (entries (Name × Name) exportAttr.ext.name m.data).toList.map fun (f, c) => (toString c, f)
    instead := (entries (Name × Name) Compiler.implementedByAttr.ext.name m.data).toList ++ inits.filter (!·.2.isAnonymous)
    csimp := ((entries (ScopedEnvExtension.Entry Compiler.CSimp.Entry) Compiler.CSimp.ext.ext.name m.data).toList.map fun | .global e | .scoped _ e => (e.fromDeclName, e.thmName))
    made := (inits.filter (!·.2.isAnonymous)).map (·.1)
    first := inits.map fun (d, f) => if f.isAnonymous then d else f }

/-- The endings of such files. -/
def native : List String := ["c", "h", "cc", "hh", "cpp", "hpp", "cxx", "hxx", "inc", "m", "mm", "rs", "zig", "s", "S"]

/-- The words of each file with code in C or in another language that is linked by C names. -/
def nativeWords (root : String) : IO (Array (String × Std.HashSet String)) := do
  (← listed root (native.toArray.map ("*." ++ ·))).toArray.filterMapM fun f => do
    let some text ← textOf root f | return none
    return some (f, .ofList ((text.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.copy)))

/-- Types that hold a value which code can change. -/
def cells : List Name := [``ST.Ref, ``IO.Ref, `IO.Mutex, `Std.Mutex, `Std.BaseMutex, `IO.Promise, `IO.CancelToken]

/-- Effects are functions only for the kernel. Their arguments count. -/
private def effects : List Name := [``IO, ``EIO, ``BaseIO, ``ST, ``EST, ``EIO]

private def isProp (env : Environment) (type : Expr) : Bool := Id.run do
  let some c := type.getAppFn.constName?.bind env.find? | return false
  let mut t := c.type
  while t.isForall do t := t.bindingBody!
  return t.isProp

/-- What can be in a value of one of these types, by the structures that they name: a place that code can write, and a function. A type that nobody knows can have both. -/
partial def holdsIn (env : Environment) (types : List Expr) : Bool × Bool := Id.run do
  let mut (seen, todo, cell, code) := ((∅ : Std.HashSet Name), types, false, false)
  while !todo.isEmpty do
    let t :: rest := todo | break
    todo := rest
    if isProp env t then continue
    match t with
    | .forallE .. | .bvar _ | .fvar _ => code := true
    | .mdata _ b => todo := b :: todo
    | .app .. | .const .. =>
      let some n := t.getAppFn.constName? | code := true; continue
      -- Only an argument that is a type can have a value, and not one such as the 8 of `BitVec 8`.
      let mut kind := ((env.find? n).map (·.type)).getD (mkConst ``Unit)
      for a in t.getAppArgs do
        if kind.isForall then
          if kind.bindingDomain!.isSort && !a.isBVar then todo := a :: todo
          kind := kind.bindingBody!
      if seen.contains n || effects.contains n then continue
      seen := seen.insert n
      if cells.contains n then cell := true
      else match env.find? n with
        | some (.inductInfo v) => for c in v.ctors do
            let mut (t, i) := (((env.find? c).map (·.type)).getD (mkConst ``Unit), 0)
            while t.isForall do
              -- The first ones are the arguments of the type, and those are there already.
              if i ≥ v.numParams && !t.bindingDomain!.getAppFn.isBVar then todo := t.bindingDomain! :: todo
              (t, i) := (t.bindingBody!, i + 1)
        | some (.defnInfo v) => todo := v.value :: todo
        | some (.opaqueInfo _) | none => code := true
        | _ => pure ()
    | .lam _ _ b _ => todo := b :: todo
    | _ => pure ()
  return (cell, code)

def keepsCode (env : Environment) (type : Expr) : Bool := holdsIn env [type] == (true, true)

/-- Whether no function gets into a function of this type, or out of it. -/
def isPlain (env : Environment) (type : Expr) : Bool := Id.run do
  let mut (t, types) := (type, [])
  while t.isForall do
    if t.bindingDomain!.isSort then return false
    (t, types) := (t.bindingBody!, t.bindingDomain! :: types)
  return !(holdsIn env (t :: types)).2

#guard_msgs in
run_cmd
  let env ← getEnv
  let is (n : Name) : Bool := (env.find? n).any fun c => isPlain env c.type
  unless [``Nat.repr, ``String.append, ``IO.getEnv, ``IO.FS.readFile, ``Array.size].map is == [true, true, true, true, false] && ![``List.map, ``IO.println, ``Task.spawn, ``Function.comp].any is do throwError "wrong"

/-- The types of the arguments, as they stand. -/
def domains : Expr → List Expr | .forallE _ d b _ => d :: domains b | _ => []

/-- Whether a value can put something into `ref`: it is there in another place than behind a function that only reads. -/
def onlyReads (ref : Name) (value : Expr) : Bool :=
  let reads := [``ST.Ref.get, ``ST.Prim.Ref.get, ``ST.Ref.ptrEq, ``ST.Prim.Ref.ptrEq]
  let rest := value.replace fun e =>
    if e.isApp && e.getAppFn.constName?.any reads.contains && e.getAppArgs.any (·.isConstOf ref) then some (mkConst ``Unit) else none
  !rest.getUsedConstants.contains ref

-- Only a value that does no more than read `r` does not count.
#guard onlyReads `r (mkApp2 (mkConst ``ST.Ref.get) (mkConst `x) (mkConst `r)) && !onlyReads `r (mkApp (mkConst ``ST.Ref.set) (mkConst `r)) &&
  !onlyReads `r (mkApp (mkConst `f) (mkApp (mkConst ``ST.Ref.get) (mkApp (mkConst `g) (mkConst `r))))

def isReference (type : Expr) : Bool := type.isAppOf ``IO.Ref || type.isAppOf ``ST.Ref

/-- The code that the compiler kept, as the functions that each one names, and what each value of the project names. -/
structure Code where
  calls : Std.HashMap Name (Array Name) := {}
  values : Std.HashMap Name (List Name) := {}

def Project.code (p : Project) : Code := Id.run do
  let parts := (p.mods.map fun m => Task.spawn fun _ =>
    (m.ir.filterMap fun | .fdecl f _ _ b _ => some (f, calledIn b #[]) | _ => none,
      m.data.constants.toList.filterMap fun c => if c matches .thmInfo _ then none else some (p.owner c.name, (((constantsOf c).filter p.own).map p.owner).eraseDups))).map (·.get)
  let mut out : Code := {}
  for (calls, values) in parts do
    out := { calls := out.calls.insertMany calls, values := values.foldl (fun v (n, ns) => v.alter n fun l => some (match l with | none => ns | some l => ns ++ l)) out.values }
  return out

/-- Whom the code of a file runs, where no term of the same function says it. A function that the compiler made for itself stands for what is in it. -/
def Project.compiledRuns (p : Project) (code : Code) (m : Source) (terms : Std.HashSet (Name × Name)) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for d in m.ir do
    let .fdecl f .. := d | continue
    let src := p.owner f
    unless p.known.contains src && !p.isMade f do continue
    let mut (seen, todo, found) := ((∅ : Std.HashSet Name), (code.calls.getD f #[]).toList, (∅ : Std.HashSet Name))
    while !todo.isEmpty do
      let g :: rest := todo | break
      todo := rest
      if seen.contains g then continue
      seen := seen.insert g
      let h := p.owner g
      if !p.known.contains h || isShared g || p.isMade g then todo := (code.calls.getD g #[]).toList ++ todo
      else if h != src && !terms.contains (src, h) then found := found.insert h
    -- The compiler copies small functions into others, a few in each other. So what the terms lead to in some steps is no new link.
    let mut level := [src]
    seen := ∅
    for _ in [0:4] do
      if found.isEmpty || seen.size > 1000 then break
      let mut next := []
      for g in level do for h in code.values.getD g [] do unless seen.contains h do
        seen := seen.insert h
        found := found.erase h
        next := h :: next
      level := next
    for g in found do out := out.push (src, g)
  return out

/-- Who runs whom where no term says it. The first part is for each file, by its number. -/
def Project.runs (p : Project) (native : Array (String × Std.HashSet String)) : Array (Array Ir.Ref × Array Ir.Gap) := Id.run do
  let tied := p.mods.map tiedIn
  let all {α : Type} (f : Tied → List α) : List α := tied.toList.flatMap f
  let mut out : Array Saying := p.mods.map fun _ => {}
  -- The pairs that a term or a type has.
  let terms := (p.mods.map fun m => Task.spawn fun _ => (Std.HashSet.ofList (m.data.constants.toList.flatMap fun c => (p.usesOf c).map fun (_, d) => (p.owner c.name, p.owner d)))).map (·.get)
  let run (i : Nat) (s : Say Unit) (out : Array Saying) : Array Saying := out.modify i fun x => (s.run x).2
  let link' (i : Nat) (f g : Name) : Say Unit := do
    let (a, b) := (p.owner f, p.owner g)
    unless terms[i]!.contains (a, b) do link p p.mods[i]! "runs" a b
  let homeOf (n : Name) : Option Nat := ((p.homes[n]?).getD #[])[0]?
  let near (n : Name) (s : Nat → Say Unit) (out : Array Saying) : Array Saying := match homeOf n with | some i => run i (s i) out | none => out
  let code := p.code
  let parts := (p.mods.map fun m => Task.spawn fun _ => p.compiledRuns code m terms[m.i]!).map (·.get)
  for (links, i) in parts.zipIdx do for (f, g) in links do out := run i (link' i f g) out
  for (f, g) in all (·.instead) do out := near f (link' · f g) out
  -- C names, straight and through code in C.
  let (externs, exports) := (all (·.externs), all (·.exports))
  let pairs := joined externs exports
  for (f, g) in pairs do out := near f (link' · f g) out
  let direct := Std.HashSet.ofList (pairs.map (·.1))
  let every := native.foldl (init := (∅ : Std.HashSet String)) fun s (_, ws) => s.union ws
  for (f, gs) in throughC (externs.filter fun (f, _) => !direct.contains f) exports every do
    out := near f (fun i => gap p p.mods[i]! (p.name i (p.owner f)) (gs.map p.owner) s!"{p.shown i (p.owner f)} is code in C, and that can call what is exported with a C name") out
  for (path, ws) in native do for (c, g) in exports do if ws.contains c then
    out := near g (fun i => gap p p.mods[i]! (fileName path) [p.owner g] s!"{path} has the C name {c}") out
  -- A `csimp` theorem changes each definition below it that names what it replaces. What can be in a reference runs where the reference is read.
  let mut replaced : Std.HashMap Name (List Name) := {}
  for (f, t) in all (·.csimp) do replaced := replaced.insert f (t :: replaced.getD f [])
  let made := Std.HashSet.ofList (all (·.made))
  let inits := Std.HashSet.ofList (all (·.first))
  let mut uses := #[]
  let mut ofLean : Std.HashSet Name := {}
  let mut keeps : Std.HashMap Name Bool := {}
  for m in p.mods do
    for c in m.data.constants do
      if c matches .thmInfo _ then continue
      let some value := c.value? (allowOpaque := true) | continue
      for d in value.getUsedConstants do
        for t in replaced.getD d [] do
          if p.can m.i t && isAbove m t (p.owner c.name) then out := run m.i (link' m.i c.name t) out
        let some info := if made.contains d || !p.own d then m.find? d else none | continue
        if made.contains d then
          let code := (keeps[d]?).getD (keepsCode m.env info.type)
          keeps := keeps.insert d code
          if code then uses := uses.push (c.name, d, onlyReads d value)
        else if isReference info.type then
          ofLean := ofLean.insert d
          uses := uses.push (c.name, d, onlyReads d value)
  for (r, user) in filled uses.toList do
    if !ofLean.contains r then out := near r (link' · r user) out
    -- A reference of Lean has no name here, so who reads it leads to who fills it. Only `initialize` counts: any function of Lean could.
    else if inits.contains user then for (reader, q, _) in uses do if q == r && reader != user then out := near reader (link' · reader user) out
  -- A `builtin_` attribute gives a function of the project to one of Lean, and that puts it into a reference.
  let given := (all (·.first)).filter fun f => ((toString f).splitOn "_regBuiltin").length > 1
  unless given.isEmpty do for reader in Std.HashSet.ofArray ((uses.filter fun (_, r, _) => ofLean.contains r).map fun (n, _, _) => p.owner n) do
    out := near reader (fun i => gap p p.mods[i]! (p.name i reader) (given.map p.owner) s!"{p.shown i reader} uses a reference of Lean, and an attribute can have put a function of the project there") out
  -- A program runs what `initialize` has in each file that it imports, and then `main`.
  for m in p.mods do if m.data.constNames.contains `main then
    for (k, j) in tied.zipIdx do if (p.below.getD m.i {}).contains j then for f in k.first do out := run m.i (link' m.i `main f) out
  return out.map fun s => (s.refs, s.gaps)
