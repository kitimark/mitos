import World

/-! # The names of a project, and how each is written -/

set_option autoImplicit false

open Lean

/-- The names that a source writes down, with file and line. The rest is made by Lean. -/
abbrev Written := Std.HashMap Name (String × Nat)

def plain (n : Name) : Name := (privateToUserName? n).getD n
def lastOf (n : Name) : String := (n.components.getLast?.map fun c => c.toString (escape := false)).getD ""

/-- A name that Lean made belongs to the written one that it is under: `f.match_1` is a part of `f`. Lean can make such a part private, also when `f` is not. -/
def Written.owner (k : Written) (n : Name) : Name :=
  ((up n).orElse fun _ => (privateToUserName? n).bind up).getD n
where
  up (m : Name) : Option Name :=
    if k.contains m then some m else match m with
      | .str p _ | .num p _ => up p
      | .anonymous => none

/-- Lean keeps a `match`, a case split or a proof as a definition of its own, named after the first declaration that needs it. Another one with the same `match` uses it
again, and that is no use of the first. The same holds for what Lean proves about such a part, as `f.match_1.eq_1`. -/
def isShared : Name → Bool
  | .str p s => (["match_", "_sparseCasesOn_", "_proof_"].any fun k => s.startsWith k && (s.drop k.length).all fun c => c.isDigit || c == '_') || isShared p
  | .num p _ => isShared p
  | .anonymous => false

#guard isShared `f._sparseCasesOn_1.else_eq && isShared `f.match_1.eq_1 && isShared `f.match_1 && !isShared `f.eq_1 && !isShared `f.matched

/-- All constants in the type and the value, and the constructors of a type. -/
def constantsOf (c : ConstantInfo) : List Name :=
  (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ match c with | .inductInfo v => v.ctors.toArray | _ => #[]).toList

structure Project where
  mods : Array Source
  /-- Files that could not be read, and why, with what can be told from the text: its code, and its words. -/
  bad : Array (String × String × Option (String × Array String))
  /-- What each file imports, those that could not be read behind the others. None says that it is not known. -/
  imports : Array (Option (Array Nat))
  /-- What each file reaches, itself included. -/
  below : Array (Std.HashSet Nat)
  /-- Builds that are not to be trusted, with the changed file. -/
  old : Std.HashMap Nat String
  known : Written
  /-- The files that have a name. Two programs both have a `main`. -/
  homes : Std.HashMap Name (Array Nat)
  /-- How many names look like this one in a source. Each file can have a private name of its own. -/
  alike : Std.HashMap Name Nat
  /-- What each part that declarations share uses itself. -/
  shared : Std.HashMap Name (List Name)
  /-- The written names by their last part. -/
  byLast : Std.HashMap String (List Name)

def Project.owner (p : Project) (n : Name) : Name := p.known.owner n
def Project.own (p : Project) (n : Name) : Bool := p.homes.contains n
def Project.pathOf (p : Project) (i : Nat) : String := if h : i < p.mods.size then p.mods[i].path else (p.bad.getD (i - p.mods.size) default).1

/-- Whether the file `i` can use this name. -/
def Project.can (p : Project) (i : Nat) (n : Name) : Bool := (p.homes[n]?).all (·.any (p.below.getD i {}).contains)

def written (mods : Array Source) : Written := Id.run do
  let mut out : Written := {}
  for m in mods do
    for (n, d) in m.spans do
      -- What Lean makes for a type, such as `casesOn`, has the place of the type.
      let made := m.spans[n.getPrefix]?.any fun p => p.range.pos == d.range.pos && p.range.endPos == d.range.endPos
      unless made do out := out.insert n (m.path, d.range.pos.line)
  return out

def Project.of (bare : Environment) (root : String) (l : Loaded) : IO Project := do
  let whole := l.mods.map fun m => (m.path, m.package, some m.name)
  -- A text with code in it needs the syntax of that code, so a Lean with some modules is better than one without.
  let env := (l.mods.back?.map (·.env)).getD bare
  let bad ← l.bad.mapM fun (f, e) => return (f, e, (← textOf root f).map (lex env))
  let now ← l.mods.mapM fun m => if m.fresh then pure (some (m.data.imports.map (·.module))) else headerOf root m.path
  let badNow ← l.bad.mapM fun (f, _) => headerOf root f
  let needs ← neededBy bare root l.packages
  let nodes := (whole.zip now).map (fun ((a, b, c), d) => (a, b, c, d)) ++ (l.bad.zip badNow).map fun ((f, _), d) => (f, (packageOf l.packages f).getD "", none, d)
  let imports := importsOf needs nodes
  let compiled := importsOf needs (l.mods.map fun m => (m.path, m.package, some m.name, some (m.data.imports.map (·.module))))
  let known := written l.mods
  let homes := l.mods.foldl (init := (∅ : Std.HashMap Name (Array Nat))) fun h m => m.data.constNames.foldl (init := h) fun h n => h.insert n ((h.getD n #[]).push m.i)
  let mut old := Std.HashMap.ofList (l.mods.toList.filterMap fun m => if m.fresh then none else some (m.i, m.path))
  let mut more := true
  while more do
    more := false
    for m in l.mods do unless old.contains m.i do
      if let some o := (compiled.getD m.i #[]).findSome? (old[·]?) then (old, more) := (old.insert m.i o, true)
  return {
    mods := l.mods, bad, old, known, homes
    imports := imports.zip nodes |>.map fun (is, _, _, _, now) => now.map fun _ => is
    below := (Array.range nodes.size).map fun i => if i < l.mods.size then reachOf compiled i else reachOf imports i
    alike := homes.fold (init := ∅) fun m n _ => m.insert (plain n) (m.getD (plain n) 0 + 1)
    shared := l.mods.foldl (init := ∅) fun s m => m.data.constants.foldl (init := s) fun s c => if isShared c.name then s.insert c.name (constantsOf c) else s
    byLast := known.fold (init := ∅) fun m n _ => m.insert (lastOf n) (n :: m.getD (lastOf n) []) }

/-- A private name is only unique together with its module. -/
def unique (n : Name) : String :=
  match privateToUserName? n, privatePrefix? n with
  | some u, some p => s!"{(privateModule p)}/{u}"
  | _, _ => toString n
where
  privateModule : Name → Name
    | .num p _ => privateModule p
    | .str (.str .anonymous "_private") s => .mkSimple s
    | .str p s => if p == .anonymous then (if s == "_private" then .anonymous else .mkSimple s) else .str (privateModule p) s
    | .anonymous => .anonymous

/-- The file that has a name, as the file `i` sees it. -/
def Project.home (p : Project) (i : Nat) (n : Name) : Nat :=
  let hs := p.homes.getD n #[]
  if hs.contains i then i else (hs.find? (p.below.getD i {}).contains).getD (hs.getD 0 i)

/-- A name that several files have is told apart by its file, and a private name by its module if another name looks like it. -/
def Project.shown (p : Project) (i : Nat) (n : Name) : String :=
  match p.homes[n]? with
  | some hs => if hs.size < 2 then
      match privateToUserName? n with
      | some u => if p.alike[u]? == some 1 then toString u else unique n
      | none => toString n
    else s!"{p.pathOf (p.home i n)}/{plain n}"
  | none => unique n

/-- A name in the contract. Who uses it has its last part as a word, as far as this reader says. -/
def Project.name (p : Project) (i : Nat) (n : Name) : Ir.Name := ⟨p.pathOf (p.home i n), lastOf n, p.shown i n⟩

/-- What the source names outside of a declaration is used by the file itself. -/
def fileName (path : String) : Ir.Name := ⟨path, "", path⟩

/-! ## Where a source writes names -/

structure Usages where
  /-- By the declaration that it is in, the first line of each name. -/
  inside : Std.HashMap (Name × Name) Nat := {}
  /-- Outside of every declaration that is kept, each with its place. -/
  loose : Array (Name × Position) := #[]
  /-- Where the index knows what a name is. -/
  told : Std.HashSet (Nat × Nat) := {}
  deriving Inhabited

def Project.usages (p : Project) (m : Source) : Usages := Id.run do
  let strings := m.data.constNames.foldl (init := (∅ : Std.HashMap String Name)) fun s n => s.insert (toString n) n
  let mut out : Usages := {}
  for (r, info) in m.index.references do
    let uses := info.usages.map fun u => (u, (⟨u.startPosLine + 1, u.startPosCharacter⟩ : Position))
    -- A variable has a place here too, and it is no name of the project.
    for (_, at_) in uses ++ (info.definition?.toArray.map fun u => (u, (⟨u.startPosLine + 1, u.startPosCharacter⟩ : Position))) do out := { out with told := out.told.insert (at_.line, at_.column) }
    let .const _ n := r | continue
    let n := n.toName
    for (use, at_) in uses do
      match use.parentDecl?.bind (strings[·]?) with
      | some d =>
        let k := (p.owner d, n)
        if (out.inside[k]?).all (at_.line < ·) then out := { out with inside := out.inside.insert k at_.line }
      | none => out := { out with loose := out.loose.push (n, at_) }
  return out

/-- What `c` uses, by relation. For a shared part of another declaration it is what that part uses. -/
def Project.usesOf (p : Project) (c : ConstantInfo) : List (String × Name) := Id.run do
  let value := match c with
    | .thmInfo v => v.value.getUsedConstants.toList.map ("proves", ·)
    | .defnInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .opaqueInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .inductInfo v => v.ctors.map ("states", ·)
    | _ => []
  let src := p.owner c.name
  let mut out := #[]
  let mut seen : Std.HashSet (String × Name) := {}
  let mut todo := c.type.getUsedConstants.toList.map ("states", ·) ++ value
  while !todo.isEmpty do
    let (rel, d) :: rest := todo | break
    todo := rest
    if seen.contains (rel, d) then continue
    seen := seen.insert (rel, d)
    match p.shared[d]? with
    | some parts => if p.owner d == src then out := out.push (rel, d) else todo := parts.map (rel, ·) ++ todo
    | none => out := out.push (rel, d)
  return out.toList
