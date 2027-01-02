import Registry

/-! # What a declaration, or a command that leaves nothing behind, can have used without a name -/

set_option autoImplicit false

open Lean Registered

/-- Modules of files that `m` has taken something from without a trace in a term, as Lean wrote down for its command `shake`. An older Lean says nothing. -/
unsafe def tookUnsafe (m : Source) : Option NameSet :=
  (m.data.entries.find? fun e => lastOf e.1 == "extraModUses").map fun (_, xs) => (unsafeCast xs : Array ExtraModUse).foldl (fun s e => s.insert e.module) {}
@[implemented_by tookUnsafe] opaque Source.took (m : Source) : Option NameSet

/-- The syntax and the words of a piece of a source. -/
structure Wrote where
  kinds : NameSet := {}
  /-- Those that are not only in a pattern. A quote there asks for a syntax, and makes none. -/
  here : NameSet := {}
  words : Std.HashSet String := {}
  /-- Each name in a syntax that is not Lean's, with its place, and each text there. Lean does not say what such a syntax does with them. -/
  idents : Array (Name × Position) := #[]
  texts : List String := []
  deriving Inhabited

/-- What a piece of a source has. -/
partial def wroteIn (map : FileMap) (isForeign : Name → Bool) (stx : Syntax) : Wrote := go false false stx {}
where
  go (foreign inPattern : Bool) (stx : Syntax) (out : Wrote) : Wrote := match stx with
    | .node _ k args =>
      let foreign := foreign || isForeign k
      let out := { out with kinds := out.kinds.insert k, here := if inPattern then out.here else out.here.insert k }
      let out := if let some s := stx.isStrLit? then if foreign then { out with texts := s :: out.texts } else out else out
      -- The patterns of an alternative are its second part.
      args.zipIdx.foldl (fun out (x, i) => go foreign (inPattern || k == ``Parser.Term.matchAlt && i == 1) x out) out
    | .ident i _ n _ =>
      let out := { out with words := out.words.insert (lastOf n) }
      match foreign, i.getPos? with
      | true, some p => { out with idents := out.idents.push (n.eraseMacroScopes, map.toPosition p) }
      | _, _ => out
    | .atom _ a =>
      let out := { out with words := out.words.insert a }
      -- A comment of a declaration is a text with names in it.
      if a.length > 12 then { out with words := out.words.insertMany ((a.split fun c => !isIdRest c).toList.map (·.copy)) } else out
    | .missing => out

def Wrote.add (a b : Wrote) : Wrote := ⟨b.kinds.foldl (·.insert ·) a.kinds, b.here.foldl (·.insert ·) a.here, a.words.insertMany b.words, a.idents ++ b.idents, a.texts ++ b.texts⟩

def holds (map : FileMap) (r : DeclarationRange) (stx : Syntax) : Bool := match stx.getPos?, stx.getTailPos? with
  | some a, some b => !r.pos.lt (map.toPosition a) && !(map.toPosition b).lt r.endPos
  | _, _ => false

/-- The smallest piece of a command that has this place. -/
partial def smallest (map : FileMap) (stx : Syntax) (r : DeclarationRange) : Syntax :=
  match stx.getArgs.find? (holds map r) with
  | some x => smallest map x r
  | none => stx

/-- Commands of Lean in which each declaration has its own text. -/
def declaring : List Name := [``Parser.Command.declaration, ``Parser.Command.mutual, ``Parser.Command.initialize, ``Parser.Command.«deriving»]

instance : Inhabited FileMap := ⟨"".toFileMap⟩

/-- What one file has, for the steps below. -/
structure Here where
  m : Source
  cmds : Array Cmd
  map : FileMap
  uses : Usages
  /-- Its written declarations, each with its place if it has one. -/
  named : Array Name
  wrote : Std.HashMap Name Wrote
  /-- The command of each. -/
  within : Std.HashMap Name Cmd
  /-- Commands that leave nothing behind. -/
  silent : Array Cmd
  /-- The constants of each declaration, also those of a library and those of the parts that Lean made for it. -/
  terms : Std.HashMap Name (Std.HashSet Name)
  deriving Inhabited

/-- Commands of Lean that can use something, and no compiled file says what: `example`, `#eval`, `run_cmd` and `variable`. -/
def forgets (stx : Syntax) : Bool := Id.run do
  for x in stx.topDown do
    if x.isOfKind ``Parser.Command.example || x.isOfKind ``Parser.Command.variable then return true
    for y in x.getArgs do if let .atom _ a := y then
      if a.startsWith "#" && ((a.drop 1).take 1).copy.any Char.isAlpha || a.startsWith "run_" then return true
  return false

def Project.here (p : Project) (isForeign : Name → Bool) (m : Source) (cmds : Array Cmd) : Here := Id.run do
  let map := m.text.toFileMap
  let named := (m.data.constNames.foldl (init := (∅ : Std.HashSet Name)) fun s n => s.insert (p.owner n)).toArray
  let mut wrote := {}
  let mut within := {}
  for n in named do
    if let some s := m.spans[n]? then
      if let some c := cmds.find? (·.holds s.range.pos) then
        let inner := Cmd.inner c.stx
        -- What a command of the project or an attribute made is written with all of the command.
        let whole := !declaring.contains inner.getKind || inner.isOfKind ``Parser.Command.declaration && holds map s.range inner[0]
        within := within.insert n c
        wrote := wrote.insert n (wroteIn map isForeign (if whole then c.stx else smallest map inner s.range))
  let starts := m.spans.toList.filterMap fun (n, s) => if p.known.contains n then some s.range.pos else none
  let quiet := declaring ++ [``Parser.Command.moduleDoc, ``Parser.Command.attribute, ``Parser.Command.import, ``Parser.Command.export, ``Parser.Command.universe,
    ``Parser.Command.include, ``Parser.Command.omit, ``Parser.Command.grindPattern, ``Parser.Command.set_option] ++ scoping
  let silent := cmds.filter fun c => c.broken || forgets c.stx || !quiet.contains (Cmd.inner c.stx).getKind && !starts.any c.holds
  let terms := m.data.constants.foldl (init := (∅ : Std.HashMap Name (Std.HashSet Name))) fun t c => t.alter (p.owner c.name) fun s => some ((s.getD {}).insertMany (constantsOf c))
  return { m, cmds, map, uses := p.usages m, named, wrote, within, silent, terms }

/-- The names of the project that some words can mean, in the file `i`. -/
def Project.meant (p : Project) (i : Nat) (words : Array String) : List Name :=
  (Std.HashSet.ofArray words).toList.flatMap fun w => (p.byLast.getD w []).filter (p.can i)

/-- The names that are written there and that the index does not have. A tactic of a project can take a name that it does not tell. -/
def Project.untold (p : Project) (h : Here) (w : Wrote) : List Name :=
  p.meant h.m.i ((w.idents.filter fun (_, at_) => !h.uses.told.contains (at_.line, at_.column)).map fun (n, _) => lastOf n) ++
    w.texts.flatMap fun t => (p.byLast.getD (lastOf t.toName) []).filter (p.can h.m.i)

/-- What acts because of a syntax or a word. -/
def Registry.called (r : Registry) (p : Project) (i : Nat) (kinds : List Name) (words : List String) : List Entry :=
  (kinds.flatMap fun k => (r.byKind.getD k #[]).toList) ++ (words.flatMap fun w => (r.byWord.getD w #[]).toList) |>.filter fun e => (p.below.getD i {}).contains e.file

/-- Tactics that try each theorem, also one that nothing registered. -/
def searching : List String := ["exact?", "apply?", "rw?", "rewrites?", "try?", "hint", "suggestions", "+suggestions", "observe?", "rw_search", "propose"]

/-- Whether a program behind this command looks through all declarations, as `#lint` and `#print prefix` do. Lean's own code is no part of the search, but for what gives them all. -/
def Source.looksThrough (m : Source) (kind : Name) : Bool := Id.run do
  let start := (Elab.Command.commandElabAttribute.getEntries m.env kind).map (·.declName) ++ (Elab.macroAttribute.getEntries m.env kind).map (·.declName)
  let mut seen : Std.HashSet Name := .ofList start
  let mut todo := start
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    let some c := m.find? n | continue
    for x in constantsOf c do
      if goesThrough x then return true
      let home := (m.env.getModuleIdxFor? x).map fun i => m.env.header.moduleNames.getD i .anonymous
      unless seen.contains x || home.any isOfLean do
        seen := seen.insert x
        todo := x :: todo
  return false

/-- All names that a file can use. -/
def Project.near (p : Project) (i : Nat) : List Name := p.known.toList.filterMap fun (n, _) => if p.can i n then some n else none

/-- What can act in the file `i`, in code that no compiled file tells of. -/
def Project.acting (p : Project) (r : Registry) (i : Nat) (start : List Name) (kinds : List Name) (words : List String) : List Name :=
  if words.any searching.contains then p.near i else
  let can := p.can i
  let more := (r.called p i kinds words).map (·.name)
  let lint := words.any (·.startsWith "#grind_lint")
  -- These look at each name of a kind, and at their own file or at all.
  let tried := if lint then (r.entries.toList.filter fun e => (lastOf e.ext).startsWith "grind" && can e.name).map (·.name)
    else if words.contains "#lint" then (r.entries.toList.filter fun e => e.file == i || words.contains "in" && can e.name).map (·.name) else []
  (r.always.get ++ actsIn (r.also start (more ++ tried))).filter can

/-! ## Declarations -/

/-- For each file, what the gaps of its declarations need to know. -/
structure Around where
  took : Option NameSet
  /-- What can have acted without a trace, and why a person should believe it. -/
  quiet : Array Entry
  /-- The coercions that can be unfolded, and the instances that can be copied. -/
  coercions : List Name
  copied : List Name
  /-- It can run code of a library that is not read here. -/
  library : Bool

def Project.around (p : Project) (r : Registry) (h : Here) : Around :=
  let i := h.m.i
  let below := p.below.getD i {}
  let took := h.m.took
  let took? (f : Nat) : Bool := f == i || took.all fun t => (p.mods[f]?).any fun m => t.contains m.name
  let quiet := r.quiet.filter fun e => below.contains e.file && (!e.recorded || took? e.file)
  let near (n : Name) : Bool := (p.homes.getD n #[]).any below.contains
  let insts := r.instances.toList.filter fun (n, _) => near n
  let coercions := (insts.filter fun (n, isCoe) => isCoe && ((p.homes.getD n #[]).any took?)).map (·.1)
  let library := below.toArray.any fun f => (p.mods[f]?).any fun m => m.data.imports.any fun x => !isOfLean x.module && !p.mods.any (·.name == x.module)
  { took, quiet, coercions, copied := insts.map (·.1), library }
