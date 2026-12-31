import Links

/-! # What a declaration takes from the commands around it: an option, and what a deriving handler makes -/

set_option autoImplicit false

open Lean

/-- What Lean runs for a declaration that writes none of its names. The attribute alone makes it run. -/
structure Stage where
  name : Name
  /-- What it is, for a person. -/
  what : String
  /-- Whether a declaration with these words can get to it, and whether it has code. -/
  runsFor : Std.HashSet String → Bool → Bool

/-- The passes of the compiler, what suggests theorems, and the `cbv_simproc`s, by the entries that their attributes leave. Lean does not say which declaration
took one. -/
def stagesIn (mod : ModuleData) : List Stage :=
  let suggests := ["suggestions", "try?", "exact?", "apply?", "rw?", "hint"]
  let of (what : String) (runsFor : Std.HashSet String → Bool → Bool) (ns : Array Name) : List Stage := ns.toList.map (⟨·, what, runsFor⟩)
  of "a pass of the compiler" (fun _ code => code) (entriesNamed Name `Lean.Compiler.LCNF.passManagerExt mod) ++
    of "a function that suggests theorems" (fun words _ => suggests.any words.contains) (entriesNamed Name `Lean.LibrarySuggestions.librarySuggestionsAttr mod) ++
    -- Its entries have the form of those of a `simproc`.
    of "a cbv_simproc" (fun words _ => words.any fun w => (w.splitOn "cbv").length > 1) ((entriesNamed Meta.Simp.SimprocDecl `Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt mod).map (·.declName))

/-- The options and the deriving handlers of the project. -/
structure Settings where
  options : Std.HashSet Name := {}
  handlers : List Name := []
  stages : List Stage := []

def Project.settings (p : Project) : Settings := Id.run do
  let mut out : Settings := {}
  for r in p.reads do
    out := { out with stages := (stagesIn r.mod).map (fun s => { s with name := p.known.owner s.name }) ++ out.stages }
    for c in r.mod.constants do
    if c.type.getAppFn.isConstOf ``Lean.Option then out := { out with options := out.options.insert (p.known.owner c.name) }
    if ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).any (·.contains ``Elab.registerDerivingHandler) then
      out := { out with handlers := p.known.owner c.name :: out.handlers }
  return out

/-- `set_option a true in` is about the next declaration, and without the `in` about each one below it. -/
def isForNext (lines : Array String) (line : Nat) : Bool :=
  let rest := (((lines.getD (line - 1) "").splitOn "set_option").drop 1).head?.getD ""
  let words := ((rest.split Char.isWhitespace).toList.map (·.copy)).filter (· != "")
  words[2]? == some "in" || words.length ≤ 2 && firstWord (lines.getD line "") == "in"

#guard isForNext #["set_option a true in", "def b := 1"] 1 && isForNext #["set_option a true", "  in def b := 1"] 1 && !isForNext #["set_option a true", "def b := 1"] 1

def Project.saySettings (p : Project) (s : Settings) (u : File) (w : Usages) : IO Unit := do
  let placed := (u.named.toList.filterMap fun n => (u.spans[n]?).map fun d => (n, d.range.pos)).mergeSort fun a b => a.2.lt b.2
  let code := (u.r.code.splitOn "\n").toArray
  for (o, line) in (w.loose.toList.map fun (d, line) => (p.known.owner d.toName, line)).eraseDups do
    if s.options.contains o then
      let below := placed.filter fun (n, a) => line ≤ a.line && n != o
      if isForNext code line then
        -- Parts of one declaration start with it, as the fields of a structure do.
        for (n, a) in below do if below.head?.any fun (m, b) => b.line == a.line || m.isPrefixOf n then
          say [("rel", "names"), ("from", p.shown u n), ("to", p.shown u o), ("at", s!"{u.r.path}:{line}")]
      else if !below.isEmpty then
        let g := s!"below {p.shown u o} in line {line} of {u.r.path}"
        say [("group", g), ("names", .arr (below.map fun (n, _) => (p.shown u n : Json)).toArray)]
        say [("rel", "names"), ("from-among", g), ("to", p.shown u o), ("hole", s!"{u.r.path} sets the option {p.shown u o} above it, and Lean does not say if that changes something")]
  let coded := u.r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c => if c matches .defnInfo _ | .opaqueInfo _ then s.insert (p.known.owner c.name) else s
  let stages := s.stages.filter fun t => (p.homes.getD t.name #[]).any fun i => i != u.i && u.below.contains i
  unless stages.isEmpty do
    let texts := placed.map fun (n, _) => (n, Std.HashSet.ofList (wordsOf (u.textOf n)))
    for t in stages do
      let ns := (texts.filter fun (n, words) => t.runsFor words (coded.contains n)).map (p.shown u ·.1)
      unless ns.isEmpty do
        let g := s!"what {p.shown u t.name} runs for in {u.r.path}"
        say [("group", g), ("names", .arr (ns.map Json.str).toArray)]
        say [("rel", "names"), ("from-among", g), ("to", p.shown u t.name), ("hole", s!"{p.shown u t.name} is {t.what}, and Lean does not say for which declaration it did something")]
  let handlers := s.handlers.filter fun n => (p.homes.getD n #[]).any u.below.contains
  if handlers.isEmpty || !has u.r.code "deriving" then return
  let types := u.r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c => if c matches .inductInfo _ then s.insert c.name else s
  let blocks := (commandsOf code).filter fun (_, t) => has t "deriving"
  for (d, a) in placed do
    if types.contains d || types.contains d.getPrefix || handlers.contains d then continue
    let made := blocks.any fun (l, t) => l ≤ a.line && a.line < l + (t.splitOn "\n").length &&
      let before := (t.splitOn "\n").take (a.line - l + 1)
      has ("\n".intercalate (before.dropLast ++ [((before.getLast?.getD "").take (a.column + 8)).copy])) "deriving"
    if made then for h in handlers do
      say [("rel", "computes"), ("from", p.shown u d), ("to", p.shown u h), ("hole", s!"{p.shown u d} can be made by a deriving handler of the project, and Lean does not say by which")]
