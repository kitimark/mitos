import Links

/-! # What a declaration takes from the commands around it: an option, and what a deriving handler makes -/

set_option autoImplicit false

open Lean

/-- The options and the deriving handlers of the project. -/
structure Settings where
  options : Std.HashSet Name := {}
  handlers : List Name := []

def Project.settings (p : Project) : Settings := Id.run do
  let mut out : Settings := {}
  for r in p.reads do for c in r.mod.constants do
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
