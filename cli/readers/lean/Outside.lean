import Ran

/-! # What an attribute or a command registers for code that is not Lean's own

Lean has some 150 attributes, and what each of them does is followed. One of a library, such as `positivity` of Mathlib, or of the project puts the name into an
extension, and a tactic or a `simproc` reads it there and can run it. The finished proof then names neither. So the extension has a hole to each name that something
can have put there. The extension of a library has no name here, so each declaration that can run code of a library has this hole itself. -/

set_option autoImplicit false

open Lean

/-- The attributes of Lean itself, taken from the Lean that builds the reader. -/
elab "attributesOfLean" : term => do return mkStrLit ("\n".intercalate ((getAttributeNames (← getEnv)).map toString))

def attributesOfLeanText : String := attributesOfLean

/-- Some have another name in a source, such as `simproc`, and that is a word of their syntax. -/
private def leansAttributes : Std.HashSet String := .ofList (attributesOfLeanText.splitOn "\n" ++ tokensOfLeanText.splitOn "\n" ++ recorded ++ idle)

#guard ["simp", "simproc", "norm_cast", "term_elab", "grind", "deprecated"].all leansAttributes.contains && !leansAttributes.contains "positivity"

private def leansWords : Std.HashSet String := .ofList (tokensOfLeanText.splitOn "\n" ++ quietWords ++ ["lemma", "alias"])

/-- Whether a text has an attribute that Lean does not have. -/
def hasOutside (text : String) : Bool :=
  (text.splitOn "@[").tail.any fun t => (attributesIn t).any fun (a, _) => a != "" && !a.startsWith "-" && !leansAttributes.contains a

#guard hasOutside "@[simp, positivity f _] def x" && hasOutside "@[to_additive (attr := mine)] def x" && !hasOutside "@[simp, scoped grind =, -simp] def x" && !hasOutside "def x := #[1]"

/-- The words of a command that can register a name for something else than Lean: an `attribute`, and a command that Lean does not have. -/
def outsideWords (text : String) : List String :=
  if ((text.splitOn "attribute").drop 1).any fun t => (t.trimAsciiStart.startsWith "[") && hasOutside ("@" ++ t.trimAsciiStart.copy) then wordsOf text
  else if containers.contains (firstWord text) then (startsIn text).flatMap fun t => if leansWords.contains (keywordOf t) then [] else wordsOf t
  else if leansWords.contains (keywordOf text) then [] else wordsOf text

/-- The declarations that somebody else than Lean can find in an extension. -/
def Project.outside (p : Project) : Std.HashSet Name := Id.run do
  let mut out := ∅
  for (r, i) in p.reads.zipIdx do
    let lines := (r.code.splitOn "\n").toArray
    let places := (ranges r.mod).toList
    for (n, d) in places do
      if p.known.contains n then
        let text := "\n".intercalate (lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
        -- A command of somebody else can write the attribute itself.
        if hasOutside text || !leansWords.contains (keywordOf text) && keywordOf text != "" then out := out.insert n
    let below := reachOf p.compiledImports i
    -- A command can also stand below a declaration, further to the right. The rest of a line that starts with a word of Lean belongs to that word.
    let left := (otherCommands lines (places.map (·.2.range))).filter fun (l, t) => firstWord (lines.getD (l - 1) "") == firstWord t
    let words := ((commandsOf lines).toList ++ left).flatMap fun (_, t) => outsideWords t
    for w in Std.HashSet.ofList words do
      for n in p.byLast.getD w [] do if (p.homes.getD n #[]).any below.contains then out := out.insert n
  return out

/-- Whether a file has something of a library that is not read here: it imports one, or a file that does. -/
def Project.takesOutside (p : Project) : Std.HashSet Nat := Id.run do
  let mine := Std.HashSet.ofList (p.nodes.toList.filterMap (·.2.2.1))
  let direct := Std.HashSet.ofList (p.reads.zipIdx.toList.filterMap fun (r, i) =>
    if r.mod.imports.any fun m => !mine.contains m.module && ![`Init, `Std, `Lean, `Lake].contains m.module.getRoot then some i else none)
  if direct.isEmpty then return ∅
  return .ofList ((List.range p.reads.size).filter fun i => (reachOf p.compiledImports i).any direct.contains)

/-- The holes of one file: from its declarations, if it has something of a library, and from each extension that it makes. -/
def Project.sayOutside (p : Project) (outside : Std.HashSet Name) (takes : Std.HashSet Nat) (u : File) : IO Unit := do
  if outside.isEmpty then return
  let say_ (from_ : List (String × Json)) (group : String) (names : List Name) (why : String) : IO Unit := do
    if names.isEmpty then return
    say [("group", group), ("names", .arr (names.map fun n => (p.shown u n : Json)).toArray)]
    for rel in ["states", "computes", "proves"] do say ([("rel", (rel : Json))] ++ from_ ++ [("among", (group : Json)), ("hole", (why : Json))])
  let of (n : Name) : Array Nat := p.homes.getD n #[]
  if takes.contains u.i then
    let g := s!"declarations of {u.r.path}"
    let names := outside.toList.filter fun n => (of n).any u.below.contains
    unless names.isEmpty do say [("group", g), ("in", .arr #[(u.r.path : Json)])]
    say_ [("from-among", g)] s!"registered for a library in reach of {u.r.path}" names s!"{u.r.path} can run a tactic or a simproc of a library, and Lean does not say what that found under an attribute"
  let mut done : Std.HashSet Name := ∅
  for c in u.r.mod.constants do
    let n := p.known.owner c.name
    if isExtension c.type && !done.contains n then
      done := done.insert n
      -- Only a file that imports the extension can put something there.
      let names := outside.toList.filter fun m => m != n && (of m).any fun i => i == u.i || (reachOf p.compiledImports i).contains u.i
      say_ [("from", p.shown u n)] s!"registered for {p.shown u n}" names s!"an attribute or a command can put a name into {p.shown u n}, and Lean does not say who takes it out"
