import Text

/-! # What a command of a source can register, forget or search for, by its text -/

set_option autoImplicit false

open Lean

/-- The attributes in a list such as `simp, scoped grind =`, each with whether it is only for its own file. The ones in
`to_additive (attr := simp)` count too. -/
partial def attributesIn (list : String) : List (String × Bool) := Id.run do
  let mut items := []
  let mut item := ""
  let mut depth := 0
  for c in list.toList do
    if "([{".contains c then depth := depth + 1
    if ")]}".contains c then
      if depth == 0 then break
      depth := depth - 1
    if c == ',' && depth == 0 then (items, item) := (item :: items, "") else item := item.push c
  return (item :: items).flatMap fun a =>
    let inner := ((a.splitOn "attr").drop 1).flatMap fun t =>
      let t := t.trimAsciiStart.copy
      if t.startsWith ":=" then attributesIn (t.drop 2).copy else []
    let words := ((a.split Char.isWhitespace).toList.map (·.copy)).filter (· != "")
    let name := (words.dropWhile ["local", "scoped"].contains).headD ""
    -- `simp↓` and `grind!` are `simp` and `grind`.
    let short := String.ofList (name.toList.takeWhile fun c => !['!', '?', '↓', '↑', '←'].contains c)
    -- `grind norm` and others are kept elsewhere, and there can be new ones.
    let kind := ((words.dropWhile ["local", "scoped"].contains).drop 1).headD ""
    let short := if short == "grind" && (kind.take 1).copy.any Char.isAlpha && !["cases", "intro", "ext", "inj", "usr", "funCC"].contains kind
      then s!"grind {kind}" else short
    if name == "" then inner else (short, words.head? == some "local") :: inner

/-- Attributes for which the compiled files say when they act. `Project.patterns` reads that. -/
def recorded : List String := ["simp", "grind", "instance", "ext", "refl", "csimp"]

/-- Attributes that do nothing for a source that does not name the declaration. What `simps` and others make has a place inside
of the declaration, and an entry of its own if it is a `simp` theorem. -/
def idle : List String := ["inline", "always_inline", "macro_inline", "noinline", "specialize", "nospecialize", "inherit_doc", "deprecated",
  "expose", "no_expose", "reducible", "irreducible", "semireducible", "implicit_reducible", "instance_reducible", "nolint", "extern",
  "implemented_by", "never_extract", "pp_nodot", "coe", "simps", "to_additive", "mk_iff", "wikidata", "stacks"]

/-- Attributes of `idle` that make other declarations. -/
def makes : List String := ["simps", "to_additive"]

/-- The first words of commands that register no name. -/
def quietWords : List String := ["", "attribute", "example", "instance", "open", "namespace", "section", "end", "variable", "universe", "import",
  "module", "public", "noncomputable", "set_option", "omit", "include", "mutual", "termination_by", "decreasing_by", "grind_pattern", "#guard", "#eval",
  "#check", "#print", "#reduce", "#synth", "#guard_msgs", "#lint", "#lint-", "#grind_lint", "#adaptation_note"]

/-- What is left of the lines without the declarations at the `places`, everything at its place. It is what the other commands write. -/
def withoutDeclarations (lines : Array String) (places : List DeclarationRange) : Array String := Id.run do
  let mut out := lines
  for d in places do
    for l in [d.pos.line:d.endPos.line + 1] do
      if let some t := out[l - 1]? then
        if !(l > d.pos.line && l < d.endPos.line) || t != "" then
          let cs := t.toList
          let from_ := if l == d.pos.line then d.pos.column else 0
          let to := if l == d.endPos.line then d.endPos.column else cs.length
          out := out.set! (l - 1) (String.ofList (cs.take from_ ++ List.replicate (min to cs.length - from_) ' ' ++ cs.drop (max from_ to)))
  return out

/-- The commands that are no declaration, by the first line of each: those at the margin, and what is left next to a declaration or in its
lines. -/
def otherCommands (lines : Array String) (places : List DeclarationRange) : List (Nat × String) :=
  let rest := withoutDeclarations lines places
  let isBlank (t : String) : Bool := t.trimAscii.isEmpty
  (commandsOf lines).toList.flatMap fun (start, text) =>
    let left := (List.range (text.splitOn "\n").length).map fun k => (start + k, rest.getD (start + k - 1) "")
    match left with
    | [] => []
    | (l, first) :: more =>
      -- If a declaration starts the block, each line behind it can be another command.
      if isBlank first || first.startsWith " " then left.filter (!isBlank ·.2)
      else [(l, "\n".intercalate (first :: more.map (·.2)))]

/-- Commands that others can stand in. -/
def containers : List String := ["namespace", "section", "end", "public", "noncomputable", "mutual", "open", "set_option", "omit", "include"]

/-- The words of commands that can register a name for Lean, such as `attribute` or `notation`. -/
def loudWords (lines : Array String) (places : List DeclarationRange) : List String :=
  let loud (text : String) : List String := if quietWords.contains (firstWord text) then [] else wordsOf text
  -- An `attribute` can stand below a declaration too.
  let attributes := (commandsOf lines).toList.flatMap fun (_, text) => ((text.splitOn "attribute").drop 1).flatMap fun t =>
    let silent := ((t.trimAsciiStart.dropPrefix? "[").map fun t => attributesIn t.copy).all (·.all fun (a, own) =>
      own || a.startsWith "-" || recorded.contains a || idle.contains a && !makes.contains a)
    if silent then [] else wordsOf t
  attributes ++ (otherCommands lines places).flatMap fun (_, text) =>
    if containers.contains (firstWord text) then (startsIn text).flatMap loud else loud text

/-- Whether something in a command is checked by Lean and leaves nothing behind. A name in one of the quiet words other than these is
all that it uses. -/
def forgets (command : String) : Bool :=
  let words (l : String) : List String := ((l.split Char.isWhitespace).toList.map (·.copy)).filter (· != "")
  let benign := ["", "open", "attribute", "export", "universe", "namespace", "section", "end", "deriving", "include", "omit",
    "import", "public", "private", "meta", "noncomputable", "module", "set_option", "mutual"]
  let first := firstWord command
  -- `universe u variable (x : Nat)` is two commands.
  let starts (w : String) : Bool := ["variable", "example", "run_cmd", "run_meta", "run_elab", "initialize"].contains w || w.startsWith "#"
  !benign.contains first || (words command).any starts || containers.contains first && Id.run do
    -- A line with more space in front belongs to the command above it, but not to a container such as `namespace A`.
    let mut above : Option Nat := none
    for l in command.splitOn "\n" do
      let indent := (l.toList.takeWhile (· == ' ')).length
      let l := l.trimAscii.copy
      if l == "" then continue
      let own := firstWord l
      let isOwn := above.all (indent ≤ ·)
      if isOwn then
        if !benign.contains own then return true
        above := if containers.contains own then none else some indent
      if (l.splitOn " in ").length > 1 then return true
      -- `section variable (x : Nat)`, and `open A run_meta f`. A namespace starts with a big letter, as a rule.
      if own == "open" && ((words l).drop 1).any fun w => (w.take 1).copy.any Char.isLower && !["in", "scoped", "hiding", "renaming", "only"].contains w then return true
    return false

/-- Tactics that try each theorem, also one that nothing registered. -/
def searches (text : String) : Bool :=
  (wordsOf text).any ["exact?", "apply?", "rw?", "rewrites?", "try?", "hint", "suggestions", "observe?", "rw_search", "propose"].contains
