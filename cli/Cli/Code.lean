module

public import Cli.Wired

public section

/-!
# The lines of code that belong to an answer

Nothing here changes what an answer says. A line is shown only if its file is the one that was read, because the places
in a compiled file are those of the text that it was built from.
-/

set_option autoImplicit false

namespace Cli
open Mitos

structure Code where
  /-- The lines of each file that can be shown. -/
  files : Std.HashMap String (Array String) := {}
  spans : Std.HashMap String Span := {}
  /-- Lines with the name as a word, in the files that open the answer. `none` if there is no such file. They are kept
  apart from `files`, because such a file can have other lines than the one that was read. -/
  text : Option (List (Place × String)) := none

/-- The name that this one is written inside of: a field, a constructor, or a function after `where`. -/
private def Code.outer (c : Code) (name : String) : Option String := do
  let s ← c.spans[name]?
  let up (n : String) := ".".intercalate (n.splitOn ".").dropLast
  [up name, up ((name.splitOn "/").getLastD "")].find? fun n => n != name && (c.spans[n]?).any fun o =>
    o.file == s.file && o.first ≤ s.first && s.last ≤ o.last

/-- The written declaration that a name is a part of, or the name itself. -/
def Code.whole (c : Code) (name : String) : String := Id.run do
  let mut n := name
  for _ in [0:20] do
    let some o := c.outer n | break
    n := o
  return n

def short (line : String) : String :=
  let l := line.trimAscii.copy
  if l.length > 140 then (l.take 140).copy ++ " …" else l

def Code.line (c : Code) (p : Place) : Option String := do
  let l := short (← (← c.files[p.path]?)[p.line - 1]?)
  guard (p.line != 0 && l != "")
  return l

private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'

/-- Whether a line has the name as a whole word. -/
def hasWord (word line : String) : Bool :=
  let rec go : List String → Bool
    | a :: b :: rest => (!(a.toList.getLast?.any wordChar) && !(b.toList.head?.any wordChar)) || go (b :: rest)
    | _ => false
  word != "" && go (line.splitOn word)

#guard hasWord "cut" "let xs := cut 3 ys"
#guard hasWord "cut" "Cli.cut"
#guard !hasWord "cut" "shortcut cuts cut'"
#guard hasWord "cut" "cuts cut"

/-- The end of a name, as a source writes it. -/
def lastPart (name : String) : String := (((name.splitOn "/").getLastD "").splitOn ".").getLastD ""

/-- The lines of a declaration without its comment, and the number of the first. -/
private def Code.lines (c : Code) (s : Span) : List (String × Nat) :=
  let all := (((c.files[s.file]?).getD #[]).extract (s.first - 1) s.last).toList.zipIdx s.first
  if all.head?.any (·.1.startsWith "/--") then (all.dropWhile fun l => (l.1.splitOn "-/").length < 2).drop 1 else all

/-- The head of a definition. Of a theorem only what it says, and at most `room` lines. -/
def Code.head (c : Code) (name : String) (room : Nat := 8) : List String := Id.run do
  let some s := c.spans[name]? | return []
  let lines := c.lines s
  let some (_, first) := lines.head? | return []
  let says := lines.head?.any fun l => ["theorem ", "lemma "].any fun k => (l.1.splitOn k).length > 1
  let mut out := #[s!"{s.file}:{first}"]
  for (l, _) in lines do
    if out.size > room then break
    out := out.push ("    " ++ l)
    if says && (l.trimAscii.copy.endsWith ":= by" || l.trimAscii.copy.endsWith ":=") then return out.toList
  return out.toList ++ if lines.length ≥ out.size then [s!"    … {lines.length + 1 - out.size} more lines"] else []

/-- Where `user` uses `name`, with the line. The compiled files do not always say more than the declaration. Then it is
the first line of it that has the word, or its head. -/
def Code.use (c : Code) (name user : String) (p : Place) (gap : String := "\n      ") : String :=
  let better := do
    let s ← c.spans[user]?
    guard (s.file == p.path && s.first == p.line)
    let lines := c.lines s
    let (_, n) ← (lines.find? fun (l : String × Nat) => hasWord (lastPart name) l.1) <|> lines.head?
    return ({ p with line := n } : Place)
  let p := better.getD p
  p.text ++ (c.line p).elim "" (gap ++ ·)

private def text? (root file : String) : IO (Option String) := (some <$> IO.FS.readFile s!"{root}/{file}") <|> pure none

/-- The text of each file, as far as it is the one that was read. -/
def codeOf (root : String) (spans : List Span) (files : List String) : IO Code := do
  let built := spans.foldl (init := (∅ : Std.HashMap String String)) fun m s => m.insert s.file s.of
  let mut out : Std.HashMap String (Array String) := {}
  for f in Std.HashSet.ofList files do
    if let some t ← text? root f then
      if built[f]?.all (· == textHash t) then out := out.insert f (t.splitOn "\n").toArray
  return { files := out, spans := .ofList (spans.map fun s => (s.name, s)) }

/-- Lines that have the word, in the files that open the answer. Of a declaration that Lean compiled it is known what it
uses, so in such a file only the lines between the declarations count. -/
private def Code.found (c : Code) (root word : String) (files : List String) (shown : Std.HashSet Place) : IO Code := do
  let inside := c.spans.fold (init := (∅ : Std.HashMap String (List Span))) fun m _ s => m.insert s.file (s :: m.getD s.file [])
  let mut out := #[]
  let mut any := false
  for f in files do
    -- Not every name at the start of a link is a file.
    let some t ← (if f.contains '.' then text? root f else pure none) | continue
    any := true
    let spans := (inside.getD f []).filter (·.of == textHash t)
    for (l, i) in (t.splitOn "\n").zipIdx 1 do
      if hasWord word l && !shown.contains ⟨f, i⟩ && !spans.any fun s => s.first ≤ i && i ≤ s.last then
        out := out.push (⟨f, i⟩, short l)
  return { c with text := if any then some out.toList else none }

/-- Read what the answer to one question needs. -/
def Wired.code (w : Wired) (root : String) (a : Walked) : IO Code := do
  let places := a.answer.hops.map (·.link.place)
  let own := (w.spans.find? (·.name == a.start.2)).map (·.file)
  let c ← codeOf root w.spans (own.toList ++ places.map (·.path))
  if !a.back then return c
  let blind := (a.answer.doubts.filterMap fun d => (d.hole.bind (·.src)).bind (·.head?)).eraseDups
  c.found root (lastPart a.start.2) blind (.ofList places)

end Cli
