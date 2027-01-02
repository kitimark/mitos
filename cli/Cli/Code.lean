module

public import Cli.GoText
public import Cli.Route
public import Cli.Walked
meta import Cli.Found
meta import Cli.Route

public section

/-!
# The lines of code that belong to an answer

Nothing here changes what an answer says. A line is shown only if its file is the one that was read, because the places
in a compiled file are those of the text that it was built from.
-/

namespace Cli
open Mitos

structure Code where
  /-- The lines of each file that can be shown. -/
  files : Std.HashMap String (Array String) := {}
  spans : Std.HashMap String Span := {}
  /-- Lines with the name as a word, in the files that open the answer. `none` if there is no such file. They are kept
  apart from `files`, because such a file can have other lines than the one that was read. -/
  text : Option (List (Place × String)) := none
  /-- The lines with the name as a word, in the files of the places where a link can be missing. -/
  spelled : Std.HashMap String (Std.HashSet Nat) := {}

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

def short (line : String) (most : Nat := 140) : String :=
  let l := line.trimAscii.copy
  if l.length > most then (l.take most).copy ++ " …" else l

/-- All of a line, without the spaces around it. -/
def Code.whole? (c : Code) (p : Place) : Option String := do
  let l := (← (← c.files[p.path]?)[p.line - 1]?).trimAscii.copy
  guard (p.line != 0 && l != "")
  return l

def Code.line (c : Code) (p : Place) : Option String := (c.whole? p).map short

/-- How the files of each reader end. -/
def endingsOf : List (String × List String) :=
  [("go", ["go"]), ("lean", ["lean"]), ("ts", ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"]), ("c", ["c", "cc", "cpp", "cxx", "h", "hh", "hpp"])]

/-- What an answer is said to rest on. TypeScript is left out if the answer has names and all of it is code of another language: each link and each reason has a
place, and none is in a file of TypeScript. A code link never goes from one language to another, only an operation can join them. In JSON `given` still has all. -/
def said (who kinds : List String) (links reasons : List Place) : List String :=
  let ts := (endingsOf.lookup "ts").getD []
  let away (p : Place) := let parts := ((p.path.splitOn "/").getLastD "").splitOn "."; parts.length > 1 && !ts.contains (parts.getLastD "")
  if !links.isEmpty && kinds.all (· == "code") && (links ++ reasons).all away then who.filter (!·.startsWith "TypeScript") else who

#guard let who := ["Go", "TypeScript's type checker"]
  said who ["code"] [⟨"a.go", 1⟩] [⟨"b_test.go", 0⟩] == ["Go"] && [
    -- Nothing is found, an operation is on the way, a line or a reason is of TypeScript, and a reason names no file.
    said who ["code"] [] [], said who ["code", "operation"] [⟨"a.go", 1⟩] [], said who ["code"] [⟨"a.go", 1⟩, ⟨"b.ts", 1⟩] [],
    said who ["code"] [⟨"a.go", 1⟩] [⟨"b.tsx", 1⟩], said who ["code"] [⟨"a.go", 1⟩] [⟨"nobody", 0⟩]].all (· == who)

/-- The word that a source has to write to use this. For a parameter, `pkg.Run(f)`, it is the function. For an operation of HTTP it is the last part of the path that is written, and
there can be none. -/
def word (n : String) : String :=
  if Route.isHttp n then (((n.splitOn " ").getLastD "").splitOn "/").foldl (fun w p => if p == "" || p.startsWith "{" then w else p) "" else lastPart ((n.splitOn "(").headD "")

#guard word "a/b.T.Get" == "Get" && word "a/b.Run(f)" == "Run" && word "GET /api/filters/{}/" == "filters" && word "* /{**}" == "" && word "shop.v1.Orders/Get" == "Get"

private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Whether a line has the name as a whole word. A name of Lean can end with `!` or `?`. Before a name they are never a part of it. -/
def hasWord (word line : String) : Bool :=
  let rec go : List String → Bool
    | a :: b :: rest => (!(a.toList.getLast?.any wordChar) && !(b.toList.head?.any fun c => wordChar c || c == '!' || c == '?')) || go (b :: rest)
    | _ => false
  word != "" && go (line.splitOn word)

#guard hasWord "cut" "let xs := cut 3 ys"
#guard hasWord "cut" "Cli.cut"
#guard !hasWord "cut" "shortcut cuts cut'"
#guard hasWord "cut" "cuts cut"
#guard hasWord "cut" "if !cut() {" && !hasWord "cut" "cut! xs"

/-- At most about so many signs of a line: its start, or the first part that has the word if that comes later. -/
def near (word line : String) (most : Nat := 100) : String :=
  let l := line.trimAscii.copy
  if l.length ≤ most || hasWord word (l.take most).copy then short l most else
    let cs := l.toList
    match (List.range (l.length / 30 + 1)).find? fun i => hasWord word (.ofList ((cs.drop (30 * i)).take most)) with
    | some i => "… " ++ short (.ofList (cs.drop (30 * i))) most
    | none => short l most

#guard near "f" "a f b" 10 == "a f b" && near "cut" ("".pushn 'x' 90 ++ " := cut 3 " ++ "".pushn 'y' 90) 50 == "… " ++ "".pushn 'x' 30 ++ " := cut 3 " ++ "".pushn 'y' 10 ++ " …" && near "cut" ("".pushn 'x' 90) 50 == "".pushn 'x' 50 ++ " …"

/-- Whether a line of this file has one of the words, and is no comment to its end as Go and TypeScript write it. Only in Lean can
`!` or `?` end a name: `cut!()` and `cut?.()` of TypeScript call `cut`. -/
def mentions (file : String) (words : List String) (line : String) : Bool :=
  let text := if file.endsWith ".lean" then line else line.map fun c => if c == '!' || c == '?' then ' ' else c
  words.any (hasWord · text) && !(line.trimAscii.copy.startsWith "//" && !line.trimAscii.copy.startsWith "//go:")

#guard mentions "a.go" ["cut"] "cut() // it" && !mentions "a.go" ["cut"] "\t// cut" && mentions "a.go" ["cut"] "//go:linkname cut x.y"
#guard mentions "a.ts" ["cut"] "cut?.()" && mentions "a.ts" ["cut"] "this.cut!()" && !mentions "a.lean" ["cut"] "cut! xs"

/-- Some names are never written where they are used: a function without a name, what a file exports as `default`, a constructor, the parameter `run(f)` of the
function itself, and a file, which an import names by its path. -/
private def unwritable (n : String) : Bool :=
  let w := word n
  w == "" || w == "default" || w == "constructor" || n.contains '(' || !(lastFile n).contains '.' || (w.startsWith "func" && w.length > 4 && (w.drop 4).all Char.isDigit)
where lastFile (n : String) : String := (n.splitOn "/").getLastD ""

#guard unwritable "a.New.func1" && unwritable "src/a" && unwritable "a.run(f)" && !unwritable "a.function" && !unwritable "src/a.f"

/-- The first of these lines, and the next ones as long as a bracket is open. -/
def statement (ls : List String) : List String :=
  let rec go (open_ : Int) : List String → List String
    | [] => []
    | l :: ls =>
      let open_ := l.foldl (fun n c => if c == '(' then n + 1 else if c == ')' then n - 1 else n) open_
      l :: if open_ > 0 then go open_ ls else []
  go 0 ls

#guard statement ["f(a,", "  b)", "g(c)"] == ["f(a,", "  b)"] && statement ["f(a)", "g(c)"] == ["f(a)"]

/-- Whether what stands on the first line goes on in the second one: a bracket is open, or one of them has the sign for it at that end. -/
def goesOn (l next : String) : Bool :=
  let (a, b) := (l.trimAscii.copy, next.trimAscii.copy)
  (statement [l, next]).length == 2 || [".", ",", "=", "&&", "||", "+", "?", ":", "=>", "return", "<", "["].any (a.endsWith ·) || [".", "?", ":", "&&", "||", "+", "="].any (b.startsWith ·)

#guard goesOn "  return api" "    .load()" && goesOn "f(" "x)" && goesOn "const a =" "  b" && !goesOn "func a() { f() }" "func b() { g() }"

/-- A name without the place that tells it apart from another one with that name: `T.check` for `T.check@a.h:12`. -/
def unplaced (n : String) : String := match n.splitOn "@" with
  | [base, place] => if base != "" && place.contains ':' then base else n
  | _ => n

/-- In C++ a constructor, a destructor and an operator run without their name in the text, and no stored function can be a constructor or a destructor. -/
def silent (n : String) : Bool := match ((unplaced n).splitOn ".").reverse with
  | last :: before => last.startsWith "~" || last.startsWith "operator" || before.head? == some last
  | [] => false

#guard unplaced "n.T.check@a/b.h:12" == "n.T.check" && unplaced "a@b" == "a@b" && silent "n.T.T@a.h:1" && silent "n.T.~T" && silent "n.T.operator=" && !silent "n.T.check"

/-- Whether the code writes the name that a link leads to, at one of the places of the link. A call can go on in the next line. Only Go and TypeScript are looked at,
with the relation of their readers: Lean says itself that a term has a name, also if a tactic put it there. A file that cannot be shown counts as one that does. -/
def Code.writes (c : Code) (l : Link) : Bool :=
  l.rel != "uses" || l.place.line == 0 || l.place.path.endsWith ".lean" || unwritable l.dst ||
  [".cc", ".cpp", ".cxx", ".h", ".hpp"].any (l.place.path.endsWith ·) && silent l.dst || match c.files[l.place.path]? with
    | none => true
    | some ls => (Place.all l.at_).any fun p => mentions p.path [word (unplaced l.dst)] ((ls[p.line - 1]?).getD "") ||
      goesOn ((ls[p.line - 1]?).getD "") ((ls[p.line]?).getD "") && mentions p.path [word (unplaced l.dst)] ((ls[p.line]?).getD "")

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

/-- Where `user` uses `name`. The compiled files do not always say more than the declaration. Then it is the first line of
it that has the word, or its head. -/
def Code.place (c : Code) (name user : String) (p : Place) : Place :=
  let better := do
    let s ← c.spans[user]?
    guard (s.file == p.path && s.first == p.line)
    let lines := c.lines s
    let (_, n) ← (lines.find? fun (l : String × Nat) => hasWord (lastPart name) l.1) <|> lines.head?
    return ({ p with line := n } : Place)
  better.getD p

/-- No line of `user` has the word, and its text is the one that was read. So only the compiled code has this use. -/
def Code.unnamed (c : Code) (name user : String) : Bool := match c.spans[user]? with
  | some s => s.file.endsWith ".lean" && c.files.contains s.file && !(c.lines s).isEmpty && !(c.lines s).any fun l => hasWord (word name) l.1
  | none => false

#guard let c : Code := { files := .ofList [("a.lean", #["def f := 1", "theorem g : 1 = 1 := by", "  exact f_eq", "theorem h : f = 1 := rfl"])], spans := .ofList [("g", ⟨"g", "a.lean", 2, 3, ""⟩), ("h", ⟨"h", "a.lean", 4, 4, ""⟩), ("x", ⟨"x", "b.lean", 1, 1, ""⟩)] }
  c.unnamed "f" "g" && !c.unnamed "f" "h" && !c.unnamed "f" "x" && !c.unnamed "f" "gone"

/-- The same with the line of code. -/
def Code.use (c : Code) (name user : String) (p : Place) (gap : String := "\n      ") : String :=
  let p := c.place name user p
  p.text ++ (c.line p).elim "" (gap ++ ·)

/-- Uses with less text: each file once, with the names and the lines in it. -/
def perFile (rows : List (String × Place)) : List String :=
  (unique (rows.map (·.2.path))).map fun f =>
    let own := (rows.filter (·.2.path == f)).mergeSort fun a b => a.2.line ≤ b.2.line
    s!"  {if f == "" then "(no file)" else f}: " ++ ", ".intercalate (own.map fun (n, p) => if n == f || n == "" then toString p.line else if p.line == 0 then n else s!"{n}:{p.line}")

#guard perFile [("A.b", ⟨"x", 7⟩), ("c", ⟨"y", 0⟩), ("A.a", ⟨"x", 3⟩), ("x", ⟨"x", 9⟩)] == ["  x: A.a:3, A.b:7, 9", "  y: c"]

private def text? (root file : String) : IO (Option String) := (some <$> IO.FS.readFile s!"{root}/{file}") <|> pure none

/-- The text of each file, as far as it is the one that was read. -/
def codeOf (root : String) (spans : List Span) (files : List String) : IO Code := do
  let built := spans.foldl (init := (∅ : Std.HashMap String String)) fun m s => m.insert s.file s.of
  let mut out : Std.HashMap String (Array String) := {}
  for f in Std.HashSet.ofList files do
    if let some t ← text? root f then
      -- A reader of a text on the disk is run again after each change of it, and gives no hash.
      if built[f]?.all (fun h => h == "" || h == textHash t) then out := out.insert f (t.splitOn "\n").toArray
  return { files := out, spans := .ofList (spans.map fun s => (s.name, s)) }

/-- Lines that have one of the words, in the files that open the answer. Of a declaration that Lean compiled it is known what it
uses, so in such a file only the lines between the declarations count. -/
def Code.found (c : Code) (root : String) (words : List String) (files : List String) (shown : Std.HashSet Place) : IO Code := do
  let inside := c.spans.fold (init := (∅ : Std.HashMap String (List Span))) fun m _ s => m.insert s.file (s :: m.getD s.file [])
  let mut out := #[]
  let mut any := false
  -- In the order of the names, whatever a reader read first.
  for f in files.mergeSort do
    -- Not every name at the start of a link is a file.
    let some t ← (if f.contains '.' then textOf s!"{root}/{f}" else pure none) | continue
    any := true
    -- Most files have none of them.
    unless words.any fun x => (t.splitOn x).length > 1 do continue
    let spans := (inside.getD f []).filter (·.of == textHash t)
    for ((l, code), i) in ((t.splitOn "\n").zip ((codeText f t).splitOn "\n")).zipIdx 1 do
      if mentions f words code && !shown.contains ⟨f, i⟩ && !spans.any fun s => s.first ≤ i && i ≤ s.last then
        out := out.push (⟨f, i⟩, short l)
  return { c with text := if any then some out.toList else none }

/-- The place that a reason starts with, as in `a.ts:4 calls f`. -/
def placeOf (why : String) : Place := .of ((why.splitOn " ").headD "")

#guard placeOf "a/b.ts:4 calls f" == ⟨"a/b.ts", 4⟩ && placeOf "a.go has the word F" == ⟨"a.go", 0⟩

/-- Where these words are, for the order of the reasons. -/
def Code.spell (c : Code) (root : String) (words reasons : List String) : IO Code := do
  let mut out := ∅
  for f in unique (reasons.map (placeOf · |>.path)) do
    if !f.contains '.' then continue
    let some t ← text? root f | continue
    -- Most files have none of them.
    unless words.any fun x => (t.splitOn x).length > 1 do continue
    out := out.insert f (.ofList (((t.splitOn "\n").zipIdx 1).filterMap fun (l, i) => if mentions f words l then some i else none))
  return { c with spelled := out }

/-- How far a reason is from the name that was asked for: it says the word, its line has it, its file has it, or none of these. A question can have 1,300
reasons of which 35 say the word, and an answer shows five. -/
def Code.far (c : Code) (words : List String) (why : String) : Nat :=
  let p := placeOf why
  if words.any (hasWord · why) then 0 else match c.spelled[p.path]? with
    | some ls => if ls.contains p.line then 1 else if ls.isEmpty then 3 else 2
    | none => 3

#guard let c : Code := { spelled := .ofList [("a.ts", .ofList [4]), ("b.ts", ∅)] }
  ["b.ts:1 calls x", "a.ts:9 calls x", "a.ts:4 calls x", "z.ts:1 takes f of a value", "z.ts:1 calls x"].map (c.far ["f"]) == [3, 2, 1, 0, 3]

/-- Read what the answer to one question needs. -/
def Wired.code (w : Wired) (root : String) (a : Walked) : IO Code := do
  let places := a.hops.map (·.link.place)
  let own := (w.spans.find? (·.name == a.start.name)).map (·.file)
  let c ← codeOf root w.spans (own.toList ++ places.map (·.path))
  if !a.back then return c
  let blind := (a.answer.holes.filterMap (·.src.name?)).eraseDups
  c.found root [word a.start.name] blind (.ofList places)

end Cli
