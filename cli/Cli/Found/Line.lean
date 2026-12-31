module

public import Cli.Found.Basic
public import Cli.Asked

public section

/-!
# What one line of a reader says

A line is one fact, or an error. `readers/README.md` says how each is written.
-/

namespace Cli
open Mitos

/-- What a line says of a group, before `of` is looked up. -/
structure GroupLine where
  name : String
  under : Option (List String) := none
  files : Option (List String) := none
  registered : Bool := false
  names : Option (List String) := none
  words : Option (List String) := none
  loosely : Bool := false
  own : Bool := false
  of : Option String := none
  deriving DecidableEq

/-- The group itself, so far as this line has it. -/
def GroupLine.alone (g : GroupLine) : Group :=
  { under := g.under.toList, files := g.files.map .ofList, registered := g.registered, loosely := g.loosely, own := g.own, names := g.names.map .ofList
    words := g.words.map fun ws => .ofList (if g.loosely then ws.map spelling else ws) }

/-- One line. It is plain data, so that it can be kept as it is (`Cli/Found/Kept.lean`). -/
inductive Fact where
  | link (unit : String) (l : Link)
  | hole (unit : String) (h : Hole)
  | read (unit rel who : String)
  | name (unit rel name : String) (file : Option String) (note : Option String) (registered : Bool) (span : Option Span)
  | group (g : GroupLine)
  /-- Something general leads to these names. No answer rests on it. -/
  | apart (why : String) (names : List String)
  /-- What a person has to know so that no link is missing at the holes with these reasons. No answer rests on it. With `direct` it is about who uses a
  thing directly, and no other question has it. With `only` they are places where a name can be used and nobody resolved it, and they open no walk. -/
  | unless (sentence : String) (reasons : List String) (direct only : Bool)
  /-- What the reader finds is what this resolves, such as a type checker. An answer about who uses a name of it says no more. -/
  | resolves (by_ : String)
  | files (read : List String)
  /-- No program has code of the first package and of one of the last. -/
  | program (name : String) (rels without : List String)
  /-- No program has code of two of these files. -/
  | alone (rels files : List String)
  /-- In JSON, for the extensions. -/
  | call (json : String)
  | lostCall (to why : String)
  /-- The reader asked the disk this. With a unit, what it says of the unit rests on it. -/
  | asked (unit : Option String) (q : Question)
  deriving DecidableEq

/-- The fields of each kind of line. A line with one that its kind does not have could mean two things, and one of them would be lost. -/
def fields : List (String × List String) := [
  ("call", ["unit", "call", "from", "to", "at", "args", "path", "line"]),
  ("lost call", ["unit", "call", "hole", "to"]),
  ("group", ["unit", "group", "under", "in", "words", "registered", "names", "loosely", "own", "of"]),
  ("list apart", ["apart", "names"]),
  ("sentence", ["unless", "holes", "direct", "only"]),
  ("resolver", ["resolves"]),
  ("list of files", ["unit", "files"]),
  ("program", ["program", "rels", "without"]),
  ("list of files that run alone", ["alone", "rels"]),
  ("question", ["unit", "asked", "path", "ends", "name", "run"]),
  ("name", ["unit", "rel", "name", "in", "note", "registered", "file", "of", "first", "last"]),
  ("hole", ["unit", "rel", "hole", "from", "from-among", "to", "among"]),
  ("read", ["unit", "rel", "read", "reader"]),
  ("link", ["unit", "rel", "from", "to", "at"])]

/-- The names of the fields of a line. -/
def Line.keys : Lean.Json → List String
  | .obj kvs => kvs.toList.map fun (k, _) => k
  | _ => []

/-- A field that this kind of line does not have is an error. -/
def Line.only (j : Lean.Json) (kind : String) : Except String Unit :=
  match (Line.keys j).find? fun k => !((fields.lookup kind).getD []).contains k with
  | some k => throw s!"a line is a {kind} and has `{k}`: {j.compress}"
  | none => pure ()

def Line.get (j : Lean.Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def Line.yes (j : Lean.Json) (k : String) : Except String Bool := if (Line.keys j).contains k then j.getObjValAs? Bool k else pure false

private def GroupLine.ofJson (whole : String → String) (g : String) (j : Lean.Json) : Except String GroupLine := do
  Line.only j "group"
  let list (k : String) : Except String (Option (List String)) := match j.getObjVal? k with
    | .ok v => return some (← Lean.fromJson? (α := Array String) v).toList
    | .error _ => return none
  let under ← list "under"
  -- No name starts with one of these and then `.` or `/`, so the hole would open nothing. `* /a` is an operation of HTTP for each method.
  for f in under.getD [] do
    if f == "" || f == "." || f.startsWith "/" || f.startsWith "./" || f.endsWith "/" || f.contains '*' && f != "* " then
      throw s!"the group {g} is under {repr f}, and a folder is written as in `api/client`. Leave `under` out for every name"
  let loosely ← Line.yes j "loosely"
  return { name := whole g, of := (Line.get j "of").map whole, under, files := ← list "in", registered := ← Line.yes j "registered", loosely, own := ← Line.yes j "own"
           names := ← list "names", words := ← list "words" }

/-- What a line says that the reader asked the disk. -/
private def Question.ofJson (kind : String) (j : Lean.Json) : Except String Question := do
  Line.only j "question"
  let list (k : String) : Except String (List String) := return (← j.getObjValAs? (Array String) k).toList
  match kind with
  | "file" => return .file (← j.getObjValAs? String "path")
  | "there" => return .there (← j.getObjValAs? String "path")
  | "folder" => return .folder (← j.getObjValAs? String "path") (← list "ends")
  | "beside" => return .beside (← j.getObjValAs? String "path")
  | "real" => return .real (← j.getObjValAs? String "path")
  | "variable" => return .variable (← j.getObjValAs? String "name")
  | "command" => return .command (← list "run") (← j.getObjValAs? String "path" <|> pure ".")
  | _ => throw s!"nobody can ask for a {kind}: {j.compress}"

/-- One line. `name` is the reader, whose name is in front of each of its groups. -/
def Fact.ofJson (name : String) (rels : List String) (j : Lean.Json) : Except String Fact := do
  let whole (g : String) := s!"{name}: {g}"
  let has (k : String) := (Line.keys j).contains k
  if ← Line.yes j "call" then
    unless has "hole" do
      Line.only j "call"
      return .call j.compress
    Line.only j "lost call"
    let some to := Line.get j "to" | throw s!"a call that can be missing has no `to`: {j.compress}"
    return .lostCall to (← j.getObjValAs? String "hole")
  if let some g := Line.get j "group" then return .group (← GroupLine.ofJson whole g j)
  if let some why := Line.get j "apart" then
    Line.only j "list apart"
    let .ok names := j.getObjValAs? (Array String) "names" | throw s!"a list apart has no names: {j.compress}"
    return .apart why names.toList
  if has "unless" then
    Line.only j "sentence"
    let s := ((← j.getObjValAs? String "unless").trimAscii).copy
    -- An answer writes it after "none, unless".
    if s == "" || s.contains '\n' then throw s!"a sentence has to be one line of text: {j.compress}"
    let .ok reasons := j.getObjValAs? (Array String) "holes" | throw s!"a sentence has no holes: {j.compress}"
    return .unless s reasons.toList (← Line.yes j "direct") (← Line.yes j "only")
  if let some by_ := Line.get j "resolves" then
    Line.only j "resolver"
    return .resolves by_
  if has "files" then
    Line.only j "list of files"
    return .files (← j.getObjValAs? (Array String) "files").toList
  if has "alone" then
    Line.only j "list of files that run alone"
    let own ← j.getObjValAs? (Array String) "rels"
    if let some r := own.find? (!rels.contains ·) then throw s!"files run alone and stay in `{r}`, which this reader does not have"
    return .alone own.toList (← j.getObjValAs? (Array String) "alone").toList
  if let some p := Line.get j "program" then
    Line.only j "program"
    let own ← j.getObjValAs? (Array String) "rels"
    if let some r := own.find? (!rels.contains ·) then throw s!"the program {p} stays in `{r}`, which this reader does not have"
    return .program p own.toList (← j.getObjValAs? (Array String) "without").toList
  if let some kind := Line.get j "asked" then return .asked (Line.get j "unit") (← Question.ofJson kind j)
  let some unit := Line.get j "unit" | throw s!"a line has no unit: {j.compress}"
  let some rel := Line.get j "rel" | throw s!"a line has no relation: {j.compress}"
  unless rels.contains rel do throw s!"a line has an unknown relation: {j.compress}"
  if let some n := Line.get j "name" then
    Line.only j "name"
    return .name unit rel n (Line.get j "in") (Line.get j "note") (← Line.yes j "registered") <| do
      return ⟨n, ← Line.get j "file", ← (j.getObjValAs? Nat "first").toOption, ← (j.getObjValAs? Nat "last").toOption, ← Line.get j "of"⟩
  if let some why := Line.get j "hole" then
    Line.only j "hole"
    if has "from" && has "from-among" || has "to" && has "among" then
      let (a, b) := if has "from" && has "from-among" then ("from", "from-among") else ("to", "among")
      throw s!"a hole has both `{a}` and `{b}`: {j.compress}"
    let side (one among : String) : Region := match Line.get j one, Line.get j among with | some n, _ => .name n | _, some g => .group (whole g) | _, _ => .any
    return .hole unit ⟨rel, side "from" "from-among", side "to" "among", why⟩
  if ← Line.yes j "read" then
    Line.only j "read"
    return .read unit rel ((Line.get j "reader").getD name)
  let (some a, some b) := (Line.get j "from", Line.get j "to") | throw s!"a link has no end: {j.compress}"
  Line.only j "link"
  return .link unit ⟨rel, a, b, (Line.get j "at").getD ""⟩

end Cli
