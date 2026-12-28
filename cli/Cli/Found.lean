module

public import Cli.Repo
public import Lean.Data.Json
public import Mitos.Ledger

public section

/-!
# What a reader found, in the terms of the ledger
-/

namespace Cli
open Mitos

/-- The lines of a declaration, in the text with the hash `of` that the compiled file was made from. -/
structure Span where
  name : String
  file : String
  first : Nat
  last : Nat
  of : String

/-- As Lake makes it: line ends do not count. The reader for Lean has the same. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- Some of the names that a reader listed. -/
structure Group where
  /-- The files that they come from, or none for every file. -/
  files : Option (Std.HashSet String) := none
  /-- It has the registered names of these files. -/
  registered : Bool := false
  /-- It has the names that end with one of these words. With neither of the two, it has every name of these files. -/
  words : Option (Std.HashSet String) := none

/-- What a reader printed, in the terms of the ledger. -/
structure Found where
  links : List Link := []
  reports : List Report := []
  /-- The calls that an extension asked for, as the reader printed them. -/
  calls : List Lean.Json := []
  /-- Each name that the reader has read, by a relation that has such names at its `from` end. -/
  names : List (String × String) := []
  spans : List Span := []
  /-- The file that has each name. -/
  homes : Std.HashMap String String := {}
  /-- Names that a source can use without writing them. -/
  registered : Std.HashSet String := {}
  groups : Std.HashMap String Group := {}
  /-- Why it read nothing at all. -/
  failed : Option String := none

/-- The end of a name, as a source writes it. -/
def lastPart (name : String) : String := (((name.splitOn "/").getLastD "").splitOn ".").getLastD ""

/-- A name that nobody listed could be in any group. -/
def Found.inside (f : Found) (group : String) (n : Name) : Bool :=
  let n := n.headD ""
  match f.groups[group]?, f.homes[n]? with
  | some g, some home => g.files.all (·.contains home) &&
      (g.words.isNone && !g.registered || g.registered && f.registered.contains n || g.words.any (·.contains (lastPart n)))
  | _, _ => true

/-- A reader that fails has read nothing, and that opens each answer that needs it. -/
def Found.fail (what name : String) (rels : List String) (why : String) : Found :=
  let why := s!"the {what} {name} failed: {why}"
  { reports := rels.map fun rel => ⟨name, rel, [], .tool, [⟨none, none, why, none⟩]⟩, failed := some why }

private def place (s : String) : Place :=
  match s.splitOn ":" with
  | [f, n] => ⟨f, n.toNat?.getD 0⟩
  | _ => ⟨s, 0⟩

/-- Every line is a link, a hole, a name or "I read this relation". A line that is none of them is an error. -/
def Found.parse (name : String) (rels : List String) (text : String) : Except String Found := do
  let mut links := #[]
  let mut holes : Std.HashMap (String × String) (List Hole) := {}
  let mut read := #[]
  let mut calls := #[]
  let mut names := #[]
  let mut spans := #[]
  let mut homes : Std.HashMap String String := {}
  let mut groups : Std.HashMap String Group := {}
  let mut registered : Std.HashSet String := {}
  for l in lines text do
    let j ← Lean.Json.parse l
    if (j.getObjValAs? Bool "call").toOption == some true then
      calls := calls.push j
      continue
    if let .ok g := j.getObjValAs? String "group" then
      let set (k : String) : Except String (Option (Std.HashSet String)) := match j.getObjVal? k with
        | .ok v => return some (.ofList (← Lean.fromJson? (α := Array String) v).toList)
        | .error _ => return none
      let of := ((j.getObjValAs? String "of").toOption.bind (groups[·]?)).getD {}
      let marked := (j.getObjValAs? Bool "registered").toOption == some true
      groups := groups.insert g ⟨(← set "in").or of.files, marked, ← set "words"⟩
      continue
    let get (k : String) := (j.getObjValAs? String k).toOption
    let some unit := get "unit" | throw s!"a line has no unit: {l}"
    let some rel := get "rel" | throw s!"a line has no relation: {l}"
    unless rels.contains rel do throw s!"a line has an unknown relation: {l}"
    if let some n := get "name" then
      names := names.push (rel, n)
      if let some file := get "in" then homes := homes.insert n file
      if (j.getObjValAs? Bool "registered").toOption == some true then registered := registered.insert n
      if let (some file, some of, .ok first, .ok last) := (get "file", get "of", j.getObjValAs? Nat "first", j.getObjValAs? Nat "last") then
        spans := spans.push ⟨n, file, first, last, of⟩
    else if let some why := get "hole" then
      holes := holes.insert (unit, rel) (⟨(get "from").map ([·]), (get "to").map ([·]), why, get "among"⟩ :: holes.getD (unit, rel) [])
    else if (j.getObjValAs? Bool "read").toOption == some true then read := read.push (unit, rel, (get "reader").getD name)
    else match get "from", get "to" with
      | some a, some b => links := links.push ⟨unit, rel, [a], [b], place ((get "at").getD ""), name⟩
      | _, _ => throw s!"a link has no end: {l}"
  let reports := read.toList.map fun (u, rel, who) => ⟨u, rel, [who], .tool, (holes.getD (u, rel) []).reverse⟩
  for l in links do
    unless read.any fun (u, rel, _) => u == l.unit && rel == l.rel do throw s!"no line says that {l.rel} was read in {l.unit}"
  return { links := links.toList, reports, calls := calls.toList, names := names.toList, spans := spans.toList, homes, registered, groups }

end Cli
