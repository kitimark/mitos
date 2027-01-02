module

public import Cli.Found.Basic
public import Cli.Names
public import Cli.Proofs.Unique
meta import Cli.Found.Basic
meta import Cli.Names

public section

/-!
# The names that are nearest to one that is not there

A name in a question is often a little wrong: another case, a letter less, or the type of a sibling in front. Then three names say more than "nothing is named so".
-/

namespace Cli

/-- How many letters have to go in, go out or change to make one text of the other. -/
def edits (a b : List Char) : Nat :=
  let first := List.range (b.length + 1)
  let last := a.foldl (init := first) fun row x =>
    let left := row.headD 0 + 1
    ((b.zip (row.zip (row.drop 1))).foldl (init := (left, #[left])) fun (before, out) (y, corner, up) =>
      let n := min (min before up + 1) (if x == y then corner else corner + 1)
      (n, out.push n)).2.toList
  last.getLastD 0

#guard edits "range".toList "rang".toList == 1 && edits "".toList "abc".toList == 3 && edits "kitten".toList "sitting".toList == 3 && edits "a".toList "a".toList == 0

/-- The last `n` parts of a name. -/
private def tail (n : Nat) (name : String) : String := ".".intercalate (((name.replace "/" ".").splitOn ".").reverse.take n).reverse

/-- How far a name is from the one that was asked for, if it is near at all. Case does not count. Another type or package in front counts as two letters. -/
def far? (asked name : String) : Option Nat :=
  let low (s : String) := s.toLower.toList
  let parts := (asked.replace "/" ".").splitOn "."
  let near (a b : List Char) (more : Nat) : Option Nat :=
    let most := a.length / 3
    -- The lengths alone say this much, and most names end here.
    if a.length > b.length + most || b.length > a.length + most then none else let n := edits a b; if n ≤ most then some (n + more) else none
  let word := near (low (lastPart asked)) (low (lastPart name)) (if parts.length > 1 then 2 else 0)
  let whole := if parts.length > 1 then near (low (tail parts.length asked)) (low (tail parts.length name)) 0 else none
  match word, whole with
  | some a, some b => some (min a b)
  | a, b => a <|> b

/-- At most `most` of these names, the nearest first. -/
def nearestNames (most : Nat) (asked : String) (names : List (String × String)) : List (String × String) :=
  let near := (unique names).filterMap fun (k, n) => (far? asked n).map fun d => (d, k, n)
  ((near.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && (a.2.2.length < b.2.2.length || a.2.2.length == b.2.2.length && a.2.2 ≤ b.2.2)).take most).map (·.2)

/-- It says only names that are there, and not more than it was asked for. -/
theorem nearestNames_mem {most : Nat} {asked : String} {names : List (String × String)} {x : String × String} (h : x ∈ nearestNames most asked names) : x ∈ names := by
  simp only [nearestNames, List.mem_map] at h
  obtain ⟨y, hy, rfl⟩ := h
  have := List.mem_mergeSort.1 (List.mem_of_mem_take hy)
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at this
  obtain ⟨⟨k, n⟩, hz, d, -, rfl⟩ := this
  exact mem_unique.1 hz

/-- There are never more than were asked for. -/
theorem nearestNames_length {most : Nat} {asked : String} {names : List (String × String)} : (nearestNames most asked names).length ≤ most := by
  simp [nearestNames, List.length_take]; omega

/-- Whether a name has all parts that were asked for, in their order and with the same end, and more in between: `Ir.Only.Net.take` for `Ir.Net.take`. -/
def fuller (asked name : String) : Bool :=
  let parts (s : String) := (s.replace "/" ".").splitOn "."
  asked != name && (parts asked).length > 1 && (parts asked).getLast? == (parts name).getLast? && (parts asked).isSublist (parts name)

#guard fuller "Ir.Net.take" "Ir.Only.Net.take" && fuller "Ir.ext" "Ir.Only.ext" && !fuller "Ir.ext" "Ir.text" && !fuller "Net.Ir.take" "Ir.Only.Net.take" && !fuller "take" "Net.take" && !fuller "Ir.Only" "Ir.Only.take"

/-- The names that are right in what was asked for: the methods of a type, or what a package has. -/
def inside (asked : String) (names : List (String × String)) : List (String × String) :=
  (unique names).filter fun (_, n) => match n.splitOn "." with
    | [] | [_] => false
    | ps => Cli.names asked (".".intercalate ps.dropLast)

/-- Only names that are there. -/
theorem inside_mem {asked : String} {names : List (String × String)} {x : String × String} (h : x ∈ inside asked names) : x ∈ names :=
  mem_unique.1 (List.mem_filter.1 h).1

private meta def some_ := [("code", "a/s.Server.Range"), ("code", "a/s.Server.Get"), ("code", "b.KV.Range"), ("code", "b.Zoo")]
#guard (nearestNames 3 "Server.Rnge" some_).map (·.2) == ["a/s.Server.Range", "b.KV.Range", "a/s.Server.Get"]
#guard (nearestNames 1 "server.get" some_).map (·.2) == ["a/s.Server.Get"] && nearestNames 3 "Unrelated" some_ == []

#guard (inside "Server" some_).map (·.2) == ["a/s.Server.Range", "a/s.Server.Get"] && (inside "b" some_).map (·.2) == ["b.Zoo"] && inside "erver" some_ == []

end Cli
