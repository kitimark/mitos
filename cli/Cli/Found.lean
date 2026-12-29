module

public import Cli.Found.Basic

public section

/-!
# The lines that a reader prints, as what it found
-/

namespace Cli
open Mitos

/-- The fields of each kind of line. A line with one that its kind does not have could mean two things, and one of them would be lost. -/
private def fields : List (String × List String) := [
  ("call", ["unit", "call", "from", "to", "at", "args", "path", "line"]),
  ("lost call", ["unit", "call", "hole", "to"]),
  ("group", ["unit", "group", "under", "in", "words", "registered", "names", "loosely", "of"]),
  ("name", ["unit", "rel", "name", "in", "note", "registered", "file", "of", "first", "last"]),
  ("hole", ["unit", "rel", "hole", "from", "from-among", "to", "among"]),
  ("read", ["unit", "rel", "read", "reader"]),
  ("link", ["unit", "rel", "from", "to", "at"])]

/-- Every line is a link, a hole, a name, a group or "I read this relation". A line that is none of them is an error.
`readers/README.md` says how each is written. -/
def Found.parse (name : String) (rels : List String) (text : String) : Except String Found := do
  let mut links : Std.HashMap (String × String) (Array Link) := {}
  let mut holes : Std.HashMap (String × String) (Array Hole) := {}
  let mut read := #[]
  let mut calls := #[]
  let mut lostCalls := #[]
  let mut names := #[]
  let mut named := #[]
  let mut spans := #[]
  let mut homes : Std.HashMap String String := {}
  let mut also : Std.HashMap String (List String) := {}
  let mut groups : Std.HashMap String Group := {}
  let mut registered : Std.HashSet String := {}
  let mut notes : Std.HashMap String String := {}
  -- Two readers can use the same word for a group.
  let whole (g : String) := s!"{name}: {g}"
  for l in lines text do
    let j ← Lean.Json.parse l
    let keys := match j with | .obj kvs => kvs.foldr (init := []) fun k _ ks => k :: ks | _ => []
    let only (kind : String) : Except String Unit := do
      if let some k := keys.find? fun k => !((fields.lookup kind).getD []).contains k then throw s!"a line is a {kind} and has `{k}`: {l}"
    let yes (k : String) : Except String Bool := if keys.contains k then j.getObjValAs? Bool k else pure false
    if ← yes "call" then
      let lost := keys.contains "hole"
      only (if lost then "lost call" else "call")
      if lost then
        let .ok to := j.getObjValAs? String "to" | throw s!"a call that can be missing has no `to`: {l}"
        lostCalls := lostCalls.push (to, ← j.getObjValAs? String "hole")
      else calls := calls.push j
      continue
    if let .ok g := j.getObjValAs? String "group" then
      only "group"
      if groups.contains (whole g) then throw s!"the group {g} is described twice"
      let list (k : String) : Except String (Option (List String)) := match j.getObjVal? k with
        | .ok v => return some (← Lean.fromJson? (α := Array String) v).toList
        | .error _ => return none
      let of ← match j.getObjValAs? String "of" with
        | .ok o => match groups[whole o]? with | some o => pure o | none => throw s!"the group {g} is made of {o}, which is not described before it"
        | .error _ => pure {}
      let under ← list "under"
      -- No name starts with one of these and then `.` or `/`, so the hole would open nothing.
      for f in under.getD [] do
        if f == "" || f == "." || f.startsWith "/" || f.startsWith "./" || f.endsWith "/" || f.contains '*' then throw s!"the group {g} is under {repr f}, and a folder is written as in `api/client`. Leave `under` out for every name"
      let loosely ← yes "loosely"
      groups := groups.insert (whole g) {
        under := under.toList ++ of.under, files := ((← list "in").map Std.HashSet.ofList).or of.files
        registered := ← yes "registered", loosely
        names := (← list "names").map .ofList
        words := (← list "words").map fun ws => .ofList (if loosely then ws.map spelling else ws) }
      continue
    let get (k : String) := (j.getObjValAs? String k).toOption
    let some unit := get "unit" | throw s!"a line has no unit: {l}"
    let some rel := get "rel" | throw s!"a line has no relation: {l}"
    unless rels.contains rel do throw s!"a line has an unknown relation: {l}"
    if let some n := get "name" then
      only "name"
      names := names.push (rel, n)
      named := named.push unit
      if let some file := get "in" then match homes[n]? with
        | none => homes := homes.insert n file
        | some other => unless other == file || (also.getD n []).contains file do also := also.insert n (file :: also.getD n [])
      if let some note := get "note" then notes := notes.insert n note
      if ← yes "registered" then registered := registered.insert n
      if let (some file, some of, .ok first, .ok last) := (get "file", get "of", j.getObjValAs? Nat "first", j.getObjValAs? Nat "last") then
        spans := spans.push ⟨n, file, first, last, of⟩
    else if let some why := get "hole" then
      only "hole"
      for (a, b) in [("from", "from-among"), ("to", "among")] do
        if keys.contains a && keys.contains b then throw s!"a hole has both `{a}` and `{b}`: {l}"
      let side (one among : String) : Region := match get one, get among with | some n, _ => .name n | _, some g => .group (whole g) | _, _ => .any
      holes := holes.alter (unit, rel) fun hs => some ((hs.getD #[]).push ⟨rel, side "from" "from-among", side "to" "among", why⟩)
    else if ← yes "read" then
      only "read"
      read := read.push (unit, rel, (get "reader").getD name)
    else match get "from", get "to" with
      | some a, some b =>
        only "link"
        links := links.alter (unit, rel) fun ls => some ((ls.getD #[]).push ⟨rel, a, b, (get "at").getD ""⟩)
      | _, _ => throw s!"a link has no end: {l}"
  for k in links.keys ++ holes.keys do
    unless read.any fun (u, rel, _) => (u, rel) == k do throw s!"no line says that {k.2} was read in {k.1}"
  let whos := (read.toList.map fun (u, _, who) => (u, who)).eraseDups
  let parts := whos.map fun (unit, who) =>
    let rs := ((read.toList.filter fun (u, _, w) => u == unit && w == who).map (·.2.1)).eraseDups
    { unit, who := [who], read := rs, links := rs.flatMap fun r => (links.getD (unit, r) #[]).toList
      holes := rs.flatMap fun r => (holes.getD (unit, r) #[]).toList : Part }
  -- Where a reader lists a name and says of no relation that it read it, nothing was read.
  let unread := (named.toList.eraseDups.filter fun u => !whos.any (·.1 == u)).map fun u => ({ unit := u, read := [] } : Part)
  return { parts := parts ++ unread, calls := calls.toList, lostCalls := lostCalls.toList, names := names.toList, spans := spans.toList, homes, also, notes, registered, groups }

end Cli
