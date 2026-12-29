module

public import Cli.Apart
public import Cli.Code

public section

/-!
# The answer of `mitos ask`, as text and as JSON
-/

namespace Cli
open Mitos

/-- The last hop of a shortest way to each state. -/
def Walked.into (w : Walked) : Std.HashMap State Hop :=
  w.answer.marks.fold (init := ∅) fun m t k => (k.parent.map fun (s, l) => (⟨s, l, t⟩ : Hop)).elim m (m.insert t)

/-- Reached states without the start, nearest first. -/
def Walked.reached (w : Walked) : List State :=
  (w.answer.nearest.map (·.1)).filter fun s => s != w.start && w.within s.name

/-- The nearest of `shown` whose ways fit into `room` lines, at least one, and the others. -/
private def nearest (ways : List (State × List State)) (room : Nat) : List State × List State := Id.run do
  let mut lines : Std.HashSet State := {}
  let mut near := #[]
  let mut rest := ways
  for (s, steps) in ways do
    lines := lines.insertMany steps
    if lines.size > room && !near.isEmpty then break
    near := near.push s
    rest := rest.tail
  return (near.toList, rest.map (·.1))

def Walked.text (w : Walked) (c : Config) (code : Code) (limit : Nat) : String :=
  let start := w.start
  let into := w.into
  let main := (c.points.filter (·.main)).map (·.name)
  let whole (s : State) : State := { s with name := code.whole s.name }
  let (shown, rest) := w.reached.partition fun s => main.contains s.point
  let head := if w.answer.complete then "COMPLETE" ++ givenText w.given else "OPEN: there can be more than this."
  let count (ss : List State) := ", ".intercalate <| (unique (ss.map (·.point))).map fun p => many (ss.filter (·.point == p)).length p
  -- A part, such as a function after `where`, is used by the one around it.
  let rest := (unique (rest.map whole)).filter (· != start)
  let size := s!"{start.point} {start.name} " ++ (if w.back then "is reached by " else "reaches ") ++
    (if shown.isEmpty && rest.isEmpty then "nothing" else count (shown ++ rest)) ++ (if w.folder == "" then "." else s!" in {w.folder}.")
  let apart := (w.apart shown).toList.map fun (why, ss) => s!"{count ss} of these only through {why}."
  let cut (n : Nat) (xs : List String) := xs.take n ++ if xs.length > n then [s!"  … and {xs.length - n} more (--all)"] else []
  let seen (h : Hop) := s!"{h.after.name}  {h.link.at_}"
  -- The ways to what is shown have most of their steps in common, so they are printed as one tree.
  let ways := shown.map fun s => (s, (w.answer.way s).filterMap (into[·.1]?))
  let (near, far) := if limit > 1000 then (shown, []) else nearest (ways.map fun (s, hs) => (s, hs.map (·.after))) 12
  let onWay := (ways.take near.length).flatMap fun (_, hs) => hs.map (·.after)
  let nodes := Std.HashSet.ofList onWay
  let below := (unique onWay).foldl (init := (∅ : Std.HashMap State (List State))) fun m s =>
    match into[s]? with
    | some h => m.insert h.before (m.getD h.before [] ++ [s])
    | none => m
  let next (s : State) := unique ((w.hops.filter fun h => h.before == s && !nodes.contains h.after).map seen)
  let rec tree : Nat → String → State → List String
    | 0, _, _ => []
    | n + 1, pad, s => (below.getD s []).flatMap fun t =>
      let line := (into[t]?).elim t.name seen
      let after := if main.contains t.point then next t else []
      s!"{pad}{if main.contains t.point then t.point ++ " " else ""}{line}" ::
        after.map (s!"{pad}  => " ++ ·) ++ tree n (pad ++ "  ") t
  -- Those further away are told by the first step to them, because that is where to ask on.
  let first := (ways.drop near.length).filterMap fun (_, hs) => hs.head?
  let gates := first.foldl (init := (∅ : Std.HashMap State Nat)) fun m h => m.insert h.after (m.getD h.after 0 + 1)
  let gates := (((unique (first.map (·.after))).map fun s => (s, gates.getD s 0)).mergeSort fun a b => a.2 ≥ b.2)
  let gates := cut 4 (gates.map fun (s, n) => s!"  {n} through {(into[s]?).elim s.name seen}")
  let further := if far.isEmpty then [] else s!"Further away, not shown (--all): {count far}. The first steps to them:" :: gates
  let rest := rest.filter (!nodes.contains ·)
  -- Who uses a field of a structure uses the structure.
  let first := w.hops.foldl (init := (∅ : Std.HashMap State Hop)) fun m h =>
    let to := whole h.after
    if (h.before == start || whole h.before == start) && !m.contains to then m.insert to h else m
  let (direct, through) := rest.partition first.contains
  let kinds := unique (rest.map (·.point))
  let stuck := if w.stuck.isEmpty then [] else
    s!"DEAD END, nothing here {if w.back then "leads to" else "follows"}:" :: cut limit (w.stuck.map fun s => s!"  ! {s.point} {s.name}")
  let kind (s : State) := if kinds.length > 1 then s.point ++ " " else ""
  let all := limit > 1000
  let list := if shown.isEmpty || w.back || all then
      let left := if all then limit else if direct.length ≥ limit then 0 else max 3 (5 - direct.length)
      -- Each direct use is there. After the first ones it is its name and its line. If there are many, a line of code is only
      -- worth its place if the use is in it.
      let line (h : Hop) := let p := code.place start.name h.after.name h.link.place
        if direct.length > limit && !all && code.spans.contains h.after.name && !(code.line p).any (hasWord (lastPart start.name)) then p.text
        else code.use start.name h.after.name h.link.place
      ((direct.take limit).map fun s => s!"  {kind s}{s.name}  " ++ (first[s]?).elim "" line) ++
      cut 100 (perFile ((direct.drop limit).map fun s => (kind s ++ s.name, (first[s]?).elim ⟨"", 0⟩ fun h => code.place start.name h.after.name h.link.place))) ++
      if through.isEmpty then [] else if left == 0 then [s!"Through them, {through.length} more (--all)."] else
        s!"Through them, {through.length} more:" :: cut left (through.map fun s => s!"  {kind s}{(into[s]?).elim s.name seen}")
    else []
  let text := match code.text with
    | none => []
    | some [] => [s!"No file that opens the answer has the word `{lastPart start.name}` in another place of its text."]
    | some ps => s!"Found as text in files that open the answer. This is not proved:" ::
        cut (min limit 5) (ps.map fun (p, line) => s!"  {p.text}  {line}")
  "\n".intercalate <| head :: w.note.toList ++ cut limit ((if all then w.doubts else alike w.doubts).map ("  ? " ++ ·)) ++ code.head start.name ++ size :: apart ++ stuck ++
    tree (nodes.size + 1) "  " start ++ further ++ list ++ text

def Walked.json (w : Walked) : Lean.Json :=
  let s (s : State) : Lean.Json := .mkObj [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  .mkObj [("complete", w.answer.complete), ("open_because", strs w.doubts), ("given", strs w.given), ("not_followed", strs w.note.toList),
    ("start", s w.start), ("back", w.back),
    ("apart", match w.apart (w.reached.filter (w.main.contains ·.point)) with
      | none => .null
      | some (why, ss) => .mkObj [("through", why), ("names", .arr (ss.map s).toArray)]), ("dead_ends", .arr (w.stuck.map s).toArray),
    ("reached", .arr (w.reached.map s).toArray),
    ("hops", .arr (w.hops.map fun h => .mkObj [("from", s h.before), ("rel", h.link.rel), ("to", s h.after), ("at", h.link.at_)]).toArray)]

end Cli
