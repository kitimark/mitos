module

public import Cli.Code

public section

/-!
# The answer of `mitos ask`, as text and as JSON
-/

set_option autoImplicit false

namespace Cli
open Mitos

private def many (n : Nat) (one : String) : String := s!"{n} {one}{if n == 1 then "" else "s"}"

/-- The first hop into each state. The search goes breadth first, so these make shortest ways. -/
def Walked.into (w : Walked) : Std.HashMap State Hop :=
  w.answer.hops.foldl (init := ∅) fun m h => if m.contains h.after then m else m.insert h.after h

def way (into : Std.HashMap State Hop) (start s : State) : List Hop := Id.run do
  let mut out := []
  let mut at_ := s
  for _ in [0:into.size + 1] do
    if at_ == start then break
    match into[at_]? with
    | none => break
    | some h => out := h :: out; at_ := h.before
  return out

/-- Reached states without the start, each once, nearest first. -/
def Walked.reached (w : Walked) : List State :=
  let start := w.answer.start
  (w.answer.hops.foldl (init := ((∅ : Std.HashSet State).insert start, #[])) fun (seen, out) h =>
    if seen.contains h.after then (seen, out) else (seen.insert h.after, out.push h.after)).2.toList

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
  let start := w.answer.start
  let into := w.into
  let main := (c.points.filter (·.main)).map (·.name)
  let whole (s : State) : State := match s.vars with | [n] => { s with vars := [code.whole n] } | _ => s
  let own := whole start
  let (shown, rest) := w.reached.partition fun s => main.contains s.point
  let head := if w.answer.complete then s!"COMPLETE, given {", ".intercalate w.given}." else "OPEN: there can be more than this."
  let count (ss : List State) := ", ".intercalate <| (ss.map (·.point)).eraseDups.map fun p => s!"{(ss.filter (·.point == p)).length} {p}"
  let rest := (rest.map whole).eraseDups.filter fun s => s != own && s != start
  let size := s!"{w.start.1} {w.start.2} " ++ (if w.back then "is reached by " else "reaches ") ++
    (if shown.isEmpty && rest.isEmpty then "nothing" else count (shown ++ rest)) ++ "."
  let cut (n : Nat) (xs : List String) := xs.take n ++ if xs.length > n then [s!"  … and {xs.length - n} more (--all)"] else []
  let seen (h : Hop) := s!"{h.after.vars.headD ""}  {h.link.place.text}"
  -- The ways to what is shown have most of their steps in common, so they are printed as one tree.
  let ways := shown.map fun s => (s, way into start s)
  let (near, far) := if limit > 1000 then (shown, []) else nearest (ways.map fun (s, hs) => (s, hs.map (·.after))) 12
  let onWay := (ways.take near.length).flatMap fun (_, hs) => hs.map (·.after)
  let nodes := Std.HashSet.ofList onWay
  let below := onWay.eraseDups.foldl (init := (∅ : Std.HashMap State (List State))) fun m s =>
    match into[s]? with
    | some h => m.insert h.before (m.getD h.before [] ++ [s])
    | none => m
  let next (s : State) := ((w.answer.hops.filter fun h => h.before == s && !nodes.contains h.after).map seen).eraseDups
  let rec tree : Nat → String → State → List String
    | 0, _, _ => []
    | n + 1, pad, s => (below.getD s []).flatMap fun t =>
      let line := (into[t]?).elim (t.vars.headD "") seen
      let after := if main.contains t.point then next t else []
      s!"{pad}{if main.contains t.point then t.point ++ " " else ""}{line}" ::
        after.map (s!"{pad}  => " ++ ·) ++ tree n (pad ++ "  ") t
  -- Those further away are told by the first step to them, because that is where to ask on.
  let first := (ways.drop near.length).filterMap fun (_, hs) => hs.head?
  let gates := first.foldl (init := (∅ : Std.HashMap State Nat)) fun m h => m.insert h.after (m.getD h.after 0 + 1)
  let gates := (((first.map (·.after)).eraseDups.map fun s => (s, gates.getD s 0)).mergeSort fun a b => a.2 ≥ b.2)
  let gates := cut 4 (gates.map fun (s, n) => s!"  {n} through {(into[s]?).elim (s.vars.headD "") seen}")
  let further := if far.isEmpty then [] else s!"Further away, not shown (--all): {count far}. The first steps to them:" :: gates
  let rest := rest.filter (!nodes.contains ·)
  -- Who uses a field of a structure uses the structure.
  let first := w.answer.hops.foldl (init := (∅ : Std.HashMap State Hop)) fun m h =>
    let to := whole h.after
    if (h.before == start || whole h.before == start) && !m.contains to then m.insert to h else m
  let (direct, through) := rest.partition first.contains
  let kinds := (rest.map (·.point)).eraseDups
  let stuck := if w.stuck.isEmpty then [] else
    s!"DEAD END, nothing here {if w.back then "leads to" else "follows"}:" :: cut limit (w.stuck.map fun (p, n) => s!"  ! {p} {n}")
  let kind (s : State) := if kinds.length > 1 then s.point ++ " " else ""
  let all := limit > 1000
  let list := if shown.isEmpty || w.back || all then
      let left := limit - min limit direct.length
      cut limit (direct.map fun s => s!"  {kind s}{s.vars.headD ""}  " ++
        (first[s]?).elim "" fun h => code.use w.start.2 (h.after.vars.headD "") h.link.place) ++
      if through.isEmpty then [] else if left == 0 then [s!"Through them, {through.length} more (--all)."] else
        s!"Through them, {through.length} more:" :: cut left (through.map fun s => s!"  {kind s}{(into[s]?).elim (s.vars.headD "") seen}")
    else []
  let text := match code.text with
    | none => []
    | some [] => [s!"No file that opens the answer has the word `{lastPart w.start.2}` in another place of its text."]
    | some ps => s!"Found as text in files that open the answer. This is not proved:" ::
        cut (min limit 5) (ps.map fun (p, line) => s!"  {p.text}  {line}")
  "\n".intercalate <| head :: cut limit ((if all then w.doubts else alike w.doubts).map ("  ? " ++ ·)) ++ code.head w.start.2 ++ size :: stuck ++
    tree (nodes.size + 1) "  " start ++ further ++ list ++ text

def Walked.json (w : Walked) : Lean.Json :=
  let s (p : String × String) : Lean.Json := .mkObj [("kind", p.1), ("name", p.2)]
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  .mkObj [("complete", w.answer.complete), ("open_because", strs w.doubts), ("given", strs w.given),
    ("start", s w.start), ("back", w.back), ("dead_ends", .arr (w.stuck.map s).toArray),
    ("reached", .arr (w.reached.map (s <| pair ·)).toArray),
    ("hops", .arr (w.answer.hops.map fun h => .mkObj [("from", s (pair h.before)), ("rel", h.link.rel), ("to", s (pair h.after)), ("at", h.link.place.text)]).toArray)]

end Cli
