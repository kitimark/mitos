module

public import Cli.Found.Basic
public import Cli.Route

public section

/-!
# The links from what a client sends to the routes that can take it

They come from the links `sends` and `serves` of all readers and of `mitos.toml`, so no reader knows another language. `Cli/Route.lean` decides if two operations meet.
-/

namespace Cli
open Mitos Route

/-- The relation of these links, and the unit that has them. -/
def meets := "meets"
def byRoute := "HTTP routes"

/-- The links with an operation. A project can have a million others. -/
def operations (ps : List Part) : List Link := ps.flatMap fun p => p.links.filter fun l => l.rel == "sends" || l.rel == "serves" || l.rel == "forwards"

/-- What each client sends, with its place. -/
def sent (ls : List Link) : List (String × Op × String) :=
  (unique ((ls.filter (·.rel == "sends")).map fun l => (l.dst, l.at_))).filterMap fun (n, at_) => (Op.of? n).map (n, ·, at_)

/-- Each operation that somebody serves: with a function, or by a gateway. -/
def served (ls : List Link) : List (String × Op) :=
  (unique (ls.filterMap fun l => if l.rel == "serves" then some l.dst else if l.rel == "forwards" then some l.src else none)).filterMap fun n => (Op.of? n).map (n, ·)

/-- One link for each place where a client sends, and each route that is not ruled out. With the same name on both sides no link is needed. -/
def meetings (sent : List (String × Op × String)) (served : List (String × Op)) : List Link :=
  sent.flatMap fun (c, o, at_) => (served.filter fun (s, p) => s != c && o.meets p != .no).map fun (s, _) => ⟨meets, c, s, at_⟩

/-- The client and the route of each link where the route takes all that is sent, and no narrower one is there (`Route.clear_narrowest`). -/
def clearRoutes (sent : List (String × Op × String)) (served : List (String × Op)) : Std.HashSet (String × String) :=
  .ofList <| ((unique (sent.map (·.1))).filterMap fun n => (Op.of? n).map (n, ·)).flatMap fun (c, o) =>
    let near := served.filter fun (_, p) => o.meets p != .no
    (near.filter fun (_, p) => o.clear p (near.map (·.2))).map fun (s, _) => (c, s)

/-- Where a meeting can be missing. A hole of `sends` or `serves` that has no end is not here: it is a hole at the operation itself, and each question comes there. One that
ends at an operation, such as `GET /api/{**}`, says what is known of the missing one, so it matters for all that meets it. -/
def unmet (ls : List Link) (holes : List Hole) (sent : List (String × Op × String)) (served : List (String × Op)) : List Hole :=
  let unread (n why : String) (e : End) : Option Hole := if isHttp n && (Op.of? n).isNone then
      some (match e with | .src => { rel := meets, src := .name n, why } | .dst => { rel := meets, dst := .name n, why }) else none
  let odd := ls.flatMap fun l =>
    (if l.rel == "sends" then (unread l.dst s!"{l.at_} sends {l.dst}, and that can be each route" .src).toList else []) ++
    (if l.rel == "serves" then (unread l.dst s!"{l.at_} serves {l.dst}, and that is no route that can be read" .dst).toList else []) ++
    (if l.rel == "forwards" then (unread l.src s!"{l.at_} forwards {l.src}, and that is no route that can be read" .dst).toList else [])
  let clients := (Std.HashMap.ofList (sent.map fun (c, o, _) => (c, o))).toList
  -- A project can have a thousand holes at ten routes.
  let ends := unique (holes.filterMap fun h => match h.rel, h.src, h.dst with
    | "serves", _, .name n | "forwards", .name n, _ => some (n, true)
    | "sends", _, .name n => some (n, false)
    | _, _, _ => none)
  let known (n : Name) : Op → Bool := match Op.of? n with | some o => fun c => c.meets o != .no | none => fun _ => isHttp n
  let sends (n : Name) : Op → Bool := match Op.of? n with | some o => fun s => o.meets s != .no | none => fun _ => isHttp n
  let near : Std.HashMap (Name × Bool) (List Name) := .ofList <| ends.map fun (n, route) =>
    let ok := if route then known n else sends n
    ((n, route), ((if route then clients else served).filter fun (c, o) => c != n && ok o).map (·.1))
  let part := holes.flatMap fun h => match h.rel, h.src, h.dst with
    | "serves", _, .name n | "forwards", .name n, _ => (near.getD (n, true) []).map fun c => ({ rel := meets, src := .name c, dst := .name n, why := h.why } : Hole)
    | "sends", _, .name n => (near.getD (n, false) []).map fun s => { rel := meets, src := .name n, dst := .name s, why := h.why }
    | _, _, _ => []
  unique (odd ++ part)

/-- Two known operations of a client and of a server, and one request that is both. `at_` is a place where the client sends it. -/
def Meeting (ls : List Link) (l : Link) : Prop := ∃ c s : Op, l.src ≠ l.dst ∧ Op.of? l.src = some c ∧ Op.of? l.dst = some s ∧
  (∃ x ∈ ls, x.rel = "sends" ∧ x.dst = l.src ∧ x.at_ = l.at_) ∧ (∃ x ∈ ls, x.rel = "serves" ∧ x.dst = l.dst ∨ x.rel = "forwards" ∧ x.src = l.dst) ∧
  ∃ r, c.takes r = true ∧ s.mayTake r = true

end Cli
