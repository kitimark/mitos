module

public import Cli.Ask

public section

/-!
# The calls over HTTP that a person looks for first

An answer that goes over HTTP can have a thousand names, and one of them is the page that calls this route. Here are the calls whose path is that of the route (`Route.Op.same`): who
sends it, where, the operation, and who serves it. The answer has them before all others. They are in the lists below too, so nothing is only here, and no doubt is taken away.
-/

namespace Cli
open Mitos

/-- A request in the code and the route with the same path. -/
structure Chain where
  sender : Name
  at_ : String
  client : Name
  route : Name
  handlers : List Name
  deriving DecidableEq

/-- The requests of these links, each with every one of these routes that it writes (`Route.Op.likely`). -/
def calls (sends : List Link) (here all : List Name) : List (Link × Name) :=
  let read := fun (n : Name) => (Route.Op.of? n).map (n, ·)
  let (here, all) := (here.filterMap read, (all.filterMap read).map (·.2))
  sends.flatMap fun l => match Route.Op.of? l.dst with
    | none => []
    | some c => (here.filter fun (_, s) => c.likely s all).map fun (r, _) => (l, r)

/-- **Each of them is a request that this route takes**, and no other route with its path is narrower. -/
theorem mem_calls {sends : List Link} {here all : List Name} {l : Link} {r : Name} (h : (l, r) ∈ calls sends here all) :
    l ∈ sends ∧ r ∈ here ∧ ∃ c s, Route.Op.of? l.dst = some c ∧ Route.Op.of? r = some s ∧ c.likely s ((all.filterMap fun n => (Route.Op.of? n).map (n, ·)).map (·.2)) = true := by
  simp only [calls, List.mem_flatMap] at h
  obtain ⟨k, hk, h⟩ := h
  split at h
  · cases h
  · next c hc =>
    simp only [List.mem_map, List.mem_filter, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, s, ⟨⟨n, hn, _, hs, rfl, rfl⟩, hl⟩, rfl, rfl⟩ := h
    exact ⟨hk, hn, c, _, hc, hs, hl⟩

/-- Who serves a route: with a function, or through a gateway with a method of gRPC. A server of gRPC names the method of a generated interface and each function that stands around it. So
the methods that fit the interface come first, and then all others. -/
def Wired.servers (w : Wired) (route : Name) : List Name :=
  let by_ (op : Name) := (w.graph.idx.look ("serves", .dst, op)).map (·.src)
  let through := (w.graph.idx.look ("forwards", .src, route)).flatMap fun l =>
    let own := (by_ l.dst).filter (lastPart · == lastPart l.dst)
    let real := (own.flatMap fun h => (w.graph.idx.look ("can-be", .src, h)).map (·.dst)).filter fun h => (h.splitOn ".Unimplemented").length == 1
    match real ++ own ++ by_ l.dst with | [] => [l.dst] | hs => hs
  unique (by_ route ++ through)

/-- The chains of this walk, the nearest first, and those in tests last. -/
def Wired.chains (w : Wired) (a : Walked) : List Chain :=
  let steps := Std.HashMap.ofList (a.answer.nearest.map fun (s, d) => (s.name, d)).reverse
  let sends := unique ((a.hops.map (·.link)).filter fun l => l.rel == "sends" && overHttp l.dst)
  -- What a function hands on to its parameter is at the caller too.
  let sends := sends.filter fun l => !l.src.contains '(' || !sends.any fun k => k.at_ == l.at_ && !k.src.contains '('
  let served (ls : List Link) := unique (ls.filterMap fun l => if l.rel == "serves" then some l.dst else if l.rel == "forwards" then some l.src else none)
  let routes := served w.overWire
  -- Backward the walk also comes to clients whose name is that of another route. Only a route that it came from leads to the start.
  let from_ := Std.HashSet.ofList (a.start.name :: served (a.hops.map (·.link)))
  let here := routes.filter fun r => if a.back then from_.contains r else steps.contains r
  let test (l : Link) := w.inTest l.src || [".test.", ".spec.", "_test."].any fun x => (l.place.path.splitOn x).length > 1
  let far (l : Link) := (if test l then 1000000 else 0) + steps.getD l.src 1000000
  (calls (sends.mergeSort fun k l => far k ≤ far l) here routes).map fun (l, r) => { sender := l.src, at_ := l.at_, client := l.dst, route := r, handlers := w.servers r }

/-- So many of them have a line. Far behind a route there can be hundreds, and then the first ones only show where to ask on. -/
def chainsShown (near : Bool) : Nat := if near then 10 else 3

/-- For people: the end of the name is enough to ask on, and the place has the file. A client says more than its route only if it writes a value where the route has `{}`. -/
def Chain.line (c : Chain) : String :=
  let sent := c.client.replace " /{prefix}/" " /"
  let to := match c.handlers with
    | [] => "nobody that was read"
    | h :: hs => if hs.length ≤ 3 then ", ".intercalate (h :: hs) else s!"{h} and {hs.length} more"
  s!"{(c.sender.splitOn "/").getLastD ""}  {c.at_}  {if sent == c.route || (sent.splitOn " ").getLastD "" == (c.route.splitOn " ").getLastD "" then "" else sent ++ " = "}{c.route} => {to}"

#guard ({ sender := "web/a.page", at_ := "web/a.ts:3", client := "GET /{prefix}/b/{}", route := "GET /b/{}", handlers := ["x.b"] } : Chain).line == "a.page  web/a.ts:3  GET /b/{} => x.b"
#guard ({ sender := "a.page", at_ := "a.ts:3", client := "GET /b/5", route := "* /b/{}", handlers := [] } : Chain).line == "a.page  a.ts:3  GET /b/5 = * /b/{} => nobody that was read"
#guard let to (hs : List Name) := (({ sender := "p", at_ := "a:1", client := "GET /b", route := "GET /b", handlers := hs } : Chain).line.splitOn "=> ").getLastD ""
  to ["x", "y", "z", "u"] == "x, y, z, u" && to ["x", "y", "z", "u", "v"] == "x and 4 more"

/-- These by what they have in common, in the order of the first of each. -/
def rowsBy (key : Chain → String × String) (xs : List Chain) : List (List Chain) := (unique (xs.map key)).map fun k => xs.filter (key · == k)

/-- **None is lost by that.** -/
theorem mem_rowsBy {key : Chain → String × String} {xs : List Chain} {x : Chain} : (∃ g ∈ rowsBy key xs, x ∈ g) ↔ x ∈ xs := by
  simp only [rowsBy, List.mem_map, mem_unique]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, h⟩
    exact (List.mem_filter.1 h).1
  · intro h
    exact ⟨_, ⟨key x, ⟨x, h, rfl⟩, rfl⟩, List.mem_filter.2 ⟨h, by simp⟩⟩

/-- One line for a call and those that write the same: the first with all of it, and of the others the sender and the place. -/
def rowLine (all : Bool) : List Chain → String
  | [] => ""
  | c :: cs =>
    let who (c : Chain) := s!"{(c.sender.splitOn "/").getLastD ""}  {c.at_}"
    let others := (unique (cs.map who)).filter (· != who c)
    let most := if all then others.length else 3
    c.line ++ if others.isEmpty then "" else s!"  (also {", ".intercalate (others.take most)}{if others.length > most then s!" and {others.length - most} more" else ""})"

/-- The first lines of an answer that has some. Forward the question is what is called, so an operation has one line. Backward it is who calls, so a sender has one for each. -/
def chainLines (cs : List Chain) (all back : Bool) (near : Bool := true) : List String :=
  if cs.isEmpty then [] else
    let rows := rowsBy (fun c => (if back then c.sender else "", c.route)) cs
    s!"same path: {many rows.length "call"} that {if rows.length == 1 then "writes" else "write"} the path of a route. Not certain: it can be another server, a prefix can change the path, a router can take another route first, or a step to the call only fits." ::
      cutTo (if all then rows.length else chainsShown near) (rows.map ("  " ++ rowLine all ·))

def Chain.json (c : Chain) : Lean.Json :=
  .mkObj [("sender", c.sender), ("at", c.at_), ("client", c.client), ("route", c.route), ("handlers", .arr (c.handlers.map Lean.Json.str).toArray)]

end Cli
