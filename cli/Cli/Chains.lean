module

public import Cli.Ask
meta import Cli.RuleBook

public section

/-!
# The calls over HTTP that a person looks for first

An answer that goes over HTTP can have a thousand names, and one of them is the page that calls this route. Here are the calls whose path is that of the route (`Route.Op.same`): who
sends it, where, the operation, and who serves it. The answer has them before all others. They are in the lists below too, so nothing is only here, and no doubt is taken away.
-/

namespace Cli
open Mitos

/-- One who calls, and where. -/
structure Caller where
  name : Name
  at_ : String
  grade : Book.Grade
  /-- Whether this is in a test. Of those there is only a count. -/
  test : Bool := false
  deriving DecidableEq, Hashable

/-- A request in the code and the route with the same path. -/
structure Chain where
  sender : Name
  at_ : String
  client : Name
  route : Name
  handlers : List Name
  /-- How sure the way between the sender and the start is. -/
  grade : Book.Grade := .written
  /-- Who calls the sender on this walk, and who calls those of them that are only on the way. -/
  callers : List Caller := []
  through : List Caller := []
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

/-- A name like `queries.clusterQueries.list` or `Api.get` is not what a person calls a page, and a component has a capital letter. So who calls it is told too. -/
def onTheWay (n : Name) : Bool := (((n.splitOn "(").headD "").splitOn ".").getLast?.any fun s => s.front.isLower

/-- Who calls these, as far as the walk has been there: the surest first, and tests last. Left out is a function inside one that is there or is asked for, and a field or a parameter,
which calls nothing. The lists below have them. -/
def Walked.callers (w : Walked) (into : Std.HashMap Name (List Hop)) (test : Link → Bool) (names : List Name) (but : List Name) : List Caller :=
  let found := (names.flatMap (into.getD · [])).filterMap fun h =>
    let s := if w.back then h.after else h.before
    if Cli.overHttp s.name || s.point != "code" || s.name.contains '@' || s.name.contains '(' || names.any (fun n => s.name.startsWith (n ++ ".func")) || but.contains s.name || names.contains s.name then none else some ((test h.link, (w.grade h.link).rank), ({ name := s.name, at_ := h.link.at_, grade := w.grade h.link, test := test h.link } : Caller))
  let found := (found.mergeSort fun a b => a.1.1 == b.1.1 && a.1.2 ≤ b.1.2 || !a.1.1 && b.1.1).map (·.2)
  let inner (c : Caller) := found.any fun d => d.at_ == c.at_ && c.name.startsWith (d.name ++ ".func")
  let first := found.foldl (init := (∅ : Std.HashMap Name Caller)) fun m c => m.insertIfNew c.name c
  (unique (found.map (·.name))).filterMap (first[·]?) |>.filter (!inner ·)

/-- The steps of the walk by the one that is nearer to the route. The other end is who calls it. -/
def Walked.callsOf (a : Walked) : Std.HashMap Name (List Hop) :=
  (a.hops.foldl (init := (∅ : Std.HashMap Name (List Hop))) fun m h => let n := (if a.back then h.before else h.after).name; m.insert n (h :: m.getD n [])).map fun _ hs => hs.reverse

/-- The links from the callers of these, and from theirs. -/
def Walked.callLinks (a : Walked) (cs : List Chain) : List Link :=
  let into := a.callsOf
  let one := (unique (cs.map (·.sender))).flatMap (into.getD · [])
  let two := (unique (one.map fun h => (if a.back then h.after else h.before).name)).flatMap (into.getD · [])
  unique ((one ++ two).map (·.link))

/-- The chains of this walk, the nearest first, and those in tests last. `near` is the walk that says how sure the way to a sender is: the one without HTTP. -/
def Wired.chains (w : Wired) (a near : Walked) : List Chain :=
  let steps := Std.HashMap.ofList (a.answer.nearest.map fun (s, d) => (s.name, d)).reverse
  let sends := unique ((a.hops.map (·.link)).filter fun l => l.rel == "sends" && overHttp l.dst)
  -- What a function hands on to its parameter is at the caller too.
  let sends := sends.filter fun l => !l.src.contains '(' || !sends.any fun k => k.at_ == l.at_ && !k.src.contains '('
  let served (ls : List Link) := unique (ls.filterMap fun l => if l.rel == "serves" then some l.dst else if l.rel == "forwards" then some l.src else none)
  let routes := served w.overWire
  -- Backward the walk also comes to clients whose name is that of another route. Only a route that it came from leads to the start.
  let from_ := Std.HashSet.ofList (a.start.name :: served (a.hops.map (·.link)))
  let here := routes.filter fun r => if a.back then from_.contains r else steps.contains r
  let test (l : Link) := w.inTest l.src || [".test.", ".spec.", "_test.", "__tests__/"].any fun x => (l.place.path.splitOn x).length > 1
  let far (l : Link) := (if test l then 1000000 else 0) + steps.getD l.src 1000000
  let into := a.callsOf
  (calls (sends.mergeSort fun k l => far k ≤ far l) here routes).map fun (l, r) =>
    let callers := if l.src == a.start.name || test l then [] else a.callers into test [l.src] []
    let through := (callers.filter fun c => onTheWay c.name && c.name != a.start.name).map (·.name)
    { sender := l.src, at_ := l.at_, client := l.dst, route := r, handlers := w.servers r, grade := if near.start.name == l.src then .written else (near.best ⟨"code", l.src⟩).1, callers, through := a.callers into test through (l.src :: callers.map (·.name)) }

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

/-- How many of these have room in one line, and at least one. -/
def inLine (most room : Nat) (xs : List String) : Nat :=
  max 1 ((List.range (min most xs.length + 1)).foldl (fun k n => if ((xs.take n).map (·.length + 2)).sum ≤ room then n else k) 0)

/-- At most five of them that have room in a line, and how many more. Of those in tests there is a count. -/
def callersLine (all : Bool) (head : String) (cs : List Caller) : List String :=
  let (tests, cs) := if all then ([], cs) else cs.partition (·.test)
  let tests := if tests.isEmpty then [] else [s!"{tests.length} in tests"]
  let cs := cs.map fun c => s!"{(c.name.splitOn "/").getLastD ""}  {c.at_}{if c.grade == .written then "" else s!" [{c.grade.word}]"}"
  let most := if all then inLine cs.length 1900 cs else inLine 5 550 cs
  let more := (if cs.length > most then [s!"{cs.length - most} more"] else []) ++ tests
  if cs.isEmpty && tests.isEmpty then [] else [s!"      {head} " ++ " and ".intercalate ((if cs.isEmpty then [] else [", ".intercalate (cs.take most)]) ++ more)]

#guard inLine 5 10 ["abc", "abc", "abc"] == 2 && inLine 1 10 ["abc", "abc"] == 1 && inLine 5 1 ["abc"] == 1

/-- The line of a row, and backward who calls it. Who starts at a page knows the page. -/
def rowLines (all back : Bool) (cs : List Chain) : List String :=
  ("  " ++ rowLine all cs) :: if back then callersLine all "called by" (unique (cs.flatMap (·.callers))) ++ callersLine all "and these by" (unique (cs.flatMap (·.through))) else []

/-- The first lines of an answer that has some. Forward the question is what is called, so an operation has one line, and there are only those that the code surely comes to, and a count of
the others. If there is no sure one, the nearest of the others are there. Backward it is who calls, so a sender has one for each. -/
def chainLines (cs : List Chain) (all back : Bool) (near : Bool := true) : List String :=
  if cs.isEmpty then [] else
    let rows := rowsBy (fun c => (if back then c.sender else "", c.route)) cs
    let (sure, rest) := if back then (rows, []) else rows.partition (·.any (·.grade == .written))
    let less := "only through an interface, a stored function or another request"
    let cut (most : Nat) (rows : List (List Chain)) :=
      let most := if all then rows.length else most
      (rows.take most).flatMap (rowLines all back) ++ if rows.length > most then [s!"  … and {rows.length - most} more (--all)"] else []
    let first := if sure.isEmpty then rest else sure
    s!"same path: {many first.length "call"} that {if first.length == 1 then "writes" else "write"} the path of a route{if sure.isEmpty then s!", reached {less}" else ""}. Not certain: it can be another server, a prefix can change the path, a router can take another route first, or a step to the call only fits." ::
      (if back || sure.isEmpty then cut (chainsShown near) first else cut 25 sure) ++
      if sure.isEmpty || rest.isEmpty then [] else s!"  and {rest.length} more, reached {less}{if all then ":" else " (--json, or ask about the object that the code names)"}" :: if all then cut 0 rest else []

def Chain.json (c : Chain) : Lean.Json :=
  .mkObj [("sender", c.sender), ("at", c.at_), ("client", c.client), ("route", c.route), ("handlers", .arr (c.handlers.map Lean.Json.str).toArray), ("grade", c.grade.word),
    ("callers", .arr ((c.callers ++ c.through).map fun k => .mkObj [("name", k.name), ("at", k.at_), ("grade", k.grade.word)]).toArray)]

end Cli
