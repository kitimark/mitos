module

public import Cli.Config
public import Cli.Extension
public import Mitos.Views
public import Std.Data.HashSet
meta import Cli.Repo

public section

/-!
# What a walk goes over: the wiring of a project and what its readers found
-/

namespace Cli
open Mitos

structure Wired where
  config : Config
  graph : Graph
  /-- Each kind of thing with each name that some link gives it. -/
  spots : List (String × String)
  /-- Where each name is written, for the readers that say so. -/
  spans : List Span
  /-- Why a reader or an extension read nothing at all. -/
  failed : List String
  /-- What the readers of code found. -/
  read : List Found
  /-- The files of the repository. -/
  files : List String

/-- The unit of the links that a person wrote. -/
private def byHand := "mitos.toml"

/-- The kinds of thing at one end of a relation. -/
private def kindsAt (wires : List Wire) (rel : String) (e : End) : List String :=
  (wires.filter (·.rel == rel)).map fun w => if (e == .src) == w.back then w.target else w.source

/-- Look up both ends of a link that no reader of code found. A kind of thing that nobody lists cannot be checked. -/
private def slip (wires : List Wire) (listed : Std.HashSet String) (known : Std.HashSet (String × String))
    (row : Link → Place) (l : Link) : Option Hole :=
  let lost (e : End) := (kindsAt wires l.rel e).filter fun k => listed.contains k && !known.contains (k, l.near e)
  let named := [End.src, .dst].filterMap fun e => (lost e).head?.map fun k => s!"names {k} {l.near e}, which is not there"
  l.slip (fun e _ => (lost e).isEmpty) s!"{(row l).text} {" and ".intercalate named}"

/-- The readers that the wiring needs and the links of the file, as one ledger. -/
def wired (root : String) (use : List String) : IO Wired := do
  let file := s!"{root}/mitos.toml"
  let text ← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""
  let c ← Config.load "mitos.toml" text use
  if c.wires.isEmpty then
    throw (.userError "nothing says how this project is wired. Write `use = [\"grpc\"]` or a [[wire]] in mitos.toml, or add --use grpc")
  let onDisk ← files root
  let rels := (c.wires.map (·.rel)).eraseDups
  let tree ← treeOf root
  let own ← c.extensions.mapM fun d => do
    let w ← extension root tree d
    for r in w.rels do
      unless rels.contains r do throw (.userError s!"the extension {w.name} reports `{r}`, which no wire follows")
    pure w
  let calls := (own.flatMap (·.calls)).eraseDups
  let mut found : List Found := []
  for name in c.readers do
    let some r := readers.find? (·.name == name) | throw (.userError s!"no reader is named {name}")
    if onDisk.any (named r) then found := (← r.read root tree onDisk calls) :: found
  let units := ((found.flatMap (·.parts)).map (·.unit)).eraseDups
  let given := found.flatMap (·.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  -- An extension reads the whole repository, so it speaks for each unit. In its own unit, a relation that it
  -- does not report is only missing if it reads code that nobody else reads.
  let about (w : Wants) (f : Found) : List Part :=
    let who := (f.parts.flatMap (·.who)).eraseDups
    let has (u r : String) := found.any fun g => g.parts.any fun p => p.unit == u && p.read.contains r
    units.map (fun u => { unit := u, who, read := w.rels.filter (!has u ·) }) ++
      if w.newCode then [] else [{ unit := w.name, read := rels.filter (!w.rels.contains ·) }]
  let filled := wrote.flatMap fun (w, f) => about w f
  -- A reader knows one language. What it read has no links of another one.
  let foreign := c.readers.flatMap fun a => (readers.filter (·.name == a)).flatMap fun r => r.rels
  let apart := found.flatMap fun f =>
    let has := (f.parts.flatMap (·.read)).eraseDups
    (f.parts.map (·.unit)).eraseDups.map fun u => ({ unit := u, read := foreign.filter (!has.contains ·) } : Part)
  -- The names that readers of code know. What they lead to themselves is there, also outside of the repository.
  let kinds := c.wires.foldl (init := (∅ : Std.HashMap String (List String × List String))) fun m w =>
    m.insert w.rel (kindsAt c.wires w.rel .src, kindsAt c.wires w.rel .dst)
  let read := found
  let listed := read.foldl (init := (∅ : Std.HashSet String)) fun s f =>
    f.names.foldl (fun s (rel, _) => s.insertMany (kinds.getD rel ([], [])).1) s
  let known := read.foldl (init := (∅ : Std.HashSet (String × String))) fun s f =>
    let s := f.names.foldl (fun s (rel, n) => (kinds.getD rel ([], [])).1.foldl (fun s k => s.insert (k, n)) s) s
    f.links.foldl (fun s l => let (a, b) := kinds.getD l.rel ([], [])
      b.foldl (fun s k => s.insert (k, l.dst)) (a.foldl (fun s k => s.insert (k, l.src)) s)) s
  let slipOf := slip c.wires listed known
  -- An extension speaks about the calls that it was given, also if it is proved. It cannot know of one that is missing.
  -- Which ends a link of that call has is the extension's to say, so the hole has none: `b.Subscribe("t", f)` starts at f.
  let unseen (w : Wants) : List String := if w.calls.isEmpty then [] else
    read.filterMap (·.failed) ++ (read.flatMap (·.lostCalls)).filterMap fun (to, why) => if w.calls.contains to then some why else none
  let extended := wrote.map fun (w, f) =>
    let whys := unique (unseen w)
    { f with parts := f.parts.map fun p => { p with
      holes := p.holes ++ p.links.filterMap (slipOf (·.place)) ++ p.read.flatMap fun rel => whys.map fun why => { rel, why } } }
  found := found ++ extended
  let units := ((found.flatMap (·.parts)).map (·.unit)).eraseDups
  let hand := c.links.map fun l => (⟨l.rel, l.src, l.dst, l.place.getD l.row.text⟩ : Link)
  -- A question can also start at a name that is not there. Nobody knows what it leads to.
  let lost := (hand ++ wrote.flatMap (·.2.links)).flatMap fun l => [End.src, .dst].flatMap fun e =>
    ((kindsAt c.wires l.rel e).map (·, l.near e)).filter fun x => listed.contains x.1 && !known.contains x
  let lostHoles := (unique lost).flatMap fun (k, n) => (c.wires.filter (·.source == k)).map fun w =>
    let why := s!"no {k} is named {n}"
    (if w.back then { rel := w.rel, dst := .name n, why } else { rel := w.rel, src := .name n, why } : Hole)
  let slips := (c.links.zip hand).filterMap fun (l, h) => slipOf (fun _ => l.row) h
  -- The file speaks for its own links. For a relation that is complete, it speaks for every unit.
  let (used, silent) := rels.partition fun r => c.complete.contains r || c.links.any (·.rel == r)
  let mine : List Part := [{ unit := byHand, who := ["mitos.toml"], read := used, links := hand, holes := slips ++ lostHoles },
    { unit := byHand, read := silent }]
  let reads := found.foldl (init := (∅ : Std.HashSet (String × String))) fun s f => f.parts.foldl (fun s p => s.insertMany (p.read.map (p.unit, ·))) s
  let vouched := units.map fun u => ({ unit := u, who := ["mitos.toml"], read := c.complete.filter fun r => !reads.contains (u, r) } : Part)
  let parts := found.flatMap (·.parts) ++ filled ++ apart ++ vouched ++ mine
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst)
    [(w.source, a), (w.target, b)]
  let byRel := c.wires.foldl (init := (∅ : Std.HashMap String (List Wire))) fun m w => m.insert w.rel (w :: m.getD w.rel [])
  -- What a reader listed is there, also if no link leads to it or from it.
  let spots := parts.foldl (init := known) fun s p => p.links.foldl (init := s) fun s l =>
    (byRel.getD l.rel []).foldl (fun s w => (ends l w).foldl (·.insert ·) s) s
  return { config := c, graph := .of { units := units ++ [byHand], parts, inGroup := fun g n => read.all (·.inside g n) }
           spans := read.flatMap (·.spans)
           failed := found.filterMap (·.failed), read, files := onDisk
           spots := spots.toList.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2 }

/-- A name is given whole, from any `.` or `/` in it, or as a pattern with `*`. -/
def names (asked name : String) : Bool :=
  if asked.contains '*' then globMatch asked name || globMatch ("**/" ++ asked) name
  else name == asked || name.endsWith ("." ++ asked) || name.endsWith ("/" ++ asked)

#guard names "Server.Get" "server/app.Server.Get"
#guard !names "Server.Get" "server/app.BigServer.Get"
#guard names "app.v1.*/Get" "app.v1.Apps/Get"

/-- `operation:x` asks for one kind of thing. An exact name wins over the ends of longer ones. -/
def Wired.find (w : Wired) (asked : String) : List State :=
  let kinds := w.config.wires.flatMap fun x => [x.source, x.target]
  let (kind, asked) := match asked.splitOn ":" with
    | k :: rest => if rest != [] && kinds.contains k then (some k, ":".intercalate rest) else (none, asked)
    | [] => (none, asked)
  let ok := w.spots.filter fun (p, n) => kind.all (· == p) && names asked n
  let exact := ok.filter (·.2 == asked)
  (if exact.isEmpty then ok else exact).map fun (p, n) => ⟨p, n⟩

/-- One step of a walk. -/
structure Hop where
  before : State
  link : Link
  after : State

structure Walked where
  start : State
  back : Bool
  {graph : Graph}
  {query : Query}
  answer : Answer graph query [start]
  hops : List Hop
  doubts : List String
  given : List String
  /-- Points that had to lead on and do not. -/
  stuck : List State
  /-- An answer can show only what is in one folder. It is complete only if all of the walk is, because a way can leave the
  folder and come back. -/
  folder : String := ""
  within : String → Bool := fun _ => true

/-- The holes that can have the start of a link with a name that nobody listed, also where nobody read. Without one, a name with a `*` stands for
what is listed and for nothing else, as far as links go. -/
def Wired.unlisted (w : Wired) (q : Query) : List Hole :=
  let wires := q.wires.foldl (init := (∅ : Std.HashMap String (List Wire))) fun m x => m.insert x.rel (x :: m.getD x.rel [])
  let listed := Std.HashSet.ofList w.spots
  (w.graph.ledger.holes q.rels).filter fun h => (wires.getD h.rel []).any fun x =>
    match (if x.back then h.dst else h.src) with
    | .name n => !listed.contains (x.source, n)
    | _ => true

/-- Who an answer trusts. -/
def givenOf {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) : List String :=
  unique (a.given.flatMap (·.who))

/-- The end of the first line of an answer. An answer that needs no source names none. -/
def givenText (who : List String) : String := if who.isEmpty then "." else s!", given {", ".intercalate who}."

def Wired.walk (w : Wired) (start : State) (back : Bool) : IO Walked := do
  let q : Query := { wires := w.config.wires }
  let q := if back then q.flip else q
  let some a := ask w.graph q [start] | throw (.userError "the search did not pass its check")
  let must := (w.config.points.filter (·.mustLead)).map (·.name)
  return { start, back, answer := a, hops := a.hops.map fun (s, l, t) => ⟨s, l, t⟩, doubts := unique (a.holes.map (·.why)), given := givenOf a
           stuck := a.stuck fun s => must.contains s.point }

end Cli
