module

public import Cli.Config
public import Cli.Extension
public import Mitos.Find
public import Mitos.Verdict
public import Mitos.Ways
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

/-! A wire from `code at the start` is followed only from the `code` that a question is about, and not from code that the walk
came to. So a question starts at both points, and `--back` can end at the second one. It is one thing with one name, so
nobody sees the second point. -/

private def mark := " at the start"

def onePoint (point : String) : String := ((point.dropSuffix? mark).map (·.copy)).getD point

def shownState (s : State) : State := { s with point := onePoint s.point }

/-- Each point where a question about these things starts. -/
def Config.begin (c : Config) (ss : List State) : List State :=
  let marked := (c.wires.map (·.source)).filter fun p => p != onePoint p
  ss ++ (ss.map fun s => { s with point := s.point ++ mark }).filter (marked.contains ·.point)

/-- The kinds of thing at one end of a relation. -/
private def kindsAt (wires : List Wire) (rel : String) (e : End) : List String :=
  (wires.filter (·.rel == rel)).map fun w => onePoint (if (e == .src) == w.back then w.target else w.source)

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
  -- The groups of a source start with its name, and so does its unit.
  for w in own do
    if readers.any (·.name == w.name) || (own.filter (·.name == w.name)).length > 1 then
      throw (.userError s!"the extension {w.name} has the name of {if readers.any (·.name == w.name) then "a reader" else "another one"}")
  let calls := (own.flatMap (·.calls)).eraseDups
  let mut told : List (Reader × Found) := []
  for name in c.readers do
    let some r := readers.find? (·.name == name) | throw (.userError s!"no reader is named {name}")
    if onDisk.any (named r) then told := (r, ← r.read root tree onDisk calls) :: told
  let found := told.map (·.2)
  let units := ((found.flatMap (·.parts)).map (·.unit)).eraseDups
  let given := found.flatMap (·.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  -- An extension reads the whole repository, so it speaks for each unit. In its own unit, a relation that it
  -- does not report is only missing if it reads code that nobody else reads. One that is only followed at the start tells
  -- some links apart from the others. A reader that does not know it has them all under the others.
  let atStart (r : String) := c.wires.all fun x => x.rel != r || x.source != onePoint x.source
  let about (w : Wants) (f : Found) : List Part :=
    let who := (f.parts.flatMap (·.who)).eraseDups
    let has (u r : String) := found.any fun g => g.parts.any fun p => p.unit == u && p.read.contains r
    -- What it does not say that it read stays open.
    let read := w.rels.filter fun r => f.parts.any (·.read.contains r)
    units.map (fun u => { unit := u, who, read := read.filter (!has u ·) }) ++
      [{ unit := w.name, read := rels.filter fun r => !w.rels.contains r && (!w.newCode || atStart r) }]
  let filled := wrote.flatMap fun (w, f) => about w f
  -- A reader knows one language. What it read has no links of another one. Of its own relations it has to say itself that it read them.
  let foreign := c.readers.flatMap fun a => (readers.filter (·.name == a)).flatMap fun r => r.rels
  let apart := told.flatMap fun (r, f) =>
    let has := (f.parts.flatMap (·.read)).eraseDups
    (f.parts.map (·.unit)).eraseDups.map fun u => ({ unit := u, read := foreign.filter fun x => !has.contains x && !r.rels.contains x } : Part)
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
  -- A reader can name such a call as the extension does, or whole.
  let asked (w : Wants) (to : String) : Bool := w.calls.any fun n => to == n || to.endsWith ("." ++ n) || to.endsWith ("/" ++ n)
  let unseen (w : Wants) : List String := if w.calls.isEmpty then [] else
    read.filterMap (·.failed) ++ (if given.all fun j => (j.getObjValAs? String "to").isOk then [] else ["a reader gives a call and does not say of what"]) ++ (read.flatMap (·.lostCalls)).filterMap fun (to, why) => if asked w to then some why else none
  let extended := wrote.map fun (w, f) =>
    let whys := unique (unseen w)
    { f with parts := f.parts.map fun p => { p with
      holes := p.holes ++ p.links.filterMap (slipOf (·.place)) ++ p.read.flatMap fun rel => whys.map fun why => { rel, why } } }
  let found := found ++ extended
  -- An extension that says nothing is there too, so that what it did not read is not known.
  let units := ((found.flatMap (·.parts)).map (·.unit) ++ own.map (·.name)).eraseDups
  let hand := c.links.map fun l => (⟨l.rel, l.src, l.dst, l.place.getD l.row.text⟩ : Link)
  -- A question can also start at a name that is not there. Nobody knows what it leads to.
  let lost := (hand ++ wrote.flatMap (·.2.links)).flatMap fun l => [End.src, .dst].flatMap fun e =>
    ((kindsAt c.wires l.rel e).map (·, l.near e)).filter fun x => listed.contains x.1 && !known.contains x
  let lostHoles := (unique lost).flatMap fun (k, n) => (c.wires.filter (·.source == k)).map fun w =>
    let why := s!"no {k} is named {n}"
    (if w.back then { rel := w.rel, dst := .name n, why } else { rel := w.rel, src := .name n, why } : Hole)
  -- The reader of code did not see who comes over such a link, so it is not known what that one hands over. It gets what
  -- a question that starts there gets.
  let first := found.foldl (init := (∅ : Std.HashMap String (List Link))) fun m f => f.parts.foldl (init := m) fun m p =>
    if p.read.any atStart then p.links.foldl (fun m l => if atStart l.rel then m.insert l.src (l :: m.getD l.src []) else m) m else m
  let further := (hand ++ wrote.flatMap (·.2.links)).flatMap fun l => (c.wires.filter (·.rel == l.rel)).flatMap fun x =>
    (first.getD (l.far x.given) []).map fun t => if x.back then { l with src := t.dst } else { l with dst := t.dst }
  let slips := (c.links.zip hand).filterMap fun (l, h) => slipOf (fun _ => l.row) h
  -- The file speaks for its own links. For a relation that is complete, it speaks for every unit.
  let (used, silent) := rels.partition fun r => c.complete.contains r || c.links.any (·.rel == r)
  let mine : List Part := [{ unit := byHand, who := ["mitos.toml"], read := used, links := hand ++ further, holes := slips ++ lostHoles },
    { unit := byHand, read := silent }]
  let reads := found.foldl (init := (∅ : Std.HashSet (String × String))) fun s f => f.parts.foldl (fun s p => s.insertMany (p.read.map (p.unit, ·))) s
  let vouched := units.map fun u => ({ unit := u, who := ["mitos.toml"], read := c.complete.filter fun r => !reads.contains (u, r) } : Part)
  let parts := found.flatMap (·.parts) ++ filled ++ apart ++ vouched ++ mine
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst)
    [(onePoint w.source, a), (onePoint w.target, b)]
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

/-- What people see of an answer: `code at the start` is `code`. -/
structure Seen where
  marks : Marks
  /-- Nearest first. -/
  nearest : List (State × Nat)
  way : State → List (State × Link)
  holes : List Hole
  complete : Bool
  never : (State → Bool) → Verdict
  must : (State → Bool) → Verdict

private def _root_.Mitos.Answer.seen {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) : Seen :=
  -- If a walk came to both points, only the plain one leads on.
  let shown (s : State) := s == shownState s || !a.marks.contains (shownState s)
  let marks := a.marks.fold (init := (∅ : Marks)) fun m s k =>
    if shown s then m.insert (shownState s) { k with parent := k.parent.map fun (p, l) => (shownState p, l) } else m
  { marks, holes := a.holes, complete := a.complete
    nearest := a.nearest.filterMap fun (s, d) => if shown s then some (shownState s, d) else none
    way := fun s => (a.way (if a.marks.contains s then s else { s with point := s.point ++ mark })).map fun (t, l) => (shownState t, l)
    never := fun p => a.never (p ∘ shownState), must := fun p => a.must (p ∘ shownState) }

structure Walked where
  start : State
  back : Bool
  answer : Seen
  hops : List Hop
  doubts : List String
  given : List String
  /-- Points that had to lead on and do not. -/
  stuck : List State
  /-- What a reader says of the start, if the answer is complete. -/
  note : Option String := none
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
    | .name n => !listed.contains (onePoint x.source, n)
    | _ => true

/-- Who an answer trusts. -/
def givenOf {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) : List String :=
  unique (a.given.flatMap (·.who))

/-- The end of the first line of an answer. An answer that needs no source names none. -/
def givenText (who : List String) : String := if who.isEmpty then "." else s!", given {", ".intercalate who}."

/-- What a reader says of a name, for a complete answer about who uses it. -/
def Wired.note (w : Wired) (s : State) (back complete : Bool) : Option String :=
  if back && complete then w.read.findSome? (·.notes[s.name]?) else none

def Wired.walk (w : Wired) (start : State) (back : Bool) : IO Walked := do
  let q : Query := { wires := w.config.wires }
  let q := if back then q.flip else q
  let some a := ask w.graph q (w.config.begin [start]) | throw (.userError "the search did not pass its check")
  let must := (w.config.points.filter (·.mustLead)).map (·.name)
  return { start, back, answer := a.seen, hops := a.hops.map fun (s, l, t) => ⟨shownState s, l, shownState t⟩, doubts := unique (a.holes.map (·.why)), given := givenOf a
           stuck := a.stuck fun s => must.contains s.point, note := w.note start back a.complete }

end Cli
