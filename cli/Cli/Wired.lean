module

public import Cli.Config
public import Cli.Extension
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
  ledger : Ledger
  /-- Each kind of thing with each name that some link gives it. -/
  spots : List (String × String)
  /-- Where each name is written, for the readers that say so. -/
  spans : List Span
  /-- Why a reader or an extension read nothing at all. -/
  failed : List String

/-- The unit of the links that a person wrote. -/
private def byHand := "mitos.toml"

def _root_.Mitos.Place.text (p : Place) : String := if p.line == 0 then p.path else s!"{p.path}:{p.line}"

/-- The kinds of thing at one end of a relation. -/
private def kindsAt (wires : List Wire) (rel : String) (e : End) : List String :=
  (wires.filter (·.rel == rel)).map fun w => if (e == .src) == w.back then w.target else w.source

/-- Look up both ends of a link that no reader of code found. A kind of thing that nobody lists cannot be checked. -/
private def slip (wires : List Wire) (listed : Std.HashSet String) (known : Std.HashSet (String × String))
    (row : Link → Place) (l : Link) : Option Hole :=
  let lost (e : End) := (kindsAt wires l.rel e).filter fun k => listed.contains k && !known.contains (k, (l.near e).headD "")
  let named := [End.src, .dst].filterMap fun e => (lost e).head?.map fun k => s!"names {k} {(l.near e).headD ""}, which is not there"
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
  let units := ((found.flatMap (·.reports)).map (·.unit)).eraseDups
  let given := found.flatMap (·.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  -- An extension reads the whole repository, so it speaks for each unit. In its own unit, a relation that it
  -- does not report is only missing if it reads code that nobody else reads.
  let about (w : Wants) (f : Found) : List Report :=
    let names := (f.reports.flatMap (·.readers)).eraseDups
    let has (u r : String) := found.any fun g => g.reports.any fun p => p.unit == u && p.rel == r
    (units.flatMap fun u => (w.rels.filter (!has u ·)).map fun r => ⟨u, r, names, .tool, []⟩) ++
      if w.newCode then [] else (rels.filter (!w.rels.contains ·)).map fun r => ⟨w.name, r, [], .tool, []⟩
  let filled := wrote.flatMap fun (w, f) => about w f
  -- A reader knows one language. What it read has no links of another one.
  let foreign := c.readers.flatMap fun a => (readers.filter (·.name == a)).flatMap fun r => r.rels
  let apart := found.flatMap fun f =>
    let has := (f.reports.map (·.rel)).eraseDups
    (f.reports.map (·.unit)).eraseDups.flatMap fun u => (foreign.filter (!has.contains ·)).map fun r => (⟨u, r, [], .tool, []⟩ : Report)
  -- The names that readers of code know. What they lead to themselves is there, also outside of the repository.
  let kinds := c.wires.foldl (init := (∅ : Std.HashMap String (List String × List String))) fun m w =>
    m.insert w.rel (kindsAt c.wires w.rel .src, kindsAt c.wires w.rel .dst)
  let read := found
  let listed := read.foldl (init := (∅ : Std.HashSet String)) fun s f =>
    f.names.foldl (fun s (rel, _) => s.insertMany (kinds.getD rel ([], [])).1) s
  let known := read.foldl (init := (∅ : Std.HashSet (String × String))) fun s f =>
    let s := f.names.foldl (fun s (rel, n) => (kinds.getD rel ([], [])).1.foldl (fun s k => s.insert (k, n)) s) s
    f.links.foldl (fun s l => let (a, b) := kinds.getD l.rel ([], [])
      b.foldl (fun s k => s.insert (k, l.dst.headD "")) (a.foldl (fun s k => s.insert (k, l.src.headD "")) s)) s
  let slipOf := slip c.wires listed known
  found := found ++ wrote.map fun (_, f) => { f with reports := f.reports.map fun r =>
    { r with holes := r.holes ++ (f.links.filter fun l => l.unit == r.unit && l.rel == r.rel).filterMap (slipOf (·.place)) } }
  let units := ((found.flatMap (·.reports)).map (·.unit)).eraseDups
  let hand := c.links.map fun l => (⟨byHand, l.rel, [l.src], [l.dst], (l.place.map (⟨·, 0⟩)).getD l.row, "mitos.toml"⟩ : Link)
  -- A question can also start at a name that is not there. Nobody knows what it leads to.
  let lost := (hand ++ wrote.flatMap (·.2.links)).flatMap fun l => [End.src, .dst].flatMap fun e =>
    ((kindsAt c.wires l.rel e).map (·, (l.near e).headD "")).filter fun x => listed.contains x.1 && !known.contains x
  let from_ (r : String) := (unique lost).flatMap fun (k, n) => (c.wires.filter fun w => w.rel == r && w.source == k).map fun w =>
    let why := s!"no {k} is named {n}"
    (if w.back then ⟨none, some [n], why, none⟩ else ⟨some [n], none, why, none⟩ : Hole)
  let slips := (c.links.zip hand).filterMap fun (l, h) => (slipOf (fun _ => l.row) h).map (l.rel, ·)
  -- The file speaks for its own links. For a relation that is complete, it speaks for every unit.
  let mine := rels.map fun r =>
    let used := c.complete.contains r || c.links.any (·.rel == r)
    (⟨byHand, r, if used then ["mitos.toml"] else [], .person, (slips.filter (·.1 == r)).map (·.2) ++ from_ r⟩ : Report)
  let vouched := units.flatMap fun u => c.complete.map fun r => (⟨u, r, ["mitos.toml"], .person, []⟩ : Report)
  let links := found.flatMap (·.links) ++ hand
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst)
    [(w.source, a.headD ""), (w.target, b.headD "")]
  let byRel := c.wires.foldl (init := (∅ : Std.HashMap String (List Wire))) fun m w => m.insert w.rel (w :: m.getD w.rel [])
  -- What a reader listed is there, also if no link leads to it or from it.
  let spots := links.foldl (init := known) fun s l =>
    (byRel.getD l.rel []).foldl (fun s w => (ends l w).foldl (·.insert ·) s) s
  return { config := c, ledger := ⟨units ++ [byHand], found.flatMap (·.reports) ++ filled ++ apart ++ vouched ++ mine, links, fun g n => read.all (·.inside g n)⟩
           spans := read.flatMap (·.spans)
           failed := found.filterMap (·.failed)
           spots := spots.toList.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2 }

/-- A name is given whole, from any `.` or `/` in it, or as a pattern with `*`. -/
def names (asked name : String) : Bool :=
  if asked.contains '*' then globMatch asked name || globMatch ("**/" ++ asked) name
  else name == asked || name.endsWith ("." ++ asked) || name.endsWith ("/" ++ asked)

#guard names "Server.Get" "server/app.Server.Get"
#guard !names "Server.Get" "server/app.BigServer.Get"
#guard names "app.v1.*/Get" "app.v1.Apps/Get"

/-- `operation:x` asks for one kind of thing. An exact name wins over the ends of longer ones. -/
def Wired.find (w : Wired) (asked : String) : List (String × String) :=
  let kinds := w.config.wires.flatMap fun x => [x.source, x.target]
  let (kind, asked) := match asked.splitOn ":" with
    | k :: rest => if rest != [] && kinds.contains k then (some k, ":".intercalate rest) else (none, asked)
    | [] => (none, asked)
  let ok := w.spots.filter fun (p, n) => kind.all (· == p) && names asked n
  let exact := ok.filter (·.2 == asked)
  if exact.isEmpty then ok else exact

structure Walked where
  start : String × String
  back : Bool
  answer : Answer
  doubts : List String
  given : List String
  /-- Points that had to lead on and do not. -/
  stuck : List (String × String)

def pair (s : State) : String × String := (s.point, s.vars.headD "")

def Wired.walk (w : Wired) (start : String × String) (back : Bool) : IO Walked := do
  let steps := (if back then backward else onward) w.config.wires
  let some a := ask w.ledger steps (spot start.1 start.2) (w.spots.length + 1) | throw (.userError "the search did not pass its check")
  let given := ((a.leansOn w.ledger steps).filterMap fun x => (w.ledger.report? x.1 x.2).map (·.readers)).flatten.eraseDups
  let doubts := (if a.whole then [] else ["the search stopped at its limit"]) ++
    unique (a.doubts.map fun d => (d.hole.map (·.why)).getD s!"nobody read `{d.rel}` in {d.unit}")
  let leads := Std.HashSet.ofList (a.hops.map (·.before))
  let must := (w.config.points.filter (·.mustLead)).map (·.name)
  let stuck := (unique (a.states.filter fun s => must.contains s.point && !leads.contains s)).map pair
  return { start, back, answer := a, doubts, given, stuck }

end Cli
