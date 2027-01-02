module

public import Cli.Start
public import Cli.Routes
import all Cli.Routes
public import Cli.Found.Keys
public import Cli.Extension
public import Mitos.Accounted
public import Mitos.Graph
public import Std.Data.HashSet

public section

/-!
# What a walk goes over: the wiring of a project and what its readers found, as one ledger

No IO. `Cli/Proofs/Assemble.lean` has the proof that nothing is lost here.
-/

namespace Cli
open Mitos Std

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
  /-- Relations of which somebody else than a reader has links. Nobody knows which programs these are in. -/
  foreign : List String
  /-- The operation of a client and the route that is meant (`judgedRoutes`). -/
  clear : Std.HashSet (String × String) := {}
  /-- The same for a route that nobody means. -/
  fallback : Std.HashSet (String × String) := {}
  /-- The same graph without HTTP, if there is any. -/
  still : Option Graph := none
  /-- The links and holes that `still` lacks. -/
  overWire : List Link := []
  openWire : List Hole := []

/-- The end at which a walk stands before it takes a link of this wire. -/
def standsAt (x : Wire) (back : Bool) : End := if back then x.given.other else x.given

/-- Whether a walk that is at these names can take a step to HTTP, or can miss one. If not, the walk with HTTP finds nothing more (`Cli/Proofs/Routes.lean`), and it is not made. -/
def Wired.meetsHttp (w : Wired) (back : Bool) (names : HashSet String) : Bool := w.config.wires.any fun x =>
  let e := standsAt x back
  w.overWire.any (fun l => l.rel == x.rel && names.contains (l.near e)) || w.openWire.any fun h => h.rel == x.rel && match h.side e with
    | .name n => names.contains n
    | r => !onlyHttp w.read r

/-- All that an answer was before HTTP. Each command asks this first, so no doubt about a page takes away what is known of the calls. -/
def Wired.butHttp (w : Wired) : Wired := match w.still with | some g => { w with graph := g } | none => w

/-- The unit of the links that a person wrote. -/
def byHand := "mitos.toml"

/-- The kinds of thing at one end of a relation. -/
def kindsAt (wires : List Wire) (rel : String) (e : End) : List String :=
  (wires.filter (·.rel == rel)).map fun w => onePoint (if (e == .src) == w.back then w.target else w.source)

/-- Whether a name is there. A person can write a link to a function of a library too. -/
def isThere (known : Std.HashSet (String × String)) (kind name : String) : Bool := known.contains (kind, name) || known.contains (library, name)

/-- Look up both ends of a link that no reader of code found. A kind of thing that nobody lists cannot be checked. -/
def slip (wires : List Wire) (listed : Std.HashSet String) (known : Std.HashSet (String × String))
    (row : Link → Place) (l : Link) : Option Hole :=
  let lost (e : End) := (kindsAt wires l.rel e).filter fun k => listed.contains k && !isThere known k (l.near e)
  let named := [End.src, .dst].filterMap fun e => (lost e).head?.map fun k => s!"names {k} {l.near e}, which is not there"
  l.slip (fun e _ => (lost e).isEmpty) s!"{(row l).text} {" and ".intercalate named}"

/-- The wires of each relation. -/
def table (ws : List Wire) : HashMap String (List Wire) := ws.foldl (init := ∅) fun m w => m.insert w.rel (w :: m.getD w.rel [])

/-- What a question can start at: both ends of each link, and what a reader listed, also if no link leads to it or from it. -/
def spotsOf (known : HashSet (String × String)) (ws : List Wire) (ls : List Link) : List (String × String) :=
  let byRel := table ws
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst)
    [(onePoint w.source, a), (onePoint w.target, b)]
  (ls.foldl (fun s l => (byRel.getD l.rel []).foldl (fun s w => (ends l w).foldl (·.insert ·) s) s) known).toList.mergeSort
    fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2

/-- One reader that ran. -/
structure Said where
  /-- The relations that it can report. -/
  rels : List String
  found : Found

/-- All that IO gives. The rest of an answer follows from this. -/
structure Gathered where
  config : Config
  /-- The readers of code that ran. -/
  read : List Said
  /-- The extensions, each with what it said. -/
  wrote : List (Wants × Found)
  /-- The files of the repository. -/
  files : List String

namespace Gathered
variable (G : Gathered)

/-- The relations that a wire follows. -/
def rels : List String := (G.config.wires.map (·.rel)).eraseDups
/-- What the readers of code found. With HTTP all know the group of its operations, for `unnamed`. -/
def founds : List Found := G.read.map (·.found) ++ if G.config.http then [{ groups := .ofList [httpOperations] }] else []
def calls : List Lean.Json := G.founds.flatMap (·.calls)

/-! ### Parts that say what nobody has to read -/

/-- A relation that is only followed from what a question is about. It tells some links apart from the others. -/
def atStart (r : String) : Bool := G.config.wires.all fun x => x.rel != r || x.source != onePoint x.source

/-- An extension reads the whole repository, so it speaks for each unit. In its own unit, a relation that it
does not report is only missing if it reads code that nobody else reads. A reader that does not know one that is only followed at the
start has all of its links under the others. -/
def filled : List Part :=
  let units := ((G.founds.flatMap (·.parts)).map (·.unit)).eraseDups
  let has (u r : String) := G.founds.any fun g => g.parts.any fun p => p.unit == u && p.read.contains r
  G.wrote.flatMap fun (w, f) =>
    let who := (f.parts.flatMap (·.who)).eraseDups
    -- What it does not say that it read stays open.
    let read := w.rels.filter fun r => f.parts.any (·.read.contains r)
    units.map (fun u => { unit := u, who, read := read.filter (!has u ·) }) ++
      [{ unit := w.name, read := G.rels.filter fun r => !w.rels.contains r && (!w.newCode || G.atStart r) }]

/-- A reader knows one language. What it read has no links of another one. Of its own relations it has to say itself that it read them. -/
def apart : List Part :=
  -- Also one that was not asked for: with `--lang` a relation of its own can be in a wiring that is used.
  let foreign := readers.flatMap (·.rels)
  G.read.flatMap fun s =>
    let has := (s.found.parts.flatMap (·.read)).eraseDups
    (s.found.parts.map (·.unit)).eraseDups.map fun u => { unit := u, read := foreign.filter fun r => !has.contains r && !s.rels.contains r }

/-! ### Names that are not there -/

abbrev Known := HashSet (String × String)

/-- The kinds of thing that a reader lists, and the names that readers of code know. What they lead to themselves is there, also
outside of the repository. -/
def known : HashSet String × Known :=
  let kinds := G.config.wires.foldl (init := (∅ : HashMap String (List String × List String))) fun m w =>
    m.insert w.rel (kindsAt G.config.wires w.rel .src, kindsAt G.config.wires w.rel .dst)
  let listed := G.founds.foldl (init := (∅ : HashSet String)) fun s f =>
    f.names.foldl (fun s (rel, _) => s.insertMany (kinds.getD rel ([], [])).1) s
  let known := G.founds.foldl (init := (∅ : Known)) fun s f =>
    let s := f.names.foldl (fun s (rel, n) => (kinds.getD rel ([], [])).1.foldl (fun s k => s.insert (k, n)) s) s
    f.links.foldl (fun s l => let (a, b) := kinds.getD l.rel ([], [])
      b.foldl (fun s k => s.insert (k, l.dst)) (a.foldl (fun s k => s.insert (k, l.src)) s)) s
  (listed, known)

/-- An extension speaks about the calls that it was given, also if it is proved. It cannot know of one that is missing.
Which ends a link of that call has is the extension's to say, so the hole has none: `b.Subscribe("t", f)` starts at f. -/
def unseen (w : Wants) : List String :=
  -- A reader can name such a call as the extension does, or whole.
  let asked (to : String) : Bool := w.calls.any fun n => to == n || to.endsWith ("." ++ n) || to.endsWith ("/" ++ n)
  if w.calls.isEmpty then [] else
    G.founds.filterMap (·.failed) ++ (if G.calls.all fun j => (j.getObjValAs? String "to").isOk then [] else ["a reader gives a call and does not say of what"]) ++
      (G.founds.flatMap (·.lostCalls)).filterMap fun (to, why) => if asked to then some why else none

/-! With 1.6 million links `known` takes a second, so `assemble` makes it once and hands it on as `K`. -/

/-- What an extension said, with a hole for each name that is not there and for each call that it was not given. -/
def extended (K := G.known) : List Found :=
  let (listed, known) := K
  G.wrote.map fun (w, f) =>
    let whys := unique (G.unseen w)
    { f with parts := f.parts.map fun p => { p with
      holes := p.holes ++ p.links.filterMap (slip G.config.wires listed known (·.place)) ++ p.read.flatMap fun rel => whys.map fun why => { rel, why } } }

/-- What each source found. -/
def all (K := G.known) : List Found := G.founds ++ G.extended K
/-- An extension that says nothing is there too, so that what it did not read is not known. -/
def units (K := G.known) : List String := (((G.all K).flatMap (·.parts)).map (·.unit) ++ G.wrote.map (·.1.name)).eraseDups

/-- The links that a person wrote. -/
def hand : List Link := G.config.links.map fun l => ⟨l.rel, l.src, l.dst, l.place.getD l.row.text⟩

/-- The reader of code did not see who comes over a link of a person or an extension, so it is not known what that one hands over.
It gets what a question that starts there gets. -/
def further (K := G.known) : List Link :=
  let first := (G.all K).foldl (init := (∅ : HashMap String (List Link))) fun m f => f.parts.foldl (init := m) fun m p =>
    if p.read.any G.atStart then p.links.foldl (fun m l => if G.atStart l.rel then m.insert l.src (l :: m.getD l.src []) else m) m else m
  (G.hand ++ G.wrote.flatMap (·.2.links)).flatMap fun l => (G.config.wires.filter (·.rel == l.rel)).flatMap fun x =>
    (first.getD (l.far x.given) []).map fun t => if x.back then { l with src := t.dst } else { l with dst := t.dst }

/-- The file speaks for its own links. For a relation that is complete, it speaks for every unit. -/
def mine (K := G.known) : List Part :=
  let c := G.config
  let (listed, known) := K
  -- A question can also start at a name that is not there. Nobody knows what it leads to.
  let lost := (G.hand ++ G.wrote.flatMap (·.2.links)).flatMap fun l => [End.src, .dst].flatMap fun e =>
    ((kindsAt c.wires l.rel e).map (·, l.near e)).filter fun x => listed.contains x.1 && !isThere known x.1 x.2
  let lostHoles := (unique lost).flatMap fun (k, n) => (c.wires.filter (·.source == k)).map fun w =>
    let why := s!"no {k} is named {n}"
    (if w.back then { rel := w.rel, dst := .name n, why } else { rel := w.rel, src := .name n, why } : Hole)
  let slips := (c.links.zip G.hand).filterMap fun (l, h) => slip c.wires listed known (fun _ => l.row) h
  let (used, silent) := G.rels.partition fun r => c.complete.contains r || c.links.any (·.rel == r)
  [{ unit := byHand, who := ["mitos.toml"], read := used, links := G.hand ++ G.further K, holes := slips ++ lostHoles }, { unit := byHand, read := silent }]

def vouched (K := G.known) : List Part :=
  let reads := (G.all K).foldl (init := (∅ : Known)) fun s f => f.parts.foldl (fun s p => s.insertMany (p.read.map (p.unit, ·))) s
  (G.units K).map fun u => { unit := u, who := ["mitos.toml"], read := G.config.complete.filter fun r => !reads.contains (u, r) }

/-- All links and all holes that somebody gave. -/
def told (K := G.known) : List Part := (G.all K).flatMap (·.parts) ++ G.mine K

/-- The links from a client to its routes, for the unit `byRoute`. It has nothing else. No other unit has such a link, unless somebody says that it read them there. -/
def routed (K := G.known) (told := G.told K) : List Part := if !G.config.http then [] else
  let (ls, hs) := (operations told, told.flatMap fun p => p.holes.filter fun h => h.rel == "sends" || h.rel == "serves" || h.rel == "forwards")
  let (sent, served) := (sent ls, served ls)
  { unit := byRoute, read := G.rels, links := meetings sent served, holes := unmet ls hs sent served ++ unnamed (told.flatMap (·.links)) } ::
    ((G.units K).filter fun u => u != byRoute && u != byHand && !(G.all K).any fun f => f.parts.any fun p => p.unit == u && p.read.contains meets).map fun u => { unit := u, read := [meets] }

/-- What all sources say, as one ledger. -/
def ledger (K := G.known) : Ledger where
  units := G.units K ++ [byHand] ++ if G.config.http then [byRoute] else []
  parts := let (all, mine) := ((G.all K).flatMap (·.parts), G.mine K); all ++ G.filled ++ G.apart ++ G.vouched K ++ mine ++ G.routed K (all ++ mine)
  inGroup g n := G.founds.all (·.inside g n)

/-- The parts without HTTP, as `Gathered.assemble` makes them. -/
theorem parts_butHttp {b c : Bool} {ps : List Part} {fs : List Found} (h : (b && c) = true) : (if b then ps.map (splitHttp fs) else []).map (·.1) = ps.map (·.butHttp fs) := by
  rw [ite_eq_left (Bool.and_eq_true _ _ ▸ h).1, splitHttp_fst]

theorem mem_butHttp {ps : List Part} {fs : List Found} {L : Ledger} {x : Link} :
    x ∈ ({ L with parts := ps.map (·.butHttp fs) } : Ledger).links ↔ x ∈ ({ L with parts := ps } : Ledger).links ∧ httpLink x = false := by
  simp only [Ledger.links, List.flatMap_map, List.mem_flatMap, Part.butHttp, List.mem_filter, Bool.not_eq_true']
  exact ⟨fun ⟨p, h, h1, h2⟩ => ⟨⟨p, h, h1⟩, h2⟩, fun ⟨⟨p, h, h1⟩, h2⟩ => ⟨p, h, h1, h2⟩⟩

def assemble : Wired :=
  let K := G.known
  let L := G.ledger K
  -- A project can have a million links, so they are looked through once.
  let ops := operations L.parts
  let split := if G.config.http then L.parts.map (splitHttp G.founds) else []
  let http := G.config.http && (ops.any httpLink || split.any (!·.2.isEmpty))
  let N : Ledger := if http then { L with parts := split.map (·.1) } else L
  let known := index N.links
  -- Most links are in both, so they are put into an index once.
  let more := if http then ops.filter httpLink else []
  have ok : ∀ {x r e n}, x ∈ (known.over more).look (r, e, n) ↔ x ∈ L.links ∧ x.rel = r ∧ x.near e = n := by
    intro x r e n
    simp only [known, more, N, mem_look_over, mem_look]
    by_cases on : http = true
    · simp only [on, ite_true, split, parts_butHttp on, List.mem_filter, mem_butHttp, ops, mem_operations]
      have : httpLink x = true → joins x.rel = true := fun h => by simp only [httpLink, Bool.and_eq_true] at h; exact h.1
      cases h : httpLink x <;> simp_all [Ledger.links]
    · simp [on]
  let graph : Graph := { ledger := L, idx := known.over more, idx_ok := ok, keyOf := nameKeys, keysOf := groupKeys G.founds, keys_ok := fun _ _ _ => groupKeys_ok }
  let still : Option Graph := if h : http = true then some { ledger := N, idx := known, idx_ok := mem_look, keyOf := nameKeys, keysOf := groupKeys G.founds
                                                             keys_ok := fun _ _ _ => by simp only [N, h, ite_true]; exact groupKeys_ok } else none
  let judged := if G.config.http then judgedRoutes (sent ops) (served ops) else (∅, ∅)
  { config := G.config, graph, still, spots := spotsOf K.2 G.config.wires L.links, spans := G.founds.flatMap (·.spans)
    failed := (G.all K).filterMap (·.failed), read := G.founds, files := G.files
    foreign := G.config.links.map (·.rel) ++ G.wrote.flatMap (·.1.rels)
    overWire := if http then ops.filter httpLink else [], openWire := split.flatMap (·.2)
    clear := judged.1, fallback := judged.2 }

end Gathered

end Cli
