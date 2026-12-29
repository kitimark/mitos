module

import all Cli.Wired
public import Cli.Wired

/-!
Prototype for the slice `ask`: `wired` as `gather` (IO) and then `assemble` (no IO), and what can be proved of `assemble`.

`strict := false` is what `wired` does today, and is compared with it at the end. `strict := true` is the fix for a relation that a
reader leaves out of all its units: today that counts as read.
-/

namespace Cli
open Mitos Std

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

def rels : List String := (G.config.wires.map (·.rel)).eraseDups
def founds : List Found := G.read.map (·.found)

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
    units.map (fun u => { unit := u, who, read := w.rels.filter (!has u ·) }) ++
      [{ unit := w.name, read := G.rels.filter fun r => !w.rels.contains r && (!w.newCode || G.atStart r) }]

/-- A reader knows one language. What it read has no links of another one. -/
def apart (strict : Bool) : List Part :=
  let foreign := G.config.readers.flatMap fun a => (readers.filter (·.name == a)).flatMap fun r => r.rels
  G.read.flatMap fun s =>
    let has := (s.found.parts.flatMap (·.read)).eraseDups
    (s.found.parts.map (·.unit)).eraseDups.map fun u => { unit := u, read := foreign.filter fun r => !has.contains r && !(strict && s.rels.contains r) }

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

/-- Calls that an extension asked for and that can be missing. -/
def unseen (w : Wants) : List String := if w.calls.isEmpty then [] else
  G.founds.filterMap (·.failed) ++ (G.founds.flatMap (·.lostCalls)).filterMap fun (to, why) => if w.calls.contains to then some why else none

/-- What an extension said, with a hole for each name that is not there and for each call that it was not given. -/
def extended : List Found :=
  let (listed, known) := G.known
  G.wrote.map fun (w, f) =>
    let whys := unique (G.unseen w)
    { f with parts := f.parts.map fun p => { p with
      holes := p.holes ++ p.links.filterMap (slip G.config.wires listed known (·.place)) ++ p.read.flatMap fun rel => whys.map fun why => { rel, why } } }

def all : List Found := G.founds ++ G.extended
def units : List String := ((G.all.flatMap (·.parts)).map (·.unit)).eraseDups

def hand : List Link := G.config.links.map fun l => ⟨l.rel, l.src, l.dst, l.place.getD l.row.text⟩

/-- The reader of code did not see who comes over a link of a person or an extension, so it is not known what that one hands over.
It gets what a question that starts there gets. -/
def further : List Link :=
  let first := G.all.foldl (init := (∅ : HashMap String (List Link))) fun m f => f.parts.foldl (init := m) fun m p =>
    if p.read.any G.atStart then p.links.foldl (fun m l => if G.atStart l.rel then m.insert l.src (l :: m.getD l.src []) else m) m else m
  (G.hand ++ G.wrote.flatMap (·.2.links)).flatMap fun l => (G.config.wires.filter (·.rel == l.rel)).flatMap fun x =>
    (first.getD (l.far x.given) []).map fun t => if x.back then { l with src := t.dst } else { l with dst := t.dst }

/-- The file speaks for its own links. For a relation that is complete, it speaks for every unit. -/
def mine : List Part :=
  let c := G.config
  let (listed, known) := G.known
  -- A question can also start at a name that is not there. Nobody knows what it leads to.
  let lost := (G.hand ++ G.wrote.flatMap (·.2.links)).flatMap fun l => [End.src, .dst].flatMap fun e =>
    ((kindsAt c.wires l.rel e).map (·, l.near e)).filter fun x => listed.contains x.1 && !known.contains x
  let lostHoles := (unique lost).flatMap fun (k, n) => (c.wires.filter (·.source == k)).map fun w =>
    let why := s!"no {k} is named {n}"
    (if w.back then { rel := w.rel, dst := .name n, why } else { rel := w.rel, src := .name n, why } : Hole)
  let slips := (c.links.zip G.hand).filterMap fun (l, h) => slip c.wires listed known (fun _ => l.row) h
  let (used, silent) := G.rels.partition fun r => c.complete.contains r || c.links.any (·.rel == r)
  [{ unit := byHand, who := ["mitos.toml"], read := used, links := G.hand ++ G.further, holes := slips ++ lostHoles }, { unit := byHand, read := silent }]

def vouched : List Part :=
  let reads := G.all.foldl (init := (∅ : Known)) fun s f => f.parts.foldl (fun s p => s.insertMany (p.read.map (p.unit, ·))) s
  G.units.map fun u => { unit := u, who := ["mitos.toml"], read := G.config.complete.filter fun r => !reads.contains (u, r) }

def ledger (strict : Bool) : Ledger where
  units := G.units ++ [byHand]
  parts := G.all.flatMap (·.parts) ++ G.filled ++ G.apart strict ++ G.vouched ++ G.mine
  inGroup g n := G.founds.all (·.inside g n)

/-- What a question can start at. What a reader listed is there, also if no link leads to it or from it. -/
def spots (L : Ledger) : List (String × String) :=
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst)
    [(onePoint w.source, a), (onePoint w.target, b)]
  let byRel := G.config.wires.foldl (init := (∅ : HashMap String (List Wire))) fun m w => m.insert w.rel (w :: m.getD w.rel [])
  let spots := L.parts.foldl (init := G.known.2) fun s p => p.links.foldl (init := s) fun s l =>
    (byRel.getD l.rel []).foldl (fun s w => (ends l w).foldl (·.insert ·) s) s
  spots.toList.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2

def assemble (strict : Bool) : Wired :=
  let L := G.ledger strict
  { config := G.config, graph := .of L, spots := G.spots L, spans := G.founds.flatMap (·.spans), failed := G.all.filterMap (·.failed), read := G.founds, files := G.files }

/-! ### What is proved -/

variable {G}

/-- What the sources gave, as they gave it. -/
def sources (G : Gathered) : List Part := (G.founds ++ G.wrote.map (·.2)).flatMap (·.parts)

/-- `p'` says what `p` says, and maybe doubts more. -/
def Keeps (p p' : Part) : Prop := p'.unit = p.unit ∧ p'.who = p.who ∧ p'.read = p.read ∧ p'.links = p.links ∧ ∀ h ∈ p.holes, h ∈ p'.holes

/-- **Each link and each hole of a reader or an extension is in the ledger**, in the unit and from the one that said it. -/
theorem kept_part {b} {p : Part} (hp : p ∈ G.sources) : ∃ p' ∈ G.all.flatMap (·.parts), p' ∈ (G.ledger b).parts ∧ Keeps p p' := by
  suffices ∃ p' ∈ G.all.flatMap (·.parts), Keeps p p' from
    this.elim fun p' ⟨h, k⟩ => ⟨p', h, by simp only [ledger, List.mem_append]; exact .inl (.inl (.inl (.inl h))), k⟩
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  rcases List.mem_append.1 hf with hf | hf
  · exact ⟨p, List.mem_flatMap.2 ⟨f, List.mem_append_left _ hf, hp⟩, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · obtain ⟨⟨w, f⟩, hw, rfl⟩ := List.mem_map.1 hf
    refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨_, hw, rfl⟩), List.mem_map.2 ⟨p, hp, rfl⟩⟩, rfl, rfl, rfl, rfl, ?_⟩
    intro h hh; simp [hh]

/-- What a source says stays true, so a proof about an extension (`Proved.part_true`) is one about the ledger. -/
theorem Keeps.part_true {p p' : Part} {g W} (h : Keeps p p') (ht : p.True g W) : p'.True g W := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  intro l hl hr
  exact (ht l hl (h1 ▸ hr)).imp (h2 ▸ ·) fun ⟨o, ho, hc⟩ => ⟨o, h3 o ho, hc⟩

/-- **No unit is lost.** -/
theorem kept_unit {b} {p : Part} (hp : p ∈ G.sources) : p.unit ∈ (G.ledger b).units := by
  obtain ⟨p', h, -, hk, -⟩ := kept_part (b := b) hp
  simp only [ledger, units, List.mem_append, List.mem_eraseDups, List.mem_map]
  exact .inl ⟨p', h, hk⟩

/-- `r` is left out of the unit `u` by all that could have read it. -/
structure LeftOut (G : Gathered) (u r : String) : Prop where
  /-- The project asks for it, -/
  asked : r ∈ G.rels
  /-- no source has read it there, -/
  unread : ∀ p ∈ G.sources, p.unit = u → r ∉ p.read
  /-- each reader that read this unit is one that can report it, -/
  could : ∀ s ∈ G.read, (∃ p ∈ s.found.parts, p.unit = u) → r ∈ s.rels
  /-- and neither an extension nor the owner speaks for it. -/
  others : ∀ w ∈ G.wrote, r ∉ w.1.rels
  owner : r ∉ G.config.complete
  code : u ≠ byHand
  notExt : ∀ w ∈ G.wrote, u ≠ w.1.name

/-- **What was left out opens the answer.** `readers/README.md` says so, and it is false for `strict := false`. -/
theorem left_out {u r} (h : LeftOut G u r) (hu : u ∈ (G.ledger true).units) :
    ∃ o ∈ (G.ledger true).holes G.rels, o.rel = r ∧ o.src = .any ∧ o.dst = .any := by
  refine ⟨{ rel := r, why := _ }, List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨h.asked, ?_⟩, rfl⟩⟩), rfl, rfl, rfl⟩
  rw [Bool.not_eq_true', List.any_eq_false]
  intro p hp hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  obtain ⟨hpu, hr⟩ := hc
  simp only [ledger, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · -- A source.
    obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 hf with hf | hf
    · exact h.unread p (List.mem_flatMap.2 ⟨f, List.mem_append_left _ hf, hp⟩) hpu hr
    · obtain ⟨⟨w, f⟩, hw, rfl⟩ := List.mem_map.1 hf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact h.unread q (List.mem_flatMap.2 ⟨f, List.mem_append_right _ (List.mem_map.2 ⟨_, hw, rfl⟩), hq⟩) hpu hr
  · -- An extension for every unit.
    obtain ⟨⟨w, f⟩, hw, hp⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
      exact h.others _ hw (List.mem_filter.1 hr).1
    · rw [List.mem_singleton] at hp; subst hp
      exact h.notExt _ hw hpu.symm
  · -- Another language.
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    simp only at hpu; subst hpu
    have := h.could s hs (by simpa using hv)
    simp [this] at hr
  · -- The owner, for a relation that is complete.
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
    exact h.owner (List.mem_filter.1 hr).1
  · simp only [mine, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact h.code hpu.symm

end Gathered

#print axioms Gathered.kept_part
#print axioms Gathered.left_out

/-! ### The IO that is left -/

def gather (root : String) (use : List String) : IO Gathered := do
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
  let mut read : List Said := []
  for name in c.readers do
    let some r := readers.find? (·.name == name) | throw (.userError s!"no reader is named {name}")
    if onDisk.any (named r) then read := ⟨r.rels, ← r.read root tree onDisk calls⟩ :: read
  let given := read.flatMap (·.found.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  return ⟨c, read, wrote, onDisk⟩

end Cli

/-! The real `wired` next to `gather` and `assemble`, on real projects: `lean --run ask-assemble-diff.lean <use> <root>...` -/
open Cli Mitos
def tellWired (w : Wired) : List String :=
  w.graph.ledger.units ++ w.graph.ledger.parts.map (fun p => s!"{p.unit} {p.who} {p.read} {repr p.links} {repr p.holes}") ++ w.spots.map toString ++
  w.spans.map (·.name) ++ w.failed ++ w.files ++ [toString w.read.length] ++
  (w.graph.ledger.parts.flatMap fun p => p.holes.flatMap fun h => (w.spots.take 40).map fun (_, n) => toString (h.src.has w.graph.ledger.inGroup n))
public def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  for root in args.drop 1 do
    let use := if args.head? == some "-" then [] else args.take 1
    let a := tellWired (← wired root use)
    let g ← Cli.gather root use
    let b := tellWired (g.assemble false)
    let c := tellWired (g.assemble true)
    if a != b then bad := bad + 1
    IO.println s!"{root}: {if a == b then "same" else "DIFFERENT"} ({a.length} rows), with the repair {if a == c then "same" else "another"}"
  return bad
