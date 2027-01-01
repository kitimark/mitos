module

public import Cli.Assemble
public import Cli.Proofs.Route
public import Cli.Proofs.Unique
import all Cli.Assemble
import all Cli.Routes
import all Cli.Found.Basic

public section

/-!
# The links from a client to its routes

`Cli/Proofs/Route.lean` is about two operations. This is about all that the readers and `mitos.toml` name.
-/

namespace Cli.Gathered
open Mitos Std

variable {G : Gathered}

theorem mem_sent {ls : List Link} {n at_ : String} {o : Route.Op} : (n, o, at_) ∈ sent ls ↔ (∃ x ∈ ls, x.rel = "sends" ∧ x.dst = n ∧ x.at_ = at_) ∧ Route.Op.of? n = some o := by
  simp only [sent, List.mem_filterMap, mem_unique, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨x, ⟨h1, h2⟩, h3, h4⟩, _, h5, rfl, rfl, rfl⟩; exact ⟨⟨x, h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨x, h1, h2, h3, h4⟩, h5⟩; exact ⟨_, _, ⟨x, ⟨h1, h2⟩, h3, h4⟩, _, h5, rfl, rfl, rfl⟩

theorem mem_served {ls : List Link} {n : String} {o : Route.Op} : (n, o) ∈ served ls ↔
    (∃ x ∈ ls, x.rel = "serves" ∧ x.dst = n ∨ x.rel = "forwards" ∧ x.src = n) ∧ Route.Op.of? n = some o := by
  simp only [served, List.mem_filterMap, mem_unique, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨x, h1, h2⟩, _, h3, rfl, rfl⟩
    refine ⟨⟨x, h1, ?_⟩, h3⟩
    split at h2
    · next h => exact .inl ⟨by simpa using h, by simpa using h2⟩
    · split at h2
      · next h => exact .inr ⟨by simpa using h, by simpa using h2⟩
      · cases h2
  · rintro ⟨⟨x, h1, h2⟩, h3⟩
    refine ⟨n, ⟨x, h1, ?_⟩, _, h3, rfl, rfl⟩
    rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [h]

/-- **A known client leads to a known route exactly if one request can be both.** -/
theorem mem_meetings {ls : List Link} {l : Link} : l ∈ meetings (sent ls) (served ls) ↔ l.rel = meets ∧ Meeting ls l := by
  simp only [meetings, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists, mem_sent, mem_served, Bool.and_eq_true, bne_iff_ne, Meeting]
  have both {c s : Route.Op} : c.meets s ≠ .no ↔ ∃ r, c.takes r = true ∧ s.mayTake r = true := by
    rw [ne_eq, Route.meets_no]; simp
  simp only [both]
  constructor
  · rintro ⟨_, c, _, ⟨h1, h2⟩, _, s, ⟨⟨h3, h4⟩, h5, h6⟩, rfl⟩; exact ⟨rfl, c, s, Ne.symm h5, h2, h4, h1, h3, h6⟩
  · rintro ⟨h0, c, s, h5, h2, h4, h1, h3, h6⟩
    exact ⟨_, c, _, ⟨h1, h2⟩, _, s, ⟨⟨h3, h4⟩, Ne.symm h5, h6⟩, by cases l; simp_all⟩

/-- So nobody has to trust the part with these links. `W u` is what is true in the unit `u`, where `meets` is a word of this program and not of a reader: it is said of two
operations that somebody named, in the unit of the routes. -/
theorem routed_true {W : String → World} {g : Groups}
    (hw : G.config.http = true → ∀ u l, W u l → (u = byRoute → l.rel = meets ∧ Meeting (operations G.told) l) ∧ (l.rel = meets →
      u = byRoute ∨ u = byHand ∨ ∃ f ∈ G.all, ∃ p ∈ f.parts, p.unit = u ∧ meets ∈ p.read)) :
    ∀ p ∈ G.routed, p.True g (W p.unit) := by
  intro p hp
  unfold routed at hp
  split at hp
  · cases hp
  · next hh =>
    replace hw := hw (by simpa using hh)
    simp only [List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false] at hp
    rcases hp with rfl | ⟨u, ⟨-, ⟨h1, h2⟩, h3⟩, rfl⟩
    · exact fun l hl _ => .inl (mem_meetings.2 ((hw _ _ hl).1 rfl))
    · intro l hl hr
      rcases (hw _ _ hl).2 (by simpa using hr) with h | h | ⟨f, hf, q, hq, hu, hm⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd (List.any_eq_true.2 ⟨q, hq, by simp [hu, hm]⟩) (h3 f hf)

/-! ### Requests that no reader names -/

/-- **No request is passed over without a word.** For each link to a function that sends or makes a request (`Book.asksHttp`), a `sends` says at the same place what it is, or the
ledger has a hole from that function to the operations of HTTP. It is one of those that an answer without HTTP leaves out (`httpHole`). -/
theorem unnamed_open {l : Link} (hh : G.config.http = true) (hl : l ∈ G.told.flatMap (·.links)) (ha : Book.asksHttp l.dst = true) (hr : l.rel ≠ "sends")
    (hn : ∀ s ∈ G.told.flatMap (·.links), s.rel = "sends" → (s.src, s.at_) ≠ (l.src, l.at_)) :
    ∃ p ∈ G.ledger.parts, ∃ h ∈ p.holes, h.rel = "sends" ∧ h.src = .name l.src ∧ h.dst = .group httpOperations.1 ∧ httpHole G.founds h = true := by
  let h : Hole := { rel := "sends", src := .name l.src, dst := .group httpOperations.1, why := s!"{l.at_} sends an HTTP request with {l.dst}, and which operation that is, is not known" }
  have hm : h ∈ unnamed (G.told.flatMap (·.links)) := by
    simp only [unnamed, mem_unique, List.mem_map, List.mem_filter]
    refine ⟨l, ⟨hl, ?_⟩, rfl⟩
    simp only [ha, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, hr, not_false_eq_true, true_and, Bool.not_eq_true', HashSet.contains_ofList, List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_map, List.mem_filter, beq_iff_eq, not_exists, not_and]
    exact fun s hs => hn s hs.1 hs.2
  refine ⟨_, List.mem_append_right _ (by simp only [routed, hh]; exact List.mem_cons_self), h, List.mem_append_right _ hm, rfl, rfl, rfl, ?_⟩
  have hf : ({ groups := .ofList [httpOperations] } : Found) ∈ G.founds := by simp [founds, hh]
  simp only [httpHole, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨show joins "sends" = true by decide, .inr (List.any_eq_true.2 ⟨_, hf, ?_⟩)⟩
  have : (HashMap.ofList [httpOperations])[httpOperations.1]? = some httpOperations.2 := HashMap.getElem?_ofList_of_mem (k := httpOperations.1) (by simp) (by simp) (by simp)
  simp only [this, Option.any_some]
  decide +kernel

/-! ### What is known without HTTP -/

theorem overHttp_of {fs : List Found} {g : Groups} (hg : ∀ k n, g k n = true → fs.all (·.inside k n) = true) {r : Region} {n : Name}
    (hr : onlyHttp fs r = true) (h : r.has g n = true) : overHttp n = true := by
  cases r with
  | any => cases hr
  | name m => simp only [Region.has, beq_iff_eq] at h; exact h ▸ hr
  | group k =>
    obtain ⟨f, hf, hr⟩ := List.any_eq_true.1 hr
    have hi := List.all_eq_true.1 (hg k n h) f hf
    obtain ⟨r, he, hr⟩ := (Option.any_eq_true ..).1 hr
    obtain ⟨u, hu, hr⟩ := List.any_eq_true.1 hr
    simp only [Found.inside, he, Bool.and_eq_true] at hi
    obtain ⟨m, hm, hi⟩ := List.any_eq_true.1 (List.all_eq_true.1 hi.1.1.2 u hu)
    exact List.any_eq_true.2 ⟨m, List.contains_iff_mem.1 (List.all_eq_true.1 hr m hm), hi⟩

/-- **Without what is about HTTP, a part still tells the truth about each other link.** So all that is proved of an answer holds for one from these parts, with the world `W` without the
links of HTTP. -/
theorem but_true {fs : List Found} {g : Groups} (hg : ∀ k n, g k n = true → fs.all (·.inside k n) = true) {p : Part} {W : World} (h : p.True g W) :
    (p.butHttp fs).True g fun l => W l ∧ httpLink l = false := by
  intro l ⟨hl, hn⟩ hr
  rcases h l hl hr with h | ⟨o, ho, hc⟩
  · exact .inl (List.mem_filter.2 ⟨h, by simp [hn]⟩)
  · refine .inr ⟨o, List.mem_filter.2 ⟨ho, ?_⟩, hc⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hh
    simp only [httpHole, Bool.and_eq_true, Bool.or_eq_true] at hh
    simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc
    have : httpLink l = true := by
      simp only [httpLink, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨hc.1.1 ▸ hh.1, hh.2.imp (overHttp_of hg · hc.1.2) (overHttp_of hg · hc.2)⟩
    simp [this] at hn

/-- **The walk with HTTP is only left out if it would find no step and no doubt.** A link of HTTP that starts at one of these names is seen, -/
theorem meets_link {w : Wired} {back : Bool} {names : HashSet String} {x : Wire} {l : Link} (hx : x ∈ w.config.wires) (hl : l ∈ w.overWire) (hr : l.rel = x.rel)
    (hn : l.near (standsAt x back) ∈ names) : w.meetsHttp back names = true := by
  refine List.any_eq_true.2 ⟨x, hx, ?_⟩
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact .inl ⟨l, hl, hr, by simpa using hn⟩

/-- and so is a hole of HTTP that can have a link from one of them. -/
theorem meets_hole {w : Wired} {back : Bool} {names : HashSet String} {x : Wire} {h : Hole} {g : Groups} {n : Name} (hg : ∀ k n, g k n = true → w.read.all (·.inside k n) = true)
    (hx : x ∈ w.config.wires) (ho : h ∈ w.openWire) (hr : h.rel = x.rel) (hc : (h.side (standsAt x back)).has g n = true) (hn : n ∈ names) (hh : overHttp n = false) :
    w.meetsHttp back names = true := by
  refine List.any_eq_true.2 ⟨x, hx, ?_⟩
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine .inr ⟨h, ho, hr, ?_⟩
  split
  · next m e => rw [e] at hc; simp only [Region.has, beq_iff_eq] at hc; simpa [hc] using hn
  · rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro ho
    simp [overHttp_of hg ho hc] at hh

/-- info: 'Cli.Gathered.meets_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meets_hole
/-- info: 'Cli.Gathered.unnamed_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unnamed_open
/-- info: 'Cli.Gathered.but_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms but_true
/-- info: 'Cli.Gathered.mem_meetings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_meetings
/-- info: 'Cli.Gathered.routed_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms routed_true

end Cli.Gathered
