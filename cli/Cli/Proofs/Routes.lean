module

public import Cli.Assemble
public import Cli.Proofs.Route
public import Cli.Proofs.Unique
import all Cli.Assemble
import all Cli.Routes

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

/-- info: 'Cli.Gathered.mem_meetings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_meetings
/-- info: 'Cli.Gathered.routed_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms routed_true

end Cli.Gathered
