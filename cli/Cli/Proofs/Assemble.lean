module

public import Cli.Assemble
import all Cli.Assemble

public section

/-!
# Nothing that a source says is lost on the way to the ledger

`Cli/Assemble.lean` puts what the readers and the extensions print into one ledger, and adds to it what nobody has to say. These
theorems are about that function, which each question runs.
-/

namespace Cli.Gathered
open Mitos Std

variable {G : Gathered}

/-- What the sources gave, as they gave it. -/
def sources (G : Gathered) : List Part := (G.founds ++ G.wrote.map (·.2)).flatMap (·.parts)

/-- `p'` says what `p` says, and maybe doubts more. -/
def Keeps (p p' : Part) : Prop := p'.unit = p.unit ∧ p'.who = p.who ∧ p'.read = p.read ∧ p'.links = p.links ∧ ∀ h ∈ p.holes, h ∈ p'.holes

/-- **Each link and each hole of a reader or an extension is in the ledger**, in the unit and from the one that said it. -/
theorem kept_part {p : Part} (hp : p ∈ G.sources) : ∃ p' ∈ G.all.flatMap (·.parts), p' ∈ G.ledger.parts ∧ Keeps p p' := by
  suffices ∃ p' ∈ G.all.flatMap (·.parts), Keeps p p' from
    this.elim fun p' ⟨h, k⟩ => ⟨p', h, by simp only [ledger, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl h)))), k⟩
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  rcases List.mem_append.1 hf with hf | hf
  · exact ⟨p, List.mem_flatMap.2 ⟨f, List.mem_append_left _ hf, hp⟩, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · obtain ⟨⟨w, f⟩, hw, rfl⟩ := List.mem_map.1 hf
    refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨_, hw, rfl⟩), List.mem_map.2 ⟨p, hp, rfl⟩⟩, rfl, rfl, rfl, rfl, ?_⟩
    intro h hh; simp [hh]

/-- And each part there that looks like one of a source is one. -/
theorem from_source {p' : Part} (hp : p' ∈ G.all.flatMap (·.parts)) : ∃ p ∈ G.sources, Keeps p p' := by
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  rcases List.mem_append.1 hf with hf | hf
  · exact ⟨p', List.mem_flatMap.2 ⟨f, List.mem_append_left _ hf, hp⟩, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · obtain ⟨⟨w, f⟩, hw, rfl⟩ := List.mem_map.1 hf
    obtain ⟨p, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨p, List.mem_flatMap.2 ⟨f, List.mem_append_right _ (List.mem_map.2 ⟨_, hw, rfl⟩), hq⟩, rfl, rfl, rfl, rfl, fun h hh => by simp [hh]⟩

/-- What a source says stays true, so a proof about an extension (`Proved.part_true`) is one about the ledger. -/
theorem Keeps.part_true {p p' : Part} {g W} (h : Keeps p p') (ht : p.True g W) : p'.True g W := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  intro l hl hr
  exact (ht l hl (h1 ▸ hr)).imp (h2 ▸ ·) fun ⟨o, ho, hc⟩ => ⟨o, h3 o ho, hc⟩

/-- **No unit is lost.** -/
theorem kept_unit {p : Part} (hp : p ∈ G.sources) : p.unit ∈ G.ledger.units := by
  obtain ⟨p', h, -, hk, -⟩ := kept_part hp
  simp only [ledger, units, List.mem_append, List.mem_eraseDups, List.mem_map]
  exact .inl (.inl (.inl ⟨p', h, hk⟩))

/-- `r` is left out of the unit `u` by all that could have read it. -/
structure LeftOut (G : Gathered) (u r : String) : Prop where
  /-- The project asks for it, -/
  asked : r ∈ G.rels
  /-- no source has read it there, -/
  unread : ∀ p ∈ G.sources, p.unit = u → r ∉ p.read
  /-- each reader that read this unit is one that can report it, -/
  could : ∀ s ∈ G.read, (∃ p ∈ s.found.parts, p.unit = u) → r ∈ s.rels
  /-- no extension read it anywhere, -/
  others : ∀ w ∈ G.wrote, ∀ p ∈ w.2.parts, r ∉ p.read
  /-- the owner does not speak for it, -/
  owner : r ∉ G.config.complete
  /-- and the unit is no file with links by hand, and no extension that never had it to report. -/
  code : u ≠ byHand
  own : ∀ w ∈ G.wrote, u = w.1.name → r ∈ w.1.rels
  /-- With HTTP, `meets` is found here and read by nobody. -/
  read : G.config.http = true → r ≠ meets ∧ u ≠ byRoute

/-- **What was left out opens the answer.** `readers/README.md` says so. -/
theorem left_out {u r} (h : LeftOut G u r) (hu : u ∈ G.ledger.units) :
    ∃ o ∈ G.ledger.holes G.rels, o.rel = r ∧ o.src = .any ∧ o.dst = .any := by
  refine ⟨{ rel := r, why := _ }, List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨h.asked, ?_⟩, rfl⟩⟩), rfl, rfl, rfl⟩
  rw [Bool.not_eq_true', List.any_eq_false]
  intro p hp hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  obtain ⟨hpu, hr⟩ := hc
  simp only [ledger, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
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
      obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 (List.mem_filter.1 (List.mem_filter.1 hr).1).2
      exact h.others _ hw q hq (by simpa using hc)
    · rw [List.mem_singleton] at hp; subst hp
      simp [h.own _ hw hpu.symm] at hr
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
  · -- The routes.
    unfold routed at hp
    split at hp
    · cases hp
    · next hh =>
      have ⟨h1, h2⟩ := h.read (by simpa using hh)
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨_, _, rfl⟩
      · exact h2 hpu.symm
      · exact h1 (by simpa using hr)

/-- info: 'Cli.Gathered.left_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms left_out

/-- info: 'Cli.Gathered.kept_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept_part

end Cli.Gathered
