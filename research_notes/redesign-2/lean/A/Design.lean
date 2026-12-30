import Mitos.Sound
import Mitos.Reach
import Mitos.Ways
import Mitos.Find
open Mitos Std
namespace DesignA

/-! 1. What an answer lacks lies behind a reason that it names. -/
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

/-- The holes at a state of the answer that can hide this link. -/
theorem link_or_hole (ha : Accounted G.ledger a.rels W) {s t : State} {l : Link}
    (hs : s ∈ a.states) (hl : W l) (ht : Takes q s t l) :
    l ∈ G.ledger.links ∨ ∃ h ∈ a.holes, h.covers G.ledger.inGroup l = true := by
  refine (ha l hl (a.followed hs ht)).imp id ?_
  rintro ⟨h, hh, hv⟩
  refine ⟨h, ?_, hv⟩
  obtain ⟨-, w, hw, hp, hr, hn, -⟩ := ht
  simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
  refine List.mem_filter.2 ⟨hh, List.any_eq_true.2 ⟨w, hw, ?_⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨(hv.1.1.trans hr).symm, s, hs, hp, ?_⟩
  cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]

theorem closed_mem {s t : State} {l : Link} (hs : s ∈ a.states) (hl : l ∈ G.ledger.links) (ht : Takes q s t l) :
    t ∈ a.states := by
  obtain ⟨k, h⟩ := a.mem_states.1 hs
  have ok := a.ok
  simp only [Bool.and_eq_true] at ok
  have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h)) (l, t) (G.mem_next.2 ⟨hl, ht⟩)
  simp only [Option.any_eq_true] at this
  obtain ⟨kt, h', -⟩ := this
  exact a.mem_states.2 ⟨kt, h'⟩

/-- **Behind a reason.** If the code reaches `t` and the answer lacks it, some true link leaves the answer under a hole
that the answer names. No verdict is asked for: it holds for each answer. -/
theorem behind (ha : Accounted G.ledger a.rels W) {t : State} (r : Reach q W starts t) (h : t ∉ a.states) :
    ∃ s ∈ a.states, ∃ l u, W l ∧ Takes q s u l ∧ ∃ o ∈ a.holes, o.covers G.ledger.inGroup l = true := by
  obtain ⟨n, r⟩ := r
  induction r with
  | here hs =>
    have ok := a.ok
    simp only [Bool.and_eq_true] at ok
    have := List.all_eq_true.1 ok.1.1 _ hs
    simp only [Option.any_eq_true] at this
    obtain ⟨k, hk, -⟩ := this
    exact absurd (a.mem_states.2 ⟨k, hk⟩) h
  | @hop n s t l _ hl ht ih =>
    by_cases hs : s ∈ a.states
    · rcases link_or_hole a ha hs hl ht with hm | ho
      · exact absurd (closed_mem a hs hm ht) h
      · exact ⟨s, hs, l, t, hl, ht, ho⟩
    · exact ih hs

/-- With no reason, nothing is missing. It is `not_reached` of today, now a corollary. -/
theorem none_missing (ha : Accounted G.ledger a.rels W) (hc : a.holes = []) {t : State} (h : t ∉ a.states) : ¬ Reach q W starts t :=
  fun r => by obtain ⟨_, _, _, _, _, _, o, ho, _⟩ := behind a ha r h; simp [hc] at ho

/-- The kinds of hole. `open_`: the reader could not follow this place. `assumed`: it follows a written rule here that can be wrong. -/
def missing (assumed : Hole → Bool) : List Hole := a.holes.filter (!assumed ·)

/-- **"None missing, if …"** If the answer has only assumed holes and none of these hides a link, then it lacks nothing. -/
theorem none_missing_if (ha : Accounted G.ledger a.rels W) (assumed : Hole → Bool) (hc : missing a assumed = [])
    (hold : ∀ o ∈ a.holes, assumed o = true → ∀ l, W l → l ∉ G.ledger.links → o.covers G.ledger.inGroup l = false)
    {t : State} (h : t ∉ a.states) : ¬ Reach q W starts t := by
  have h0 : ∀ o ∈ a.holes, assumed o = true := by
    simpa [missing, List.filter_eq_nil_iff] using hc
  rintro ⟨n, r⟩
  induction r with
  | here hs =>
    have ok := a.ok
    simp only [Bool.and_eq_true] at ok
    have := List.all_eq_true.1 ok.1.1 _ hs
    simp only [Option.any_eq_true] at this
    obtain ⟨k, hk, -⟩ := this
    exact h (a.mem_states.2 ⟨k, hk⟩)
  | @hop n s t l _ hl ht ih =>
    by_cases hs : s ∈ a.states
    · by_cases hm : l ∈ G.ledger.links
      · exact h (closed_mem a hs hm ht)
      · rcases link_or_hole a ha hs hl ht with hm' | ⟨o, ho, hv⟩
        · exact hm hm'
        · rw [hold o ho (h0 o ho) l hl hm] at hv; cases hv
    · exact ih hs

/-! 2. Names that are sure: a second walk over the links of the answer that are strong enough. -/

/-- The hops of an answer whose links are strong, as a ledger of its own. -/
def strong (ok : Link → Bool) : Graph := .of { units := [], parts := [{ unit := "strong", links := (a.hops.map (·.2.1)).filter ok }] }

theorem mem_strong {ok : Link → Bool} {l : Link} : l ∈ (strong a ok).ledger.links ↔ (∃ s t, (s, l, t) ∈ a.hops) ∧ ok l = true := by
  simp [strong, Graph.of, Ledger.links]

theorem mem_hops {s t : State} {l : Link} : (s, l, t) ∈ a.hops ↔ s ∈ a.states ∧ l ∈ G.ledger.links ∧ Takes q s t l := by
  simp only [Answer.hops, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨s', d, hs, l', t', hn, rfl, rfl, rfl⟩
    refine ⟨?_, G.mem_next.1 hn⟩
    have := (List.mergeSort_perm _ _).mem_iff.1 hs
    obtain ⟨⟨x, k⟩, hx, he⟩ := List.mem_map.1 this
    cases he
    exact a.mem_states.2 ⟨k, HashMap.mem_toList_iff_getElem?_eq_some.1 hx⟩
  · rintro ⟨hs, hl, ht⟩
    obtain ⟨k, hk⟩ := a.mem_states.1 hs
    exact ⟨s, k.depth, (List.mergeSort_perm _ _).mem_iff.2 (List.mem_map.2 ⟨(s, k), HashMap.mem_toList_iff_getElem?_eq_some.2 hk, rfl⟩), l, t, G.mem_next.2 ⟨hl, ht⟩, rfl, rfl, rfl⟩

/-- **The groups are exact.** A name is in the strong group if and only if some way of only strong links leads there. -/
theorem strong_iff {ok : Link → Bool} (b : Answer (strong a ok) q starts) {t : State} :
    t ∈ b.states ↔ Reach q (fun l => l ∈ G.ledger.links ∧ ok l = true) starts t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := b.mem_states.1 h
    refine ⟨_, b.sound (fun _ _ _ l h hp => ?_) hk⟩
    obtain ⟨⟨s, t, hh⟩, ho⟩ := (mem_strong a).1 (b.parent_mem h hp)
    exact ⟨((mem_hops a).1 hh).2.1, ho⟩
  · rintro ⟨n, r⟩
    suffices t ∈ a.states ∧ t ∈ b.states from this.2
    induction r with
    | here hs =>
      have one : ∀ {G' : Graph} (c : Answer G' q starts), ∀ s ∈ starts, s ∈ c.states := fun c s hs => by
        have ok := c.ok
        simp only [Bool.and_eq_true] at ok
        have := List.all_eq_true.1 ok.1.1 _ hs
        simp only [Option.any_eq_true] at this
        obtain ⟨k, hk, -⟩ := this
        exact c.mem_states.2 ⟨k, hk⟩
      exact ⟨one a _ hs, one b _ hs⟩
    | hop _ hl ht ih =>
      exact ⟨closed_mem a ih.1 hl.1 ht, closed_mem b ih.2 ((mem_strong a).2 ⟨⟨_, _, (mem_hops a).2 ⟨ih.1, hl.1, ht⟩⟩, hl.2⟩) ht⟩

/-! 3. One program at a time, with the `skip` that a query already has. -/

/-- **Nothing of the program is lost.** `P` is what is true in one program: all ends of its links are inside. -/
theorem in_program {P : World} {inside : State → Bool} (hP : ∀ l, P l → W l)
    (hi : ∀ s t l, P l → Takes q s t l → inside t = true) {t : State} (r : Reach q P starts t) :
    Reach { q with skip := fun s => !inside s } W starts t := by
  obtain ⟨n, r⟩ := r
  refine ⟨n, ?_⟩
  induction r with
  | here hs => exact .here hs
  | hop _ hl ht ih =>
    refine .hop ih (hP _ hl) ⟨by simp [hi _ _ _ hl ht], ht.2⟩

/-! 4. Facts from before an edit. The links stay as they are. Those at edited files get the rule `before-edit`, so an answer shows them as a guess. -/

/-- The part of a reader after an edit that it has not seen. `now` are the holes at the edited files, and the last ones say that the rest
can have changed too. -/
def edited (now : List Hole) (rest : String) (p : Part) : Part :=
  { p with holes := p.holes ++ now ++ p.read.map fun rel => { rel, why := rest } }

/-- **Old facts stay honest whatever the edit was**, because the last holes say it for everything. -/
theorem edited_true {g : Groups} {now : List Hole} {rest : String} {p : Part} {New : World} : (edited now rest p).True g New := fun l _ hr =>
  .inr ⟨{ rel := l.rel, why := rest }, List.mem_append_right _ (List.mem_map.2 ⟨l.rel, hr, rfl⟩), by simp [Hole.covers, Region.has]⟩

/-- **What that last assumption is**: each link that is true now was true before, or is under a hole at an edited file. Then the last holes hide nothing. -/
theorem edited_if {g : Groups} {now : List Hole} {p : Part} {Old New : World} (h : p.True g Old)
    (near : ∀ l, New l → l.rel ∈ p.read → Old l ∨ ∃ o ∈ now, o.covers g l = true) :
    ({ p with holes := p.holes ++ now } : Part).True g New := by
  intro l hl hr
  rcases near l hl hr with ho | ⟨o, ho, hc⟩
  · exact (h l ho hr).imp id fun ⟨o, ho, hc⟩ => ⟨o, List.mem_append_left _ ho, hc⟩
  · exact .inr ⟨o, List.mem_append_right _ ho, hc⟩

/-! 5. `read` is worked out and not printed. -/

/-- A file of the language is read, left out with a reason, or a hole. -/
inductive Fate where
  | read | left (why : String) | hole (why : String)
  deriving DecidableEq

def fate (asked : HashSet String) (left : String → Option String) (f : String) : Fate :=
  if asked.contains f then .read else match left f with | some w => .left w | none => .hole s!"{f} was not read"

def fileHoles (asked : HashSet String) (left : String → Option String) (rels : List String) (fs : List String) : List Hole :=
  fs.flatMap fun f => match fate asked left f with
    | .hole why => rels.map fun rel => { rel, src := .name f, why }
    | _ => []

/-- **No file is passed over in silence.** -/
theorem no_silent_file {asked left rels fs f r} (hf : f ∈ fs) (hr : r ∈ rels) :
    f ∈ asked ∨ (left f).isSome ∨ ∃ h ∈ fileHoles asked left rels fs, h.rel = r ∧ h.src = .name f := by
  by_cases ha : f ∈ asked
  · exact .inl ha
  cases hl : left f with
  | some w => exact .inr (.inl rfl)
  | none =>
    refine .inr (.inr ⟨{ rel := r, src := .name f, why := s!"{f} was not read" }, List.mem_flatMap.2 ⟨f, hf, ?_⟩, rfl, rfl⟩)
    simp only [fate, HashSet.contains_eq_false_iff_not_mem.2 ha, hl]
    exact List.mem_map.2 ⟨r, hr, rfl⟩

#print axioms behind
#print axioms none_missing_if
#print axioms strong_iff
#print axioms in_program
#print axioms edited_true
#print axioms edited_if
#print axioms no_silent_file
end DesignA
