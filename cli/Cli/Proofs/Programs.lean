module

public import Cli.Programs
public import Cli.Proofs.Names
import all Cli.Start
import all Cli.Assemble
import all Cli.Names
import all Cli.Programs
import all Cli.Proofs.Names

public section

/-!
# A question leaves out only what is in other programs

`Wired.Apart` is what is trusted: the lines `program` and `alone` of the readers. The rest is proved.
-/

namespace Cli
open Mitos Std

/-- **The trusted sentence, for the lines `program` and `alone`.** `has i` are the names in program `i`, with the operations that it calls or serves. No program has a name of the
package of a line and one of a package that the line leaves out, and none has names of two files that run alone. -/
def Wired.Apart {ι : Type} (w : Wired) (has : ι → Name → Prop) : Prop :=
  (∀ i a b, has i a → has i b → ∀ f g, aloneIn w.read a = some f → aloneIn w.read b = some g → f = g) ∧ ∀ p ∈ w.programs, ∀ i a b, has i a → has i b → p.name ∈ packagesOf a → ∀ d ∈ packagesOf b, d ∉ p.without

theorem strangers_ok {ι : Type} {has : ι → Name → Prop} {w : Wired} (h : w.Apart has) {i : ι} {a b : Name} (ha : has i a) (hb : has i b) :
    ∀ d ∈ packagesOf b, d ∉ strangers w.programs a := by
  intro d hd hs
  obtain ⟨p, hp, hs⟩ := List.mem_flatMap.1 hs
  rcases List.mem_append.1 hs with hs | hs
  · split at hs
    · next hc => exact h.2 p hp i a b ha hb (by simpa using hc) d hd (HashSet.mem_toList.1 hs)
    · cases hs
  · split at hs
    · next hc =>
      simp only [List.mem_singleton] at hs; subst hs
      obtain ⟨e, he, hw⟩ := List.any_eq_true.1 hc
      exact h.2 p hp i b a hb ha hd e he (HashSet.contains_iff_mem.1 hw)
    · cases hs

/-- What a question about a name leaves out, no program has together with that name. -/
theorem Wired.scope_ok {ι : Type} {has : ι → Name → Prop} {w : Wired} (h : w.Apart has) {n : Name} {c : Scope} (hc : w.scope n = some c) :
    c.rels = w.staying ∧ w.config.unmarked = true ∧ ∀ i, has i n → ∀ m, has i m → c.cut m = false := by
  unfold scope at hc
  dsimp only at hc
  split at hc
  · cases hc
  · next hn =>
    cases hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not] at hn
    refine ⟨rfl, by simpa using hn.2, fun i hi m hm => ?_⟩
    have hp : ((packagesOf m).any (HashSet.ofList (strangers w.programs n)).contains) = false := by
      simpa [HashSet.contains_ofList] using strangers_ok h hi hm
    have ha : twoAlone w.read n m = false := by
      unfold twoAlone
      split
      · next f g hf hg => simpa using h.1 i n m hi hm f g hf hg
      · rfl
    simp [Answer.fromTable_memo, hp, ha]

theorem onePoint_inOwn {p : String} (h : cutOff own p = p) : onePoint (inOwn p) = onePoint p := by
  simp [onePoint, inOwn, cutOff_append, h]

/-- Both points of each wire of a question are written without the mark of the program. -/
theorem Wired.unmarked_query {w : Wired} (h : w.config.unmarked = true) (back : Bool) :
    ∀ x ∈ (w.query back).wires, cutOff own x.source = x.source ∧ cutOff own x.target = x.target := by
  have h : ∀ x ∈ w.config.wires, cutOff own x.source = x.source ∧ cutOff own x.target = x.target := by
    simpa [Config.unmarked] using h
  cases back
  · exact h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (h y hy).symm

theorem Wired.plain_query {w : Wired} (h : w.config.unmarked = true) (back : Bool) : (w.query back).Plain inOwn := by
  intro x hx y hy he
  have h1 := congrArg (cutOff own) he
  rw [inOwn, cutOff_append, (w.unmarked_query h back y hy).2] at h1
  have := congrArg String.length (h1 ▸ he : inOwn y.target = y.target)
  simp [inOwn, own] at this

theorem Wired.skip_query (w : Wired) (back : Bool) (s : State) : (w.query back).skip s = false := by cases back <;> rfl

/-- The wires of the question with the marks are those of the plain one, as people see them. -/
theorem mem_inside {q : Query} {c : Scope} {x : Wire} (hq : ∀ x ∈ q.wires, cutOff own x.source = x.source ∧ cutOff own x.target = x.target)
    (h : x ∈ (q.inside inOwn c).wires) :
    ∃ y ∈ q.wires, y.rel = x.rel ∧ y.back = x.back ∧ onePoint x.source = onePoint y.source ∧ onePoint x.target = onePoint y.target := by
  rcases List.mem_append.1 h with h | h
  · exact ⟨x, h, rfl, rfl, rfl, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    refine ⟨y, hy, rfl, rfl, onePoint_inOwn (hq y hy).1, ?_⟩
    simp only [Scope.near]; split
    · exact onePoint_inOwn (hq y hy).2
    · rfl

theorem rels_inside {q : Query} {c : Scope} {r : String} : r ∈ (q.inside inOwn c).rels ↔ r ∈ q.rels := by
  simp only [Query.rels, Query.inside, List.mem_eraseDups, List.map_append, List.map_map, List.mem_append]
  exact or_iff_left_of_imp id

theorem Listed.inside {spots ls} {q : Query} {c : Scope} (hq : ∀ x ∈ q.wires, cutOff own x.source = x.source ∧ cutOff own x.target = x.target)
    (h : Listed spots ls q.wires) : Listed spots ls (q.inside inOwn c).wires := by
  unfold Listed
  intro l hl x hx hr
  obtain ⟨y, hy, h1, h2, h3, h4⟩ := mem_inside hq hx
  have := h l hl y hy (hr.trans h1.symm)
  simpa [Wire.given, h2, h3, h4] using this

/-- If no name outside of the list can have a link, that is so for the question with the marks too, also from the other end. -/
theorem Wired.unlisted_inside {w : Wired} {q : Query} {c : Scope} (hq : ∀ x ∈ q.wires, cutOff own x.source = x.source ∧ cutOff own x.target = x.target)
    (h : w.unlisted q.flip = []) : w.unlisted (q.inside inOwn c).flip = [] := by
  simp only [unlisted, table, List.filter_eq_nil_iff, List.any_eq_true, not_exists, not_and] at h ⊢
  intro o ho x hx
  obtain ⟨hx, hr⟩ := (mem_table.1 hx).resolve_right (by simp)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, h1, h2, -, h4⟩ := mem_inside hq hz
  have ho : o ∈ w.graph.ledger.holes q.flip.rels := by
    simp only [Ledger.holes, Ledger.silent, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, Query.flip_rels, rels_inside] at ho ⊢
    exact ho
  have := h o ho y.flip (mem_table.2 (.inl ⟨List.mem_map.2 ⟨y, hy, rfl⟩, h1.trans hr⟩))
  simpa [Wire.flip, h2, h4] using this

/-! ### The question and its ends -/

/-- What is left out for several names is left out for each of them. -/
theorem Wired.scopeOf_all (w : Wired) {A : List State} {c : Scope} (h : w.scopeOf A = some c) : ∀ s ∈ A, cutOff own s.point = s.point ∧ w.scope s.name = some c := by
  cases A with
  | nil => cases h
  | cons a A =>
    simp only [scopeOf] at h
    split at h
    · next hs =>
      intro s hm
      have := List.all_eq_true.1 hs s hm
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      refine ⟨this.1.1, ?_⟩
      rw [← h]; simp only [scope, twoAlone, this.1.2, this.2]
    · cases h

theorem Wired.asks_cases (w : Wired) (A B : List State) (back many : Bool) :
    w.asks A B back many = ⟨w.query back, w.config.begin A, w.config.begin B⟩ ∨ ∃ c, many = false ∧ (∀ s ∈ A, cutOff own s.point = s.point ∧ w.scope s.name = some c) ∧
      w.asks A B back many = ⟨(w.query back).inside inOwn c, ((w.config.begin A).map (·.tagged inOwn)).filter fun x => !((w.query back).inside inOwn c).skip x,
        (w.config.begin B ++ (w.config.begin B).map (·.tagged inOwn)).filter fun x => !((w.query back).inside inOwn c).skip x⟩ := by
  unfold asks
  dsimp only
  split
  · exact .inl rfl
  · next c h =>
    split at h
    · cases h
    · next hm => exact .inr ⟨c, by simpa using hm, w.scopeOf_all h, rfl⟩

theorem begin_one {c : Config} {s x : State} (h : x ∈ c.begin [s]) : x.name = s.name ∧ (x.point = s.point ∨ x.point = s.point ++ mark) := by
  simp only [Config.begin, List.mem_append, List.mem_filter, List.map_cons, List.map_nil, List.mem_singleton] at h
  rcases h with rfl | ⟨rfl, -⟩ <;> simp

/-- A point that people see as it is has no mark. -/
theorem cutOff_plain {p : String} (h : onePoint p = p) : cutOff own p = p := by
  have key (x p : String) : cutOff x p = p ∨ p = cutOff x p ++ x := by
    unfold cutOff
    rw [String.dropSuffix?_eq_dropSuffix?_toSlice]
    cases h : p.toSlice.dropSuffix? x with
    | none => exact .inl rfl
    | some r => exact .inr (by simpa using String.Slice.eq_append_of_dropSuffix?_string_eq_some h)
  refine (key own p).resolve_right fun h1 => ?_
  have h1 := congrArg String.length h1
  have h2 : (onePoint p).length ≤ (cutOff own p).length := by
    unfold onePoint
    rcases key mark (cutOff own p) with h | h
    · rw [h]; exact Nat.le_refl _
    · have := congrArg String.length h; simp only [String.length_append] at this; omega
  rw [h] at h2
  have h3 : 0 < own.length := by decide
  rw [String.length_append] at h1; omega

/-- One of the two points of a thing. -/
def OrTagged (x s : State) : Prop := x = s ∨ cutOff own s.point = s.point ∧ x = s.tagged inOwn

theorem OrTagged.shown {x s : State} (h : OrTagged x s) : shownState x = shownState s := by
  rcases h with rfl | ⟨h, rfl⟩
  · rfl
  · simp [shownState, State.tagged, onePoint_inOwn h]

/-- **What runs from a start is reached by the question that is asked**, at the thing itself or at its point with the mark, and that is one of the goals if the thing is. -/
theorem Wired.asks_reach {ι : Type} {has : ι → Name → Prop} {w : Wired} (h : w.Apart has) {W : World} {A B : List State} {back many : Bool} {S : List State}
    (hS : ∀ s ∈ S, s ∈ w.config.begin A) {i : ι} {t : State} (hr : Runs (w.query back) W w.staying has S i t) :
    ∃ s ∈ S, ∃ x ∈ (w.asks A B back many).starts, OrTagged x s ∧ (w.asks A B back many).query.skip x = false ∧
      ∃ y, OrTagged y t ∧ Reach (w.asks A B back many).query W [x] y ∧ (t ∈ w.config.begin B → y ∈ (w.asks A B back many).goals) := by
  obtain ⟨s₀, hs₀, hr⟩ := hr.from_one
  obtain ⟨a, haA, hsa⟩ := Config.mem_begin.1 (hS s₀ hs₀)
  suffices ∃ s ∈ [s₀], ∃ x ∈ (w.asks A B back many).starts, OrTagged x s ∧ (w.asks A B back many).query.skip x = false ∧
      ∃ y, OrTagged y t ∧ Reach (w.asks A B back many).query W [x] y ∧ (t ∈ w.config.begin B → y ∈ (w.asks A B back many).goals) by
    obtain ⟨s, hs, h⟩ := this; exact ⟨s, List.mem_singleton.1 hs ▸ hs₀, h⟩
  have hS₀ : ∀ s ∈ [s₀], s ∈ w.config.begin [a] := fun s hs => List.mem_singleton.1 hs ▸ hsa
  have hS : ∀ s ∈ [s₀], s ∈ w.config.begin A := fun s hs => List.mem_singleton.1 hs ▸ hS s₀ hs₀
  generalize [s₀] = S at hr hS hS₀ ⊢
  rcases w.asks_cases A B back many with he | ⟨c, -, hall, he⟩ <;> rw [he]
  · obtain ⟨s, hs, hr⟩ := hr.plain.from_one
    exact ⟨s, hs, s, hS s hs, .inl rfl, w.skip_query back s, t, .inl rfl, hr, id⟩
  · obtain ⟨ha, hc⟩ := hall a haA
    obtain ⟨hrel, hu, hcut⟩ := w.scope_ok h hc
    rw [← hrel] at hr
    have hn : ∀ s ∈ S, s.name = a.name ∧ cutOff own s.point = s.point := fun s hs => by
      obtain ⟨h1, h2 | h2⟩ := begin_one (hS₀ s hs)
      · exact ⟨h1, by rw [h2, ha]⟩
      · exact ⟨h1, by rw [h2, cutOff_own_mark]⟩
    have ht : cutOff own t.point = t.point := by
      cases hr with
      | here hs _ => exact (hn _ hs).2
      | stay _ _ ht _ _ => obtain ⟨-, x, hx, -, -, -, rfl⟩ := ht; exact (w.unmarked_query hu back x hx).2
      | leave _ _ ht _ _ => obtain ⟨-, x, hx, -, -, -, rfl⟩ := ht; exact (w.unmarked_query hu back x hx).2
    have hr' := hr.reach (tag := inOwn) (c := c) (w.plain_query hu back) (fun _ _ => w.skip_query back _)
      (fun i ⟨s, hs, hi⟩ => hcut i ((hn s hs).1 ▸ hi))
    have key {y : State} (hy : OrTagged y t) (hr : Reach ((w.query back).inside inOwn c) W (S.map (·.tagged inOwn)) y) (hk : ∀ s ∈ S, c.cut s.name = false) :
        ∃ s ∈ S, ∃ x ∈ ((w.config.begin A).map (·.tagged inOwn)).filter fun x => !((w.query back).inside inOwn c).skip x, OrTagged x s ∧ ((w.query back).inside inOwn c).skip x = false ∧
          ∃ y, OrTagged y t ∧ Reach ((w.query back).inside inOwn c) W [x] y ∧
            (t ∈ w.config.begin B → y ∈ (w.config.begin B ++ (w.config.begin B).map (·.tagged inOwn)).filter fun x => !((w.query back).inside inOwn c).skip x) := by
      obtain ⟨x, hx, hr⟩ := hr.from_one
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have hx : ((w.query back).inside inOwn c).skip (s.tagged inOwn) = false := by
        simp only [Query.inside, State.tagged, hk s hs, Bool.and_false, Bool.or_false]; exact w.skip_query back _
      refine ⟨s, hs, _, List.mem_filter.2 ⟨List.mem_map.2 ⟨s, hS s hs, rfl⟩, by simp [hx]⟩, .inr ⟨(hn s hs).2, rfl⟩, hx, y, hy, hr, fun hb => List.mem_filter.2 ⟨?_, ?_⟩⟩
      · rcases hy with rfl | ⟨-, rfl⟩
        · exact List.mem_append_left _ hb
        · exact List.mem_append_right _ (List.mem_map.2 ⟨t, hb, rfl⟩)
      · simp [Reach.unskipped (by simpa using hx) hr]
    obtain ⟨j, s, hs, hj⟩ := hr.begun
    have hk : ∀ s ∈ S, c.cut s.name = false := fun s' hs' => by
      rw [(hn s' hs').1, ← (hn s hs).1]; exact hcut j ((hn s hs).1 ▸ hj) _ hj
    rcases hr' with hr' | ⟨-, hr'⟩
    · exact key (.inl rfl) hr' hk
    · exact key (.inr ⟨ht, rfl⟩) hr' hk

end Cli
