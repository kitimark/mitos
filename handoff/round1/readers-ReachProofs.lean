module

public import Reach
public import Std.Data.HashSet.Lemmas
import all Reach

public section

namespace Mitos.Reader
open Std

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {next : α → List α}

/-- What it means that one thing leads to another: this is the sentence to review. -/
inductive Leads (next : α → List α) (a : α) : α → Prop
  | here : Leads next a a
  | step {b c : α} : Leads next a b → c ∈ next b → Leads next a c

/-- How many of `all` are not seen. -/
private def missing (all : List α) (seen : HashSet α) : Nat := all.countP (!seen.contains ·)

private theorem missing_insert {all : List α} {seen : HashSet α} {b : α} (hb : b ∈ all) (h : seen.contains b = false) :
    missing all (seen.insert b) < missing all seen := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hb
  have le (l : List α) : missing l (seen.insert b) ≤ missing l seen :=
    List.countP_mono_left fun c _ hc => by simp_all
  have hx := le x; have hy := le y
  simp only [missing, List.countP_append, List.countP_cons] at hx hy ⊢
  have e : (!(seen.insert b).contains b) = false := by simp
  simp only [h, e, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]; omega

/-- What the steps keep: all that is seen can be reached, and it waits or all behind it is seen. -/
private structure Fits (next : α → List α) (start : α) (s : List α × HashSet α) (now : List α) : Prop where
  first : start ∈ s.2
  true_ : ∀ b ∈ s.2, Leads next start b
  waits : ∀ b ∈ s.1, b ∈ s.2
  left : ∀ b ∈ s.2, b ∈ s.1 ∨ b ∈ now ∨ ∀ c ∈ next b, c ∈ s.2

private theorem marks (all : List α) {start : α} {now : List α} (bs : List α) (s : List α × HashSet α) (h : Fits next start s now)
    (hr : ∀ b ∈ bs, Leads next start b) (ha : ∀ b ∈ bs, b ∈ all) :
    let r := bs.foldl mark s
    Fits next start r now ∧ (∀ b ∈ s.2, b ∈ r.2) ∧ (∀ b ∈ bs, b ∈ r.2) ∧
      r.1.length + missing all r.2 ≤ s.1.length + missing all s.2 := by
  induction bs generalizing s with
  | nil => exact ⟨h, fun _ h => h, by simp, Nat.le_refl _⟩
  | cons b bs ih =>
    have hr' := fun c hc => hr c (List.mem_cons_of_mem _ hc)
    have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
    simp only [List.foldl_cons]
    by_cases hb : s.2.contains b = true
    · have e : mark s b = s := by simp [mark, hb]
      obtain ⟨h1, h2, h3, h4⟩ := ih s h hr' ha'
      rw [e]
      exact ⟨h1, h2, List.forall_mem_cons.2 ⟨h2 b (by simpa using hb), h3⟩, h4⟩
    · have e : mark s b = (b :: s.1, s.2.insert b) := by simp [mark, hb]
      obtain ⟨h1, h2, h3, h4⟩ := ih (b :: s.1, s.2.insert b) (by
        refine ⟨by simp [h.first], fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
        · rcases HashSet.mem_insert.1 hc with hc | hc
          · exact eq_of_beq hc ▸ hr b List.mem_cons_self
          · exact h.true_ c hc
        · rcases List.mem_cons.1 hc with rfl | hc
          · simp
          · simp [h.waits c hc]
        · rcases HashSet.mem_insert.1 hc with hc | hc
          · exact .inl (eq_of_beq hc ▸ List.mem_cons_self)
          · rcases h.left c hc with h' | h' | h'
            · exact .inl (List.mem_cons_of_mem _ h')
            · exact .inr (.inl h')
            · exact .inr (.inr fun d hd => by simp [h' d hd])) hr' ha'
      rw [e]
      have := missing_insert (ha b List.mem_cons_self) (by simpa using hb)
      refine ⟨h1, fun c hc => h2 c (by simp [hc]), List.forall_mem_cons.2 ⟨h2 b (by simp), h3⟩, ?_⟩
      simp only [List.length_cons] at h4; omega

private theorem leaves {all : List α} {start : α} (hall : ∀ b, Leads next start b → b ∈ all) (n : Nat) (s : List α × HashSet α)
    (h : Fits next start s []) (hn : s.1.length + missing all s.2 ≤ n) (b : α) : b ∈ leave next n s ↔ Leads next start b := by
  have done (seen : HashSet α) (h : Fits next start ([], seen) []) : b ∈ seen ↔ Leads next start b := by
    refine ⟨h.true_ b, fun hb => ?_⟩
    induction hb with
    | here => exact h.first
    | step _ hc ih => exact (by simpa using h.left _ ih : ∀ c ∈ next _, c ∈ seen) _ hc
  induction n generalizing s with
  | zero =>
    obtain ⟨todo, seen⟩ := s
    cases todo with
    | nil => exact done seen h
    | cons => simp at hn
  | succ n ih =>
    obtain ⟨todo, seen⟩ := s
    cases todo with
    | nil => exact done seen h
    | cons a todo =>
      have hr (b) (hb : b ∈ next a) := Leads.step (h.true_ a (h.waits a List.mem_cons_self)) hb
      obtain ⟨g, -, g3, g4⟩ := marks (now := [a]) all (next a) (todo, seen)
        ⟨h.first, h.true_, fun b hb => h.waits b (List.mem_cons_of_mem _ hb), fun b hb => by
          rcases h.left b hb with h' | h' | h'
          · rcases List.mem_cons.1 h' with rfl | h'
            · simp
            · exact .inl h'
          · cases h'
          · exact .inr (.inr h')⟩ hr (fun b hb => hall b (hr b hb))
      refine ih _ ⟨g.first, g.true_, g.waits, fun b hb => ?_⟩ (by simp only [List.length_cons] at hn g4; omega)
      rcases g.left b hb with h' | h' | h'
      · exact .inl h'
      · cases List.mem_singleton.1 h'; exact .inr (.inr g3)
      · exact .inr (.inr h')

/-- **What the reader says that a file can reach is what it can reach**, if `count` is not less than the number of things. -/
theorem mem_reach {all : List α} {start : α} (hall : ∀ b, Leads next start b → b ∈ all) {count : Nat} (hc : all.length ≤ count)
    (b : α) : b ∈ reach next count start ↔ Leads next start b := by
  refine leaves hall count _ ⟨by simp, fun b hb => ?_, by simp, fun b hb => ?_⟩ ?_ b
  · have : start = b := by simpa using hb
    exact this ▸ .here
  · have : start = b := by simpa using hb
    simp [this]
  · have := missing_insert (seen := ∅) (hall start .here) (by simp)
    have : missing all (∅ : HashSet α) ≤ all.length := List.countP_le_length
    simp only [List.length_singleton]; omega

/-- For the numbers of files, as the reader uses it. -/
theorem mem_reach_files {imports : Array (Array Nat)} (inside : ∀ i, ∀ j ∈ (imports.getD i #[]), j < imports.size)
    {start : Nat} (hs : start < imports.size) (b : Nat) :
    b ∈ reach (fun i => (imports.getD i #[]).toList) imports.size start ↔ Leads (fun i => (imports.getD i #[]).toList) start b :=
  mem_reach (all := List.range imports.size) (fun b hb => by
    cases hb with
    | here => simpa
    | step _ hc => simpa using inside _ _ (by simpa using hc)) (by simp) b

/-- info: 'Mitos.Reader.mem_reach_files' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_reach_files

end Mitos.Reader
