module

public import Mitos.Core
public import Models.GhaUses

public section

/-!
# The GhaUses plugin

`run` is the model's own `Models.GhaUses.facts`: the facts that `Models.GhaUses.factsFrom` reads
with the model's line reader `step` from the lines of the file. Soundness and completeness are the
model's `reads_iff`, the spans are the model's `facts_anchored`, and the file order is proved
here: each line yields at most one fact, inside that line, and the lines of `Mitos.lines` come in
increasing byte order with a newline between them.
-/

namespace GhaUses

def extractor : Mitos.Extractor := ⟨Models.GhaUses.facts⟩

/-- Every line that `Mitos.lines.go` yields starts at or after the offset it was given. -/
theorem lines_go_ge (s : List Char) (o : Nat) (r : List Char) :
    ∀ p ∈ Mitos.lines.go s o r, o ≤ p.1 := by
  induction s generalizing o r with
  | nil =>
    intro p hp
    simp only [Mitos.lines.go, List.mem_singleton] at hp
    subst hp
    exact Nat.le_refl _
  | cons c rest ih =>
    intro p hp
    by_cases hc : c = '\n'
    · simp only [Mitos.lines.go, hc, ite_true, List.mem_cons] at hp
      rcases hp with hp | hp
      · subst hp
        exact Nat.le_refl _
      · have := ih _ _ p hp
        omega
    · simp only [Mitos.lines.go, hc, ite_false] at hp
      exact ih _ _ p hp

/-- Each line ends before every later line starts. -/
theorem lines_go_pairwise (s : List Char) (o : Nat) (r : List Char) :
    (Mitos.lines.go s o r).Pairwise
      (fun p q : Nat × List Char => p.1 + String.utf8Len p.2 < q.1) := by
  induction s generalizing o r with
  | nil => simp [Mitos.lines.go]
  | cons c rest ih =>
    by_cases hc : c = '\n'
    · simp only [Mitos.lines.go, hc, ite_true]
      refine List.Pairwise.cons ?_ (ih _ _)
      intro q hq
      have h1 := lines_go_ge rest _ _ q hq
      have h2 := Char.utf8Size_pos '\n'
      show o + String.utf8Len r.reverse < q.1
      rw [String.utf8Len_reverse]
      omega
    · simp only [Mitos.lines.go, hc, ite_false]
      exact ih _ _

/-- Every fact read from some lines starts no earlier than the first of those lines. -/
theorem factsFrom_ge {b : Nat} : ∀ (st : Models.GhaUses.State) (ls : List (Nat × List Char)),
    (∀ p ∈ ls, b ≤ p.1) → ∀ f ∈ Models.GhaUses.factsFrom st ls, b ≤ f.span.start := by
  intro st ls
  induction ls generalizing st with
  | nil => intro _ f hf; simp [Models.GhaUses.factsFrom] at hf
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    intro hls f hf
    rcases hs : Models.GhaUses.step st line with ⟨st', r⟩
    rw [Models.GhaUses.factsFrom_step hs] at hf
    rcases List.mem_append.1 hf with hf | hf
    · cases r with
      | none => simp at hf
      | some u =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hf
        subst hf
        have h1 : b ≤ o := hls _ List.mem_cons_self
        show b ≤ o + String.utf8Len u.pre
        omega
    · exact ih st' (fun p hp => hls p (List.mem_cons_of_mem _ hp)) f hf

/-- Facts read from lines in increasing byte order start in strictly increasing order. -/
theorem factsFrom_pairwise : ∀ (st : Models.GhaUses.State) (ls : List (Nat × List Char)),
    ls.Pairwise (fun p q : Nat × List Char => p.1 + String.utf8Len p.2 < q.1) →
      (Models.GhaUses.factsFrom st ls).Pairwise
        (fun f g => f.span.start < g.span.start) := by
  intro st ls
  induction ls generalizing st with
  | nil => intro _; simp [Models.GhaUses.factsFrom]
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    intro hls
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hls
    rcases hs : Models.GhaUses.step st line with ⟨st', r⟩
    rw [Models.GhaUses.factsFrom_step hs]
    have hrest := ih st' htail
    cases r with
    | none => simpa using hrest
    | some u =>
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
      refine List.Pairwise.cons ?_ hrest
      intro g hg
      have hu := Models.GhaUses.step_anchor hs
      have hg' := factsFrom_ge (b := o + String.utf8Len line + 1) st' rest
        (fun p hp => by
          have h3 : o + String.utf8Len line < p.1 := hhead p hp
          omega) g hg
      have hlen : String.utf8Len line =
          String.utf8Len u.pre + String.utf8Len u.name + String.utf8Len u.post := by
        rw [hu]
        simp only [String.utf8Len_append]
      show o + String.utf8Len u.pre < g.span.start
      omega

theorem anchored : Mitos.Anchored extractor := by
  intro s
  refine ⟨Mitos.InFileOrder.of_lt ?_, fun f hf => Models.GhaUses.facts_anchored hf⟩
  exact factsFrom_pairwise Models.GhaUses.State.empty (Mitos.lines s.toList)
    (lines_go_pairwise s.toList 0 [])

theorem sound : Mitos.SoundWrt Models.GhaUses.model extractor :=
  fun _ _ h => Models.GhaUses.reads_iff.2 h

theorem complete : Mitos.CompleteWrt Models.GhaUses.model extractor :=
  fun _ f h => ⟨f, Models.GhaUses.reads_iff.1 h, rfl, rfl⟩

end GhaUses
