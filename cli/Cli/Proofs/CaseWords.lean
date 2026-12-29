module

public import Cli.Case.Words
import all Cli.Case.Words

public section

/-!
# No other word gets through

`accepted` is about the text of a case and not about how the check cuts it into words.
-/

namespace Cli.Case

/-- `w` is a word that stands between `a` and `b`: a run of letters, digits and `_` that goes on to neither side. -/
structure Whole (a w b : List Char) : Prop where
  some : w ≠ []
  word : ∀ c ∈ w, wordChar c
  before : ∀ c ∈ a.getLast?, wordChar c = false
  after : ∀ c ∈ b.head?, wordChar c = false

private theorem words_ne (cs : List Char) : words cs ≠ [] := by
  cases cs with
  | nil => simp [words]
  | cons c cs => unfold words; split <;> (try split) <;> simp

private theorem words_start {w b : List Char} (hw : ∀ c ∈ w, wordChar c) (hb : ∀ c ∈ b.head?, wordChar c = false) :
    ∃ ws, words (w ++ b) = w :: ws := by
  induction w with
  | nil =>
    cases b with
    | nil => exact ⟨[], rfl⟩
    | cons c b => exact ⟨words b, by simp [words, hb c (by simp)]⟩
  | cons c w ih =>
    obtain ⟨ws, h⟩ := ih fun c hc => hw c (by simp [hc])
    exact ⟨ws, by simp [words, hw c (by simp), h]⟩

/-- What comes after the first word stays, whatever is put before it. -/
private theorem tail_words {w : List Char} {cs : List Char} (c : Char) (h : w ∈ (words cs).tail) : w ∈ (words (c :: cs)).tail := by
  unfold words
  split
  · split
    · next hs => simpa [hs] using h
    · next hs => exact absurd hs (words_ne cs)
  · exact List.mem_of_mem_tail h

private theorem mem_tail {a w b : List Char} (h : Whole a w b) (ha : a ≠ []) : w ∈ (words (a ++ (w ++ b))).tail := by
  induction a with
  | nil => exact absurd rfl ha
  | cons c a ih =>
    cases a with
    | nil =>
      obtain ⟨ws, hs⟩ := words_start h.word h.after
      simp [words, h.before c (by simp), hs]
    | cons d a => exact tail_words c (ih ⟨h.some, h.word, by simpa using h.before, h.after⟩ (by simp))

/-- Each whole word of a text is one of its `words`. -/
theorem mem_words {a w b : List Char} (h : Whole a w b) : w ∈ words (a ++ (w ++ b)) := by
  cases a with
  | nil => obtain ⟨ws, hs⟩ := words_start h.word h.after; simp [hs]
  | cons c a => exact List.mem_of_mem_tail (mem_tail h (by simp))

private theorem line_accepted {extra : String → Bool} {fs : List File} {f : File} {l : String} (h : refused extra fs = []) (hf : f ∈ fs)
    (hl : l ∈ f.path :: f.lines) : ∃ at_, refusedIn extra at_ l = [] := by
  simp only [refused, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  exact ⟨_, h.2 f hf (_, i) (List.mem_zipIdx_iff_getElem?.2 (by simp))⟩

/-- **A case that is accepted has no word that is neither made up nor public,** wherever in a path or in a line it stands. -/
theorem accepted {extra : String → Bool} {fs : List File} {f : File} {l : String} {a w b : List Char} (h : refused extra fs = []) (hf : f ∈ fs)
    (hl : l ∈ f.path :: f.lines) (hs : l.toList = a ++ (w ++ b)) (hw : Whole a w b) :
    madeUp w ∨ number w ∨ String.ofList w ∈ publicWords ∨ extra (String.ofList w) := by
  obtain ⟨_, hr⟩ := line_accepted h hf hl
  simp only [refusedIn, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hr
  have := hr.2 w (hs ▸ mem_words hw)
  have hn := hw.some
  simp_all [allowed]
  grind

/-- And no sign that is not on a plain keyboard. -/
theorem accepted_plain {extra : String → Bool} {fs : List File} {f : File} {l : String} {c : Char} (h : refused extra fs = []) (hf : f ∈ fs)
    (hl : l ∈ f.path :: f.lines) (hc : c ∈ l.toList) : plain c := by
  obtain ⟨_, hr⟩ := line_accepted h hf hl
  simp only [refusedIn, List.append_eq_nil_iff] at hr
  have := hr.1
  simp_all

end Cli.Case
