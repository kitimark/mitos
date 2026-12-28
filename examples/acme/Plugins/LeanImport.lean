module

public import Mitos.Core
public import Models.LeanImport

public section

/-!
# The LeanImport plugin

`run` reads the characters of the file with the model's own reader, `Models.LeanImport.read`, and
gives the observation of each entry: the imports in file order and then the header, or one gap. The
reader is an executable definition, so the plugin has no second one.

`Models.LeanImport.entries` finds the offset of a word from the length of the file after it, so each
import costs the rest of the file. The words of a header stand one after the other with only blanks
between them. `offsets` therefore counts from each word to the next in one walk, and `offsets_eq`
proves that it gives the model's entries.

`sound` and `complete` are the definition of `Models.LeanImport.model.Holds`. `anchored` puts together
what the model proves of its entries:

- `entries_spec`: an entry has a shape that Lean allows, and the entries start one after the other;
- `conforms`: an entry of such a shape has a declared type and shape;
- `entries_read`: every field reads its text in the file;
- `site_observation`: the site of an observation is the site of its entry.
-/

namespace LeanImport

open Models.GoLex (Stretch)
open Models.LeanImport

/-! ## The offsets in one walk -/

/-- `n` and the bytes that `skip false` takes before it ends well. -/
def pastBlanks (n : Nat) : Blank → List Char → Nat
  | .code, '-' :: '-' :: rest => pastBlanks (n + 2) .line rest
  | .code, '/' :: '-' :: c :: rest =>
    if c = '-' ∨ c = '!' then n else pastBlanks (n + 2 + c.utf8Size) (.block 0) rest
  | .code, '\r' :: '\n' :: rest => pastBlanks (n + 2) .code rest
  | .code, c :: rest => if c = ' ' ∨ c = '\n' then pastBlanks (n + 1) .code rest else n
  | .line, c :: rest => pastBlanks (n + c.utf8Size) (if c = '\n' then .code else .line) rest
  | .block 0, '-' :: '/' :: rest => pastBlanks (n + 2) .code rest
  | .block (d + 1), '-' :: '/' :: rest => pastBlanks (n + 2) (.block d) rest
  | .block d, '/' :: '-' :: rest => pastBlanks (n + 2) (.block (d + 1)) rest
  | .block d, c :: rest => pastBlanks (n + c.utf8Size) (.block d) rest
  | _, [] => n

/-- The offset after a word at `n` and its blanks. -/
def pastWord (n : Nat) (w : Cut) : Nat := pastBlanks (n + String.utf8Len w.text) .code w.after

/-- A word that need not be there, at `n`, and the offset after it. -/
def optionalAt (n : Nat) : Option Cut → Option Stretch × Nat
  | none => (none, n)
  | some w => (some (n, w.text), pastWord n w)

/-- The entries of the imports from `n` on, and `last` of the offset after them. -/
def importsAt (last : Nat → Entry) (n : Nat) : List Import → List Entry
  | [] => [last n]
  | i :: is =>
    let (p, n) := optionalAt n i.public?
    let (m, n) := optionalAt n i.meta?
    let site := (n, i.site.text)
    let (a, n) := optionalAt (pastWord n i.site) i.all?
    .import p m site a (n, i.name.text) :: importsAt last (pastWord n i.name) is

/-- `entries`, with the offsets of a header's words from one walk. -/
def offsets (s : List Char) : List Entry :=
  match read s with
  | .header h =>
    let (m, n) := optionalAt (pastBlanks 0 .code s) h.module?
    let (p, n) := optionalAt n h.prelude?
    importsAt (fun n => .header (n, []) m p) n h.imports
  | .invalid at' => [.invalid (at'.stretch s)]
  | .unsupported at' => [.unsupported (at'.stretch s)]

theorem pastBlanks_eq {n : Nat} {b : Blank} {s r : List Char} (h : skip false b s = .ok r) :
    pastBlanks n b s + String.utf8Len r = n + String.utf8Len s := by
  have size : ' '.utf8Size = 1 ∧ '\n'.utf8Size = 1 ∧ '\r'.utf8Size = 1 ∧ '-'.utf8Size = 1 ∧
      '/'.utf8Size = 1 := by decide
  unfold pastBlanks
  split
  case h_2 c rest =>
    split
    · simp_all [skip]
    · rw [pastBlanks_eq (by simp_all [skip])]
      simp only [String.utf8Len_cons]
      omega
  case h_4 c rest _ _ _ =>
    split
    · rename_i hc
      have : c.utf8Size = 1 := by rcases hc with rfl | rfl <;> decide
      rw [pastBlanks_eq (by unfold skip at h; split at h <;> simp_all), String.utf8Len_cons]
      omega
    · unfold skip at h
      split at h <;> simp_all
      split at h <;> cases h
      rw [String.utf8Len_cons]
  case h_10 => rw [List.suffix_nil.1 (skip_place (.inl h))]
  all_goals
    rw [pastBlanks_eq (by simp_all [skip])]
    simp only [String.utf8Len_cons]
    omega
termination_by s.length

/-- `t` is what is left of the file `s` at the offset `n`. -/
def LeftAt (s : List Char) (n : Nat) (t : List Char) : Prop :=
  n + String.utf8Len t = String.utf8Len s

/-- The word `w`, when it is there, starts `s`, and `r` is left after its blanks. -/
def Step (s : List Char) : Option Cut → List Char → Prop
  | none, r => r = s
  | some w, r => w.place = s ∧ blanks w.after = .ok r

/-- The imports stand one after the other from `s` on, and `r` is left after them. -/
def Chain (s : List Char) : List Import → List Char → Prop
  | [], r => r = s
  | i :: is, r => ∃ s₁ s₂ s₃ s₄ s₅, Step s i.public? s₁ ∧ Step s₁ i.meta? s₂ ∧
      Step s₂ (some i.site) s₃ ∧ Step s₃ i.all? s₄ ∧ Step s₄ (some i.name) s₅ ∧ Chain s₅ is r

theorem spaced_step {s r : List Char} {w : Cut} (h : spaced s = .ok (some (w, r))) :
    Step s (some w) r := by
  refine ⟨(spaced_place.1 _ _ h).place, ?_⟩
  unfold spaced at h
  cases hw : word s with
  | error => simp [hw, bind, Except.bind] at h
  | ok v =>
    cases v with
    | none => simp [hw, bind, Except.bind, pure, Except.pure] at h
    | some v =>
      cases hb : blanks v.after with
      | error => simp [hw, hb, bind, Except.bind] at h
      | ok t =>
        simp only [hw, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hb

theorem keyword_step {k : String} {s r : List Char} {w : Option Cut}
    (h : keyword k s = .ok (w, r)) : Step s w r := by
  unfold keyword at h
  cases hs : spaced s with
  | error => simp [hs, bind, Except.bind] at h
  | ok v =>
    rcases v with _ | ⟨v, t⟩
    · simp only [hs, bind, Except.bind, pure, Except.pure] at h
      cases h
      rfl
    · simp only [hs, bind, Except.bind, pure, Except.pure] at h
      split at h <;> cases h
      · exact spaced_step hs
      · rfl

theorem name_step {s r : List Char} {w : Cut} (h : name s = .ok (w, r)) : Step s (some w) r := by
  unfold name at h
  cases hs : spaced s with
  | error => simp [hs, bind, Except.bind] at h
  | ok v =>
    rcases v with _ | ⟨v, t⟩
    · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hs, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      have hv := spaced_step hs
      repeat' split at h
      all_goals cases h
      all_goals exact hv

theorem intro_steps {s r : List Char} {p m : Option Cut} {i : Cut}
    (h : intro s = some (p, m, i, r)) :
    ∃ s₁ s₂, Step s p s₁ ∧ Step s₁ m s₂ ∧ Step s₂ (some i) r := by
  unfold intro at h
  cases hp : keyword "public" s with
  | error => simp [hp, bind, Except.bind] at h
  | ok v =>
    obtain ⟨p', s₁⟩ := v
    cases hm : keyword "meta" s₁ with
    | error => simp [hp, hm, bind, Except.bind] at h
    | ok v =>
      obtain ⟨m', s₂⟩ := v
      cases hi : keyword "import" s₂ with
      | error => simp [hp, hm, hi, bind, Except.bind] at h
      | ok v =>
        obtain ⟨_ | i', s₃⟩ := v <;>
          simp only [hp, hm, hi, bind, Except.bind, pure, Except.pure, reduceCtorEq,
            Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨s₁, s₂, keyword_step hp, keyword_step hm, keyword_step hi⟩

theorem imports_chain {n : Nat} {s r : List Char} {is : List Import}
    (h : imports n s = .ok (is, r)) : Chain s is r := by
  induction n generalizing s is with
  | zero => cases h; rfl
  | succ n ih =>
    unfold imports at h
    split at h
    · cases h; rfl
    rename_i p m i s₃ hi
    obtain ⟨s₁, s₂, h₁, h₂, h₃⟩ := intro_steps hi
    cases ha : keyword "all" s₃ with
    | error => simp [ha, bind, Except.bind] at h
    | ok v =>
      obtain ⟨a, s₄⟩ := v
      cases hx : name s₄ with
      | error => simp [ha, hx, bind, Except.bind] at h
      | ok v =>
        obtain ⟨x, s₅⟩ := v
        cases hr : imports n s₅ with
        | error => simp [ha, hx, hr, bind, Except.bind] at h
        | ok v =>
          simp only [ha, hx, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨s₁, s₂, s₃, s₄, s₅, h₁, h₂, h₃, keyword_step ha, name_step hx, ih hr⟩

theorem stretch_at {s t r : List Char} {n : Nat} {w : Cut} (hn : LeftAt s n t)
    (h : Step t (some w) r) : (n, w.text) = w.stretch s ∧ LeftAt s (pastWord n w) r := by
  obtain ⟨rfl, hb⟩ := h
  have hp := pastBlanks_eq (n := n + String.utf8Len w.text) hb
  simp only [LeftAt, Cut.place, String.utf8Len_append] at hn
  simp only [Cut.stretch, Cut.place, String.utf8Len_append, LeftAt, pastWord, Prod.mk.injEq,
    and_true]
  omega

theorem optionalAt_eq {s t r : List Char} {n : Nat} {w : Option Cut} (hn : LeftAt s n t)
    (h : Step t w r) :
    (optionalAt n w).1 = w.map (·.stretch s) ∧ LeftAt s (optionalAt n w).2 r := by
  cases w with
  | none => cases h; exact ⟨rfl, hn⟩
  | some w =>
    obtain ⟨hw, hr⟩ := stretch_at hn h
    exact ⟨congrArg some hw, hr⟩

theorem importsAt_eq {s t r : List Char} {n : Nat} {is : List Import} {last : Nat → Entry}
    (hn : LeftAt s n t) (h : Chain t is r) :
    importsAt last n is =
      is.map (·.entry s) ++ [last (String.utf8Len s - String.utf8Len r)] := by
  induction is generalizing n t with
  | nil =>
    cases h
    have : n = String.utf8Len s - String.utf8Len r := by simp only [LeftAt] at hn; omega
    rw [importsAt, this, List.map_nil, List.nil_append]
  | cons i is ih =>
    obtain ⟨s₁, s₂, s₃, s₄, s₅, hp, hm, hi, ha, hx, h⟩ := h
    obtain ⟨ep, hn⟩ := optionalAt_eq hn hp
    obtain ⟨em, hn⟩ := optionalAt_eq hn hm
    obtain ⟨ei, hn⟩ := stretch_at hn hi
    obtain ⟨ea, hn⟩ := optionalAt_eq hn ha
    obtain ⟨ex, hn⟩ := stretch_at hn hx
    simp only [importsAt, ep, em, ei, ea, ex, ih hn h, List.map_cons, List.cons_append,
      Import.entry]

theorem read_steps {s : List Char} {h : Header} (hv : Models.LeanImport.read s = .header h) :
    ∃ s₀ s₁, blanks s = .ok s₀ ∧ Step s₀ h.module? h.next ∧ Step h.next h.prelude? s₁ ∧
      Chain s₁ h.imports h.rest := by
  have hw : words s = .ok h := by
    unfold Models.LeanImport.read at hv
    split at hv
    · cases hv
    · split at hv
      · cases hv
      · split at hv <;> cases hv
        assumption
  unfold words at hw
  cases h₀ : blanks s with
  | error => simp [h₀, bind, Except.bind] at hw
  | ok s₀ =>
    cases h₁ : keyword "module" s₀ with
    | error => simp [h₀, h₁, bind, Except.bind] at hw
    | ok v =>
      obtain ⟨m, next⟩ := v
      cases h₂ : keyword "prelude" next with
      | error => simp [h₀, h₁, h₂, bind, Except.bind] at hw
      | ok v =>
        obtain ⟨p, s₁⟩ := v
        cases h₃ : imports s₁.length s₁ with
        | error => simp [h₀, h₁, h₂, h₃, bind, Except.bind] at hw
        | ok v =>
          simp only [h₀, h₁, h₂, h₃, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hw
          subst hw
          exact ⟨s₀, s₁, rfl, keyword_step h₁, keyword_step h₂, imports_chain h₃⟩

theorem offsets_eq (s : List Char) : offsets s = entries s := by
  unfold offsets entries
  cases hv : Models.LeanImport.read s with
  | invalid | unsupported => rfl
  | header h =>
    obtain ⟨s₀, s₁, h₀, hm, hp, hi⟩ := read_steps hv
    have hn : LeftAt s (pastBlanks 0 .code s) s₀ := (pastBlanks_eq h₀).trans (Nat.zero_add _)
    obtain ⟨em, hn⟩ := optionalAt_eq hn hm
    obtain ⟨ep, hn⟩ := optionalAt_eq hn hp
    simp only [importsAt_eq hn hi, em, ep, Cut.stretch, Cut.place, List.nil_append]

/-! ## The extractor -/

def extractor : Mitos.Extractor where
  run s := (offsets s.toList).map Entry.observation

theorem run_eq (s : String) : extractor.run s = (entries s.toList).map Entry.observation :=
  congrArg (List.map Entry.observation) (offsets_eq s.toList)

theorem mem_run {s : String} {o : Mitos.Observation} : o ∈ extractor.run s ↔ model.Holds s o := by
  simp only [run_eq, model, List.mem_map, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ => mem_run.1

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ => mem_run.2

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  obtain ⟨spec, sorted⟩ := entries_spec (s := s.toList)
  rw [run_eq]
  refine ⟨fun o ho => ?_, List.pairwise_map.2 (sorted.imp_of_mem fun {a b} ha hb hab => ?_)⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    exact ⟨conforms (spec e he).1, entries_read he⟩
  · refine .of_lt fun x hx y hy => ?_
    cases (site_observation (spec a ha).1).symm.trans hx
    cases (site_observation (spec b hb).1).symm.trans hy
    exact hab

end LeanImport
