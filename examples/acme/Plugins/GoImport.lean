module

public import Mitos.Core
public import Models.GoImport

public section

/-!
# The GoImport plugin

One pass over the model's tokens (`Models.GoLex.tokens`). At position `j` the scan knows whether
an import group is open, that is, whether some earlier `import (` has no `)` after its `(` and
before `j` (`Open`). A string literal at `j` is an import path when the token before it is
`import`, when the two before it are `import` and an alias, or when a group is open
(`path_iff`), which is the model's `ImportPath`. The flag for `j + 1` comes from the flag for `j`
and the tokens at `j - 1` and `j` (`open_succ`), so the pass is linear in the tokens.
-/

namespace GoImport

open Models.GoLex (Token tokens lex step step_spec)

abbrev Entry : Type := Models.GoImport.Entry

/-- `import` just before `j`. -/
def direct (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import")

/-- `import` and an alias just before `j`. -/
def aliased (a : Array Token) : Nat → Bool
  | 0 => false
  | 1 => false
  | i + 2 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any Models.GoImport.Token.isAlias

/-- `import` at `j - 1` and `(` at `j`: a group opens after `j`. -/
def opens (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any (Token.isPunct '(')

/-- The paths at positions `j` and later, with `op` the flag of an open group at `j`. -/
def scan (a : Array Token) (j : Nat) (op : Bool) : List Entry :=
  if h : j < a.size then
    let t := a[j]
    (if t.isString && (direct a j || aliased a j || op) then
      (Models.GoImport.Token.path? t).toList else []) ++
      scan a (j + 1) (opens a j || (op && !t.isPunct ')'))
  else []
termination_by a.size - j

def extractor : Mitos.Extractor where
  run s := (scan (tokens s.toList).toArray 0 false).map Models.GoImport.fact

/-- An import group is open at `j`: an `import (` before `j` with no `)` between its `(` and `j`. -/
def Open (ts : List Token) (j : Nat) : Prop :=
  ∃ i, i + 1 < j ∧ ts[i]?.any (Token.isWord "import") = true ∧
    ts[i + 1]?.any (Token.isPunct '(') = true ∧
    ∀ k, i + 1 < k → k < j → ts[k]?.any (Token.isPunct ')') = false

theorem open_zero (ts : List Token) : ¬ Open ts 0 := by
  rintro ⟨i, h, -⟩
  omega

theorem opens_open {ts : List Token} {j : Nat} (h : opens ts.toArray j = true) :
    Open ts (j + 1) := by
  cases j with
  | zero => simp [opens] at h
  | succ i =>
    simp only [opens, List.getElem?_toArray, Bool.and_eq_true] at h
    exact ⟨i, by omega, h.1, h.2, fun k h1 h2 => by omega⟩

theorem open_succ (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    (opens ts.toArray j || (op && !(ts.toArray[j]'(by simpa using hj)).isPunct ')')) = true ↔
      Open ts (j + 1) := by
  simp only [List.getElem_toArray]
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  cases hc : ts[j].isPunct ')' with
  | true =>
    simp only [Bool.not_true, Bool.and_false, Bool.or_false]
    constructor
    · exact opens_open
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · have := hno j h (by omega)
        rw [hget] at this
        simp [hc] at this
      · have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, hop]
    constructor
    · rintro (ho | ⟨i, hi, himp, hpar, hno⟩)
      · exact opens_open ho
      · refine ⟨i, by omega, himp, hpar, fun k h1 h2 => ?_⟩
        rcases Nat.lt_or_ge k j with h | h
        · exact hno k h1 h
        · have : k = j := by omega
          subst this
          rw [hget]
          exact hc
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact Or.inr ⟨i, h, himp, hpar, fun k h1 h2 => hno k h1 (by omega)⟩
      · left
        have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]

theorem not_punct_of_string {t : Token} {c : Char} (h : t.isString = true) :
    t.isPunct c = false := by
  unfold Token.isString at h
  unfold Token.isPunct
  cases hk : t.kind <;> simp_all

/-- The scan's test at `j` is the model's `ImportPath`. -/
theorem path_iff (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    Models.GoImport.ImportPath ts j ↔
      (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) = true := by
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, hop]
  constructor
  · rintro ⟨hstr, i, hi, himp, hcase⟩
    rw [hget] at hstr
    have hstr' : ts[j].isString = true := hstr
    refine ⟨hstr', ?_⟩
    rcases hcase with rfl | ⟨rfl, hal⟩ | ⟨hpar, hno⟩
    · left; left
      simp only [direct, List.getElem?_toArray]
      exact himp
    · left; right
      simp only [aliased, List.getElem?_toArray, himp, hal, Bool.and_self]
    · right
      refine ⟨i, ?_, himp, hpar, fun k h1 h2 => hno k h2 h1⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact h
      · exfalso
        have : j = i + 1 := by omega
        subst this
        rw [hget] at hpar
        have hp : ts[i + 1].isPunct '(' = true := hpar
        rw [not_punct_of_string hstr'] at hp
        exact Bool.false_ne_true hp
  · rintro ⟨hstr, (hd | ha) | ho⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [direct] at hd
      | succ i =>
        simp only [direct, List.getElem?_toArray] at hd
        exact ⟨i, by omega, hd, Or.inl rfl⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [aliased] at ha
      | succ j =>
        cases j with
        | zero => simp [aliased] at ha
        | succ i =>
          simp only [aliased, List.getElem?_toArray, Bool.and_eq_true] at ha
          exact ⟨i, by omega, ha.1, Or.inr (Or.inl ⟨rfl, ha.2⟩)⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      obtain ⟨i, hi, himp, hpar, hno⟩ := ho
      exact ⟨i, by omega, himp, Or.inr (Or.inr ⟨hpar, fun k h2 h1 => hno k h1 h2⟩)⟩

/-- The paths the scan gives from `j` on are those of the import paths at `j` and later. -/
theorem mem_scan (ts : List Token) (j : Nat) (op : Bool) (hop : op = true ↔ Open ts j)
    (e : Entry) :
    e ∈ scan ts.toArray j op ↔
      ∃ i, j ≤ i ∧ i < ts.length ∧ Models.GoImport.ImportPath ts i ∧
        ts[i]?.bind Models.GoImport.Token.path? = some e := by
  rw [scan]
  split
  · rename_i hj
    have hj' : j < ts.length := by simpa using hj
    rw [List.mem_append, mem_scan ts (j + 1) _ (open_succ ts j hj' op hop) e]
    simp only [List.getElem_toArray]
    have hb : ts[j]?.bind Models.GoImport.Token.path? = Models.GoImport.Token.path? ts[j] := by
      simp [List.getElem?_eq_getElem hj']
    have hhere : e ∈ (if (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op))
          then (Models.GoImport.Token.path? ts[j]).toList else []) ↔
        Models.GoImport.ImportPath ts j ∧ ts[j]?.bind Models.GoImport.Token.path? = some e := by
      rw [path_iff ts j hj' op hop, hb]
      by_cases hc : (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) = true
      · rw [if_pos hc]
        cases Models.GoImport.Token.path? ts[j] <;> simp [hc, eq_comm]
      · rw [if_neg hc]
        simp [hc]
    rw [hhere]
    constructor
    · rintro (⟨hp, he⟩ | ⟨i, hi, hl, hp, he⟩)
      · exact ⟨j, Nat.le_refl _, hj', hp, he⟩
      · exact ⟨i, by omega, hl, hp, he⟩
    · rintro ⟨i, hi, hl, hp, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl ⟨hp, he⟩
      · exact Or.inr ⟨i, hi, hl, hp, he⟩
  · rename_i hj
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨i, hi, hl, -⟩
    simp at hj
    omega
termination_by ts.length - j

theorem path?_start {t : Token} {e : Entry} (h : Models.GoImport.Token.path? t = some e) :
    e.1 = t.start + 1 := by
  unfold Models.GoImport.Token.path? at h
  cases hp : t.plain? with
  | none => simp [hp] at h
  | some oe =>
    obtain ⟨o, p⟩ := oe
    have ho : o = t.start + 1 := by
      unfold Token.plain? at hp
      split at hp <;> (try split at hp) <;> simp_all
    rw [hp] at h
    simp only at h
    split at h
    · simp at h
    · cases h
      exact ho

theorem mem_scan_index (a : Array Token) (j : Nat) (op : Bool) (e : Entry)
    (h : e ∈ scan a j op) :
    ∃ i, ∃ hi : i < a.size, j ≤ i ∧ Models.GoImport.Token.path? a[i] = some e := by
  rw [scan] at h
  split at h
  · rename_i hj
    rcases List.mem_append.1 h with h | h
    · refine ⟨j, hj, Nat.le_refl _, ?_⟩
      split at h
      · cases hp : Models.GoImport.Token.path? a[j] <;> simp_all
      · simp at h
    · obtain ⟨i, hi, hji, he⟩ := mem_scan_index a (j + 1) _ e h
      exact ⟨i, hi, by omega, he⟩
  · simp at h
termination_by a.size - j

theorem scan_sorted (a : Array Token)
    (hs : ∀ i k (hi : i < a.size) (hk : k < a.size), i < k → a[i].start < a[k].start)
    (j : Nat) (op : Bool) : (scan a j op).Pairwise (fun e f => e.1 < f.1) := by
  rw [scan]
  split
  · rename_i hj
    rw [List.pairwise_append]
    refine ⟨?_, scan_sorted a hs (j + 1) _, ?_⟩
    · split
      · cases Models.GoImport.Token.path? a[j] <;> simp
      · simp
    · intro e he f hf
      have h1 : e.1 = a[j].start + 1 := by
        split at he
        · cases hp : Models.GoImport.Token.path? a[j] with
          | none => simp [hp] at he
          | some x =>
            simp [hp] at he
            subst he
            exact path?_start hp
        · simp at he
      obtain ⟨i, hi, hji, hf'⟩ := mem_scan_index a (j + 1) _ f hf
      have := hs j i hj hi (by omega)
      rw [h1, path?_start hf']
      omega
  · simp
termination_by a.size - j

theorem utf8Len_pos {cs : List Char} (h : cs ≠ []) : 0 < Mitos.utf8Len cs := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs =>
    rw [Mitos.utf8Len_cons]
    have := c.utf8Size_pos
    omega

theorem lex_go_sorted (n : Nat) (cs : List Char) (start : Nat) :
    (∀ t ∈ lex.go n cs start, start ≤ t.start) ∧
      (lex.go n cs start).Pairwise (fun t u => t.start < u.start) := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lex.go]
    | cons c cs =>
      have hs := step_spec (c :: cs) (by simp)
      rcases hstep : step (c :: cs) with ⟨k, text, rest⟩
      rw [hstep] at hs
      have hne : text ≠ [] := hs.2
      have hpos := utf8Len_pos hne
      obtain ⟨h1, h2⟩ := ih rest (start + Mitos.utf8Len text)
      rw [lex.go, hstep]
      cases k with
      | none =>
        exact ⟨fun t ht => by have := h1 t ht; omega, h2⟩
      | some kind =>
        refine ⟨fun t ht => ?_, List.Pairwise.cons (fun t ht => ?_) h2⟩
        · rcases List.mem_cons.1 ht with rfl | ht
          · exact Nat.le_refl _
          · have := h1 t ht
            omega
        · have := h1 t ht
          show start < t.start
          omega

theorem tokens_sorted (cs : List Char) :
    (tokens cs).Pairwise (fun t u => t.start < u.start) := by
  unfold tokens lex
  exact List.Pairwise.sublist List.filter_sublist (lex_go_sorted _ cs 0).2

theorem sound : Mitos.SoundWrt Models.GoImport.model extractor := by
  intro s f hf
  have hf' : f ∈ (scan (tokens s.toList).toArray 0 false).map Models.GoImport.fact := hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf'
  obtain ⟨i, -, hl, hp, he⟩ :=
    (mem_scan (tokens s.toList) 0 false (by simp [open_zero]) e).1 he
  exact (⟨e, ⟨i, hl, hp, he⟩, rfl⟩ : ∃ e', Models.GoImport.Imports s.toList e' ∧
    Models.GoImport.fact e = Models.GoImport.fact e')

theorem complete : Mitos.CompleteWrt Models.GoImport.model extractor := by
  intro s f hf
  obtain ⟨e, ⟨i, hl, hp, he⟩, rfl⟩ := hf
  refine ⟨Models.GoImport.fact e, ?_, rfl, rfl⟩
  show Models.GoImport.fact e ∈ (scan (tokens s.toList).toArray 0 false).map Models.GoImport.fact
  exact List.mem_map.2
    ⟨e, (mem_scan _ 0 false (by simp [open_zero]) e).2 ⟨i, Nat.zero_le _, hl, hp, he⟩, rfl⟩

theorem anchored : Mitos.Anchored extractor := by
  intro s
  refine ⟨?_, fun f hf => Models.GoImport.holds_anchored (sound s f hf)⟩
  apply Mitos.InFileOrder.of_lt
  show ((scan (tokens s.toList).toArray 0 false).map Models.GoImport.fact).Pairwise _
  rw [List.pairwise_map]
  have hs : ∀ i k (hi : i < (tokens s.toList).toArray.size)
      (hk : k < (tokens s.toList).toArray.size), i < k →
      (tokens s.toList).toArray[i].start < (tokens s.toList).toArray[k].start := by
    intro i k hi hk hik
    simp only [List.getElem_toArray]
    exact List.pairwise_iff_getElem.1 (tokens_sorted s.toList) i k (by simpa using hi)
      (by simpa using hk) hik
  exact (scan_sorted _ hs 0 false).imp fun h => by simpa [Models.GoImport.fact] using h

end GoImport
