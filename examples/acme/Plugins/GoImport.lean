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
`Open`, `path_iff` and `open_succ` are in `Models.GoImportSection`, which the GoEnv plugin shares.
-/

namespace GoImport

open Models.GoLex (Token tokens)
open Models.GoImportSection

abbrev Entry : Type := Models.GoImport.Entry

/-- The alias just before `j`. -/
def aliasAt (a : Array Token) : Nat → Option Models.GoLex.Stretch
  | 0 => none
  | i + 1 => a[i]?.bind Models.GoImport.Token.alias?

/-- What the token `t` at `j` states, when it is an import path. -/
def entry? (a : Array Token) (j : Nat) (t : Token) : Option Entry :=
  (t.path?).map (⟨aliasAt a j, ·⟩)

/-- The imports at positions `j` and later, with `op` the flag of an open group at `j`. -/
def scan (a : Array Token) (j : Nat) (op : Bool) : List Entry :=
  if h : j < a.size then
    let t := a[j]
    (if t.isString && (direct a j || aliased a j || op) then
      (entry? a j t).toList else []) ++
      scan a (j + 1) (opens a j || (op && !t.isPunct ')'))
  else []
termination_by a.size - j

def extractor : Mitos.Extractor where
  run s := (scan (tokens s.toList).toArray 0 false).map Models.GoImport.observation

/-- The imports the scan gives from `j` on are those of the import paths at `j` and later. -/
theorem mem_scan (ts : List Token) (j : Nat) (op : Bool) (hop : op = true ↔ Open ts j)
    (e : Entry) :
    e ∈ scan ts.toArray j op ↔
      ∃ i, j ≤ i ∧ i < ts.length ∧ ImportPath ts i ∧
        Models.GoImport.entryAt ts i = some e := by
  rw [scan]
  split
  · rename_i hj
    have hj' : j < ts.length := by simpa using hj
    rw [List.mem_append, mem_scan ts (j + 1) _ (open_succ ts j hj' op hop) e]
    simp only [List.getElem_toArray]
    have hb : Models.GoImport.entryAt ts j = entry? ts.toArray j ts[j] := by
      cases j <;> simp [Models.GoImport.entryAt, entry?, aliasAt, Models.GoImport.aliasAt,
        List.getElem?_eq_getElem hj']
    have hhere : e ∈ (if (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op))
          then (entry? ts.toArray j ts[j]).toList else []) ↔
        ImportPath ts j ∧ Models.GoImport.entryAt ts j = some e := by
      rw [path_iff ts j hj' op hop, hb]
      by_cases hc : (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) = true
      · rw [ite_eq_left hc]
        cases entry? ts.toArray j ts[j] <;> simp [hc, eq_comm]
      · rw [ite_eq_right hc]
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

theorem entry?_start {a : Array Token} {j : Nat} {t : Token} {e : Entry}
    (h : entry? a j t = some e) : e.path.1 = t.start + 1 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Models.GoLex.path?_start hp

theorem mem_scan_index (a : Array Token) (j : Nat) (op : Bool) (e : Entry)
    (h : e ∈ scan a j op) :
    ∃ i, ∃ hi : i < a.size, j ≤ i ∧ entry? a i a[i] = some e := by
  rw [scan] at h
  split at h
  · rename_i hj
    rcases List.mem_append.1 h with h | h
    · refine ⟨j, hj, Nat.le_refl _, ?_⟩
      split at h
      · cases hp : entry? a j a[j] <;> simp_all
      · simp at h
    · obtain ⟨i, hi, hji, he⟩ := mem_scan_index a (j + 1) _ e h
      exact ⟨i, hi, by omega, he⟩
  · simp at h
termination_by a.size - j

theorem scan_sorted (a : Array Token)
    (hs : ∀ i k (hi : i < a.size) (hk : k < a.size), i < k → a[i].start < a[k].start)
    (j : Nat) (op : Bool) : (scan a j op).Pairwise (fun e f => e.path.1 < f.path.1) := by
  rw [scan]
  split
  · rename_i hj
    rw [List.pairwise_append]
    refine ⟨?_, scan_sorted a hs (j + 1) _, ?_⟩
    · split
      · cases entry? a j a[j] <;> simp
      · simp
    · intro e he f hf
      have h1 : e.path.1 = a[j].start + 1 := by
        split at he
        · exact entry?_start (Option.mem_toList.1 he)
        · simp at he
      obtain ⟨i, hi, hji, hf'⟩ := mem_scan_index a (j + 1) _ f hf
      have := hs j i hj hi (by omega)
      rw [h1, entry?_start hf']
      omega
  · simp
termination_by a.size - j

theorem run_eq (s : String) :
    extractor.run s = (scan (tokens s.toList).toArray 0 false).map Models.GoImport.observation := by
  rw [extractor]

theorem sound : Mitos.SoundWrt Models.GoImport.model extractor := by
  intro s o ho
  rw [run_eq] at ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
  obtain ⟨i, -, hl, hp, he⟩ :=
    (mem_scan (tokens s.toList) 0 false (by simp [open_zero]) e).1 he
  exact ⟨e, ⟨i, hl, hp, he⟩, rfl⟩

theorem complete : Mitos.CompleteWrt Models.GoImport.model extractor := by
  rintro s o ⟨e, ⟨i, hl, hp, he⟩, rfl⟩
  rw [run_eq]
  exact List.mem_map.2
    ⟨e, (mem_scan _ 0 false (by simp [open_zero]) e).2 ⟨i, Nat.zero_le _, hl, hp, he⟩, rfl⟩

theorem inFileOrder (s : String) :
    (extractor.run s).Pairwise (Mitos.Before Models.GoImport.model.types) := by
  rw [run_eq, List.pairwise_map]
  have hs : ∀ i k (hi : i < (tokens s.toList).toArray.size)
      (hk : k < (tokens s.toList).toArray.size), i < k →
      (tokens s.toList).toArray[i].start < (tokens s.toList).toArray[k].start := by
    intro i k hi hk hik
    simp only [List.getElem_toArray]
    exact List.pairwise_iff_getElem.1 (Models.GoLex.tokens_sorted s.toList) i k
      (by simpa using hi) (by simpa using hk) hik
  refine (scan_sorted _ hs 0 false).imp fun {a b} h => Mitos.Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((Models.GoImport.site_observation a).symm.trans hx)
  cases Option.some.inj ((Models.GoImport.site_observation b).symm.trans hy)
  exact h

theorem anchored : Mitos.Anchored Models.GoImport.model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨e, he, rfl⟩ := sound s o ho
  exact ⟨Models.GoImport.conforms e, Models.GoImport.imports_read he⟩

end GoImport
