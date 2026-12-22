module

public import Mitos.Core
public import Models.GoMod
public import Mathlib.Data.List.Nodup

public section

open Mitos Models.GoMod

namespace GoMod

private structure Scan where
  mode : Mode
  reversedFacts : List Fact

private def scanLine (scan : Scan) (line : Nat × List Char) : Scan :=
  match scan.mode.step line with
  | (next, reading) =>
    { mode := next, reversedFacts := (reading.entry?.map fact).toList ++ scan.reversedFacts }

def extractor : Extractor where
  run s :=
    ((lines s.toList).foldl scanLine { mode := .top, reversedFacts := [] }).reversedFacts.reverse

private theorem foldl_scanLine (ls : List (Nat × List Char)) (scan : Scan) :
    (ls.foldl scanLine scan).reversedFacts =
      (((readingsFrom scan.mode ls).filterMap fun r => r.2.entry?).map fact).reverse ++
        scan.reversedFacts := by
  induction ls generalizing scan with
  | nil => rfl
  | cons line rest ih =>
    rw [List.foldl_cons, ih]
    unfold scanLine
    rw [readingsFrom]
    rcases scan.mode.step line with ⟨next, reading⟩
    cases h : reading.entry? with
    | none =>
      simp only [h, Option.map_none, Option.toList_none, List.nil_append,
        List.filterMap_cons_none]
    | some entry =>
      simp only [h, Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
        Option.some.injEq, List.filterMap_cons_some, List.map_cons, List.reverse_cons,
        List.append_assoc]

theorem run_eq (s : String) : extractor.run s = facts s := by
  simp only [extractor, foldl_scanLine, List.append_nil, List.reverse_reverse, facts, entries,
    readings]

private theorem entry_within {mode : Mode} {o : Nat} {line : List Char} {e : Entry}
    (h : (mode.read (tokens o line)).entry? = some e) :
    o ≤ e.2.1 ∧ e.2.1 ≤ o + String.utf8Len line := by
  cases hr : mode.read (tokens o line) with
  | gives kind start path =>
    rw [hr] at h
    cases h
    obtain ⟨token, hm, ht⟩ := Mode.read_path hr
    obtain ⟨pre, post, rfl, rfl⟩ := tokens_anchor hm ht
    simp only [String.utf8Len_append]
    omega
  | _ => rw [hr] at h; cases h

private theorem readingsFrom_pairwise (mode : Mode) {ls : List (Nat × List Char)}
    (h : ls.Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1) :
    (readingsFrom mode ls).Pairwise fun a b =>
      ∀ e ∈ a.2.entry?, ∀ e' ∈ b.2.entry?, e.2.1 < e'.2.1 := by
  induction ls generalizing mode with
  | nil => exact List.Pairwise.nil
  | cons l rest ih =>
    rw [List.pairwise_cons] at h
    rw [readingsFrom]
    rcases hs : mode.step l with ⟨next, reading⟩
    have hr : reading = mode.read (tokens l.1 l.2) := by rw [← Mode.step_reading, hs]
    refine List.Pairwise.cons ?_ (ih next h.2)
    rintro ⟨o, r⟩ hb e he e' he'
    obtain ⟨before, line, hl, rfl⟩ := mem_readingsFrom hb
    rw [hr] at he
    have h1 := entry_within (Option.mem_def.1 he)
    have h2 := entry_within (Option.mem_def.1 he')
    have h3 : l.1 + String.utf8Len l.2 < o := h.1 (o, line) hl
    omega

private theorem lines_go_pairwise (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
    (lines.go s o reversedLine).Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1 := by
  induction s generalizing o reversedLine with
  | nil => exact List.pairwise_singleton _ _
  | cons c rest ih =>
    by_cases hc : c = '\n'
    · simp only [lines.go, hc, ite_true]
      refine List.Pairwise.cons (fun p hp => ?_) (ih _ [])
      obtain ⟨pre, -, -, h⟩ := lines.go_anchor rest _ [] p hp
      have := Char.utf8Size_pos '\n'
      rw [h, String.utf8Len_reverse]
      omega
    · simp only [lines.go, hc, ite_false]
      exact ih o (c :: reversedLine)

private theorem starts_lt (s : String) :
    (extractor.run s).Pairwise fun f g => f.span.start < g.span.start := by
  rw [run_eq]
  simp only [facts, entries, readings, List.pairwise_map]
  exact (readingsFrom_pairwise .top (lines_go_pairwise s.toList 0 [])).filterMap _ fun _ _ h => h

theorem inFileOrder (s : String) : InFileOrder (extractor.run s) :=
  ⟨(List.pairwise_map.2 (starts_lt s)).nodup.of_map (·.span.start), (starts_lt s).imp Nat.le_of_lt⟩

theorem sound : SoundWrt model extractor := by
  intro s f hf
  rw [run_eq] at hf
  exact hf

theorem anchored : Anchored extractor := by
  intro s
  refine ⟨inFileOrder s, fun f hf => ?_⟩
  rw [run_eq] at hf
  exact facts_anchored hf

theorem complete : CompleteWrt model extractor := by
  intro s f hf
  rw [run_eq]
  use f, hf

end GoMod
