module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
import all Init.Data.List.SplitOn.Basic

@[expose] public section

/-!
`core/MitosTable.lean`: the reader of the tab-separated table files that gate 7 (`MitosGate.Corpus`)
and the runner (`MitosRun.Tables`) both read, in one place (#1118). It sits in core's package, as
its own library outside the spec, because `run/` requires only `mitos-core`
(`MitosGate.RunBoundary`) and the gate imports no `Mitos.*` module (`MitosGate.Imports`).

`table_eq_ok_iff` says what the reader accepts: a file is read as `rows` exactly when it is
`render header rows`, byte for byte, with no row twice and every row `n` cells free of tabs and
newlines. `tableMin_eq_ok_iff` says the same of a file whose rows have at least `n` cells.
-/

namespace MitosTable

/-- `List.splitOn` on the characters, which the kernel reduces, so a `decide` fixture can read a
table. -/
def splitStr (sep : Char) (s : String) : List String :=
  (s.toList.splitOn sep).map String.ofList

theorem sep_not_mem_split (sep : Char) (cs : List Char) :
    ∀ p ∈ cs.splitOn sep, sep ∉ p := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨q, qs, h⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil sep cs)
    rw [List.splitOn_cons_eq_ite_modifyHead, h]
    rw [h] at ih
    split <;> simp_all [Ne.symm]

/-- The rows of a table file: the header line exactly, then rows of tab-separated cells whose number
`width` allows (`want` says which it is), each line ending in a newline, no line twice. -/
def tableOf (header : String) (width : Nat → Bool) (want text : String) :
    Except String (List (List String)) :=
  match splitStr '\n' text with
  | [] => .error "the file is empty"
  | h :: rest =>
    if h != header then .error s!"the first line is not `{header}`"
    else if rest.getLast? != some "" then .error "the file does not end in a newline"
    else
      let rows := rest.dropLast
      match rows.find? (fun l => !width (splitStr '\t' l).length) with
      | some l => .error s!"the line `{l}` has {(splitStr '\t' l).length} cells, not {want}"
      | none => if rows.Nodup then .ok (rows.map (splitStr '\t')) else .error "a line appears twice"

/-- `tableOf` with rows of exactly `n` cells. An empty line has one cell, so it fails the count. -/
def table (header : String) (n : Nat) (text : String) : Except String (List (List String)) :=
  tableOf header (· == n) (toString n) text

/-- `tableOf` with rows of at least `n` cells. An empty line fails the count when `n` is over 1. -/
def tableMin (header : String) (n : Nat) (text : String) : Except String (List (List String)) :=
  tableOf header (n ≤ ·) s!"{n} or more" text

def render (header : String) (rows : List (List String)) : String :=
  header ++ "\n" ++ String.join (rows.map fun r => "\t".intercalate r ++ "\n")

theorem not_mem_intercalate {α : Type} {x : α} {sep : List α} {ls : List (List α)}
    (hs : x ∉ sep) (hl : ∀ l ∈ ls, x ∉ l) : x ∉ sep.intercalate ls := by
  induction ls with
  | nil => simp [List.intercalate_nil]
  | cons l tl ih =>
    by_cases ht : tl = []
    · subst ht; simpa [List.intercalate_singleton] using hl l (by simp)
    · rw [List.intercalate_cons_of_ne_nil ht]
      simp only [List.mem_append, not_or]
      exact ⟨⟨hl l (by simp), hs⟩, ih fun l' hl' => hl l' (by simp [hl'])⟩

theorem mem_intercalate_of_mem {α : Type} {x : α} {sep l : List α} {ls : List (List α)}
    (hl : l ∈ ls) (hx : x ∈ l) : x ∈ sep.intercalate ls := by
  induction ls with
  | nil => simp at hl
  | cons l' tl ih =>
    by_cases ht : tl = []
    · subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      simpa [List.intercalate_singleton] using hx
    · rw [List.intercalate_cons_of_ne_nil ht]
      rcases List.mem_cons.mp hl with rfl | h
      · simp [hx]
      · simp [ih h]

theorem splitOn_terminated {sep : Char} {ls : List (List Char)} (h : ∀ l ∈ ls, sep ∉ l) :
    (ls.flatMap (· ++ [sep])).splitOn sep = ls ++ [[]] := by
  induction ls with
  | nil => simp
  | cons l tl ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
    rw [List.splitOn_append_cons_self_of_not_mem (h l (by simp)), List.nil_append,
      ih (fun l' hl' => h l' (by simp [hl']))]

theorem intercalate_terminated {sep : Char} (a : List Char) (bs : List (List Char)) :
    [sep].intercalate (a :: (bs ++ [[]])) = a ++ sep :: bs.flatMap (· ++ [sep]) := by
  induction bs generalizing a with
  | nil => simp [List.intercalate_cons_cons]
  | cons b bs ih =>
    rw [List.cons_append, List.intercalate_cons_cons, ih]
    simp

theorem splitStr_intercalate {r : List String} (hr : r ≠ []) (ht : ∀ c ∈ r, '\t' ∉ c.toList) :
    splitStr '\t' ("\t".intercalate r) = r := by
  unfold splitStr
  rw [String.toList_intercalate, show "\t".toList = ['\t'] from rfl,
    List.splitOn_intercalate _ (by simpa using ht) (by simpa using hr)]
  simp [Function.comp_def]

theorem intercalate_splitStr (l : String) : "\t".intercalate (splitStr '\t' l) = l := by
  apply String.toList_inj.mp
  simp [splitStr, Function.comp_def, show "\t".toList = ['\t'] from rfl]

theorem line_splitStr (l : String) :
    ['\t'].intercalate ((splitStr '\t' l).map String.toList) = l.toList := by
  simp [splitStr, Function.comp_def]

theorem ofList_line (r : List String) :
    String.ofList (['\t'].intercalate (r.map String.toList)) = "\t".intercalate r := by
  apply String.toList_inj.mp
  simp [show "\t".toList = ['\t'] from rfl]

theorem toList_render (header : String) (rows : List (List String)) :
    (render header rows).toList =
      header.toList ++ '\n' :: (rows.map fun r => ("\t".intercalate r).toList).flatMap (· ++ ['\n']) := by
  simp [render, String.toList_join, List.flatMap_map]

theorem tableOf_eq_ok_iff {header want text : String} {width : Nat → Bool}
    {rows : List (List String)} (hh : '\n' ∉ header.toList) (hn : width 0 = false) :
    tableOf header width want text = .ok rows ↔
      text = render header rows ∧ rows.Nodup ∧
        ∀ r ∈ rows, width r.length = true ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList := by
  constructor
  · intro h
    unfold tableOf at h
    cases hsplit : splitStr '\n' text with
    | nil => rw [hsplit] at h; cases h
    | cons hd rest =>
      rw [hsplit] at h
      simp only at h
      by_cases hhd : (hd != header) = true
      · simp [hhd] at h
      have hhd : hd = header := by simpa using hhd
      by_cases hl : (rest.getLast? != some "") = true
      · simp [hhd, hl] at h
      have hl : rest.getLast? = some "" := by simpa using hl
      cases hf : rest.dropLast.find? (fun l => !width (splitStr '\t' l).length) with
      | some l => simp [hhd, hl, hf] at h
      | none =>
        by_cases hnd : rest.dropLast.Nodup
        · simp [hhd, hl, hf, hnd] at h
          have e : (List.map (splitStr '\t') rest).dropLast = rest.dropLast.map (splitStr '\t') := by
            simp
          rw [e] at h
          subst h
          have hrest : rest = rest.dropLast ++ [""] :=
            (List.dropLast_append_getLast? _ (by simp [hl])).symm
          have hL : text.toList.splitOn '\n' = (hd :: rest).map String.toList := by
            have := congrArg (List.map String.toList) hsplit
            simpa [splitStr, Function.comp_def] using this
          have hpieces : ∀ l ∈ rest.dropLast, '\n' ∉ l.toList := by
            intro l hl'
            have : l.toList ∈ text.toList.splitOn '\n' := by
              rw [hL]; exact List.mem_map.mpr ⟨l, List.mem_cons_of_mem _ (List.dropLast_subset _ hl'), rfl⟩
            exact sep_not_mem_split _ _ _ this
          refine ⟨?_, ?_, ?_⟩
          · apply String.toList_inj.mp
            rw [toList_render, ← List.intercalate_splitOn (xs := text.toList) '\n', hL, hrest]
            simp only [List.map_cons, List.map_append, List.map_nil, String.toList_empty, hhd]
            rw [intercalate_terminated]
            simp [Function.comp_def, line_splitStr]
          · refine hnd.map_on ?_
            intro x _ y _ hxy
            rw [← intercalate_splitStr x, ← intercalate_splitStr y, hxy]
          · intro r hr
            obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hr
            have hlen := List.find?_eq_none.mp hf l hl'
            refine ⟨by simpa using hlen, fun c hc => ?_⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
            refine ⟨by simpa using sep_not_mem_split '\t' l.toList p hp, ?_⟩
            intro hx
            apply hpieces l hl'
            rw [← List.intercalate_splitOn (xs := l.toList) '\t']
            exact mem_intercalate_of_mem hp (by simpa using hx)
        · simp [hhd, hl, hf, hnd] at h
  · rintro ⟨rfl, hnd, hrows⟩
    have hline : ∀ r ∈ rows, '\n' ∉ ("\t".intercalate r).toList := by
      intro r hr
      rw [String.toList_intercalate]
      exact not_mem_intercalate (by decide) (by
        intro l hl
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
        exact ((hrows r hr).2 c hc).2)
    have hsplit : splitStr '\n' (render header rows) =
        header :: (rows.map ("\t".intercalate ·) ++ [""]) := by
      unfold splitStr
      rw [toList_render, List.splitOn_append_cons_self_of_not_mem hh,
        splitOn_terminated (by simpa using hline)]
      simp [Function.comp_def, ofList_line]
    have hback : ∀ r ∈ rows, splitStr '\t' ("\t".intercalate r) = r := fun r hr =>
      splitStr_intercalate (by
        intro h0; have := (hrows r hr).1; rw [h0] at this; simp [hn] at this)
        (fun c hc => ((hrows r hr).2 c hc).1)
    have hfind : (rows.map ("\t".intercalate ·)).find?
        (fun l => !width (splitStr '\t' l).length) = none := by
      rw [List.find?_eq_none]
      intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      simp [hback r hr, (hrows r hr).1]
    have hnd' : (rows.map ("\t".intercalate ·)).Nodup := by
      refine hnd.map_on ?_
      intro x hx y hy hxy
      rw [← hback x hx, ← hback y hy, hxy]
    have hmap : (rows.map ("\t".intercalate ·)).map (splitStr '\t') = rows := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id rows]
      exact List.map_congr_left fun r hr => hback r hr
    unfold tableOf
    rw [hsplit]
    simp [hfind, hnd', hmap]

theorem table_eq_ok_iff {header text : String} {n : Nat} {rows : List (List String)}
    (hh : '\n' ∉ header.toList) (hn : 0 < n) :
    table header n text = .ok rows ↔
      text = render header rows ∧ rows.Nodup ∧
        ∀ r ∈ rows, r.length = n ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList := by
  unfold table
  rw [tableOf_eq_ok_iff hh (by simp; omega)]
  simp only [beq_iff_eq]

theorem tableMin_eq_ok_iff {header text : String} {n : Nat} {rows : List (List String)}
    (hh : '\n' ∉ header.toList) (hn : 0 < n) :
    tableMin header n text = .ok rows ↔
      text = render header rows ∧ rows.Nodup ∧
        ∀ r ∈ rows, n ≤ r.length ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList := by
  unfold tableMin
  rw [tableOf_eq_ok_iff hh (by simp; omega)]
  simp only [decide_eq_true_eq]

def exampleHeader : String := "# case\tfact kind\tidentity kind\tkey"

example : (table exampleHeader 4 (exampleHeader ++ "\ndeps\trequires\ttoy\tleft-pad\n")).toOption =
    some [["deps", "requires", "toy", "left-pad"]] := by decide
example : (table exampleHeader 4 (exampleHeader ++ "\ndeps\trequires\ttoy\tleft-pad")).toOption
    = none := by decide
example : (table exampleHeader 4 (exampleHeader ++ "\n\n")).toOption = none := by decide
example : (table exampleHeader 4
    (exampleHeader ++ "\na\trequires\ttoy\tk\na\trequires\ttoy\tk\n")).toOption = none := by decide
example : (table exampleHeader 4 "# case\tkind\n").toOption = none := by decide
example : (table "# a\tb" 2 "# a\tb\n").toOption = some [] := by decide
example : (tableMin "# a\tb" 2 "# a\tb\nx\ty\nx\ty\tz\n").toOption =
    some [["x", "y"], ["x", "y", "z"]] := by decide
example : (tableMin "# a\tb" 2 "# a\tb\nx\n").toOption = none := by decide

end MitosTable
