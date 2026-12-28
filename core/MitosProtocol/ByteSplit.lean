module

public import Init.Data.List.SplitOn.Lemmas
import Std.Internal.ForIn.Lemmas
import Std.WP

@[expose] public section

/-!
Splitting bytes at a separator. The runner and the gate both read listings that end each entry
with a NUL, and the gate reads a tab before each path. A path need not be UTF-8, so the bytes are
split before they are decoded. The theorems state each result with `List.splitOn`.
-/
namespace MitosProtocol.ByteSplit

/-- The pieces of `bytes` between the bytes equal to `sep`. There is always one more piece than
there are separators, so the piece after a trailing separator is empty. -/
def split (sep : UInt8) (bytes : ByteArray) : List ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut start := 0
  for i in [0:bytes.size] do
    if bytes[i]! == sep then
      out := out.push (bytes.extract start i)
      start := i + 1
  return (out.push (bytes.extract start bytes.size)).toList

/-- The bytes before and after the first `sep`. -/
def splitFirst (sep : UInt8) (bytes : ByteArray) : Option (ByteArray × ByteArray) := Id.run do
  for i in [0:bytes.size] do
    if bytes[i]! == sep then
      return some (bytes.extract 0 i, bytes.extract (i + 1) bytes.size)
  return none

/-- The index a loop over `[0:n]` reads after the indices `pref`. -/
private theorem range_cut {n cur : Nat} {pref suff : List Nat}
    (h : ForIn.toList [:n] = pref ++ cur :: suff) : cur = pref.length ∧ pref.length < n := by
  simp only [Std.Internal.ForIn.toList_range] at h
  have hl := congrArg List.length h
  have hc := congrArg (·[pref.length]?) h
  simp at hl hc
  grind

private theorem drop_eq {bytes : ByteArray} {i : Nat} (h : i < bytes.size) :
    bytes.data.toList.drop i = bytes[i]! :: bytes.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), getElem!_pos bytes i h]
  simp [ByteArray.getElem_eq_getElem_data]

private theorem extract_succ {bytes : ByteArray} {start i : Nat} (hs : start ≤ i)
    (h : i < bytes.size) : (bytes.extract start (i + 1)).data.toList =
      (bytes.extract start i).data.toList ++ [bytes[i]!] := by
  rw [ByteArray.extract_eq_extract_append_extract i hs (Nat.le_succ i), ByteArray.extract_add_one h,
    getElem!_pos bytes i h]
  simp

/-- The loop of `split` after `k` bytes. The pieces so far, then the split of the unread bytes with
the open piece put back in front, are the split of all the bytes. It is a definition so that `vcgen`
leaves it whole: Lean 4.37 and 4.38 take a bare `∧` apart in different ways. -/
private def SplitAt (sep : UInt8) (bytes : ByteArray) (k : Nat) (out : Array ByteArray)
    (start : Nat) : Prop :=
  start ≤ k ∧ out.toList.map (·.data.toList) ++
    List.splitOnPPrepend (· == sep) (bytes.data.toList.drop k)
      (bytes.extract start k).data.toList.reverse = bytes.data.toList.splitOn sep

private theorem SplitAt.init (sep : UInt8) (bytes : ByteArray) : SplitAt sep bytes 0 #[] 0 := by
  simp [SplitAt, List.splitOn_eq_splitOnP]

private theorem SplitAt.finish {sep : UInt8} {bytes : ByteArray} {out : Array ByteArray}
    {start : Nat} (inv : SplitAt sep bytes (ForIn.toList [:bytes.size]).length out start) :
    (out.push (bytes.extract start bytes.size)).toList.map (·.data.toList) =
      bytes.data.toList.splitOn sep := by
  have := inv.2
  rw [Std.Internal.ForIn.toList_range, List.length_range',
    List.drop_eq_nil_of_le (by simp)] at this
  simpa using this

private theorem SplitAt.hit {sep : UInt8} {bytes : ByteArray} {out : Array ByteArray}
    {start cur : Nat} {pref suff : List Nat} (inv : SplitAt sep bytes pref.length out start)
    (cut : ForIn.toList [:bytes.size] = pref ++ cur :: suff) (hsep : (bytes[cur]! == sep) = true) :
    SplitAt sep bytes (pref ++ [cur]).length (out.push (bytes.extract start cur)) (cur + 1) := by
  obtain ⟨rfl, hlt⟩ := range_cut cut
  refine ⟨by simp, ?_⟩
  rw [← inv.2, drop_eq hlt, List.splitOnPPrepend_cons_pos (p := (· == sep)) hsep]
  simp

private theorem SplitAt.miss {sep : UInt8} {bytes : ByteArray} {out : Array ByteArray}
    {start cur : Nat} {pref suff : List Nat} (inv : SplitAt sep bytes pref.length out start)
    (cut : ForIn.toList [:bytes.size] = pref ++ cur :: suff)
    (hsep : ¬(bytes[cur]! == sep) = true) :
    SplitAt sep bytes (pref ++ [cur]).length out start := by
  obtain ⟨rfl, hlt⟩ := range_cut cut
  refine ⟨by have := inv.1; simp; omega, ?_⟩
  rw [← inv.2, drop_eq hlt, List.splitOnPPrepend_cons_neg (by simpa using hsep),
    List.length_append, List.length_singleton, extract_succ inv.1 hlt]
  simp

open Std.Internal.Order in
set_option experimental.vcgen true in
/-- `split` is `List.splitOn` on the bytes. -/
theorem split_eq (sep : UInt8) (bytes : ByteArray) :
    (split sep bytes).map (·.data.toList) = bytes.data.toList.splitOn sep := by
  generalize h : split sep bytes = r
  apply Std.WP.Id.of_run_eq_wp h
    (P := fun r => r.map (·.data.toList) = bytes.data.toList.splitOn sep)
  vcgen invariants
  · fun pref _ s => SplitAt sep bytes pref.length s.1 s.2
  case vc1 => exact .init sep bytes
  case vc2 => exact SplitAt.finish ‹_›
  case vc3 => exact SplitAt.hit ‹_› ‹_› ‹_›
  case vc4 => exact SplitAt.miss ‹_› ‹_› ‹_›

/-- What `splitFirst` returns, as one statement for its loop to reach. -/
private def FirstOf (sep : UInt8) (l : List UInt8) : Option (ByteArray × ByteArray) → Prop
  | none => sep ∉ l
  | some (x, y) => l = x.data.toList ++ sep :: y.data.toList ∧ sep ∉ x.data.toList

private theorem firstOf_finish {sep : UInt8} {bytes : ByteArray}
    (inv : sep ∉ bytes.data.toList.take (ForIn.toList [:bytes.size]).length) :
    FirstOf sep bytes.data.toList none := by
  simpa [Std.Internal.ForIn.toList_range, List.take_of_length_le, FirstOf] using inv

private theorem firstOf_hit {sep : UInt8} {bytes : ByteArray} {cur : Nat} {pref suff : List Nat}
    (inv : sep ∉ bytes.data.toList.take pref.length)
    (cut : ForIn.toList [:bytes.size] = pref ++ cur :: suff) (hsep : (bytes[cur]! == sep) = true) :
    FirstOf sep bytes.data.toList
      (some (bytes.extract 0 cur, bytes.extract (cur + 1) bytes.size)) := by
  obtain ⟨rfl, hlt⟩ := range_cut cut
  have hd := drop_eq hlt
  rw [beq_iff_eq.1 hsep] at hd
  refine ⟨?_, by simpa using inv⟩
  conv => lhs; rw [← List.take_append_drop _ bytes.data.toList, hd]
  simp [List.take_of_length_le]

private theorem firstOf_miss {sep : UInt8} {bytes : ByteArray} {cur : Nat} {pref suff : List Nat}
    (inv : sep ∉ bytes.data.toList.take pref.length)
    (cut : ForIn.toList [:bytes.size] = pref ++ cur :: suff)
    (hsep : ¬(bytes[cur]! == sep) = true) :
    sep ∉ bytes.data.toList.take (pref ++ [cur]).length := by
  obtain ⟨rfl, hlt⟩ := range_cut cut
  have hd := drop_eq hlt
  grind

open Std.Internal.Order in
set_option experimental.vcgen true in
private theorem splitFirst_firstOf (sep : UInt8) (bytes : ByteArray) :
    FirstOf sep bytes.data.toList (splitFirst sep bytes) := by
  generalize h : splitFirst sep bytes = r
  apply Std.WP.Id.of_run_eq_wp h (P := FirstOf sep bytes.data.toList)
  -- Lean 4.37 keeps the early return in the loop's state `s`. Lean 4.38 sends it straight to the
  -- goal, so `s` has no `s.1`, the second form applies and there is one goal fewer.
  vcgen invariants
  · by first
      | exact fun pref suff s => match s.1 with
          | none => sep ∉ bytes.data.toList.take pref.length
          | some r => suff = [] ∧ FirstOf sep bytes.data.toList r
      | exact fun pref _ _ => sep ∉ bytes.data.toList.take pref.length
  all_goals grind [firstOf_finish, firstOf_hit, firstOf_miss]

theorem splitFirst_eq_none_iff {sep : UInt8} {bytes : ByteArray} :
    splitFirst sep bytes = none ↔ sep ∉ bytes.data.toList := by
  have h := splitFirst_firstOf sep bytes
  cases hr : splitFirst sep bytes <;> simp_all [FirstOf]

/-- `splitFirst` is the head of `List.splitOn`, and the bytes whose split is its tail. -/
theorem splitOn_eq_splitFirst (sep : UInt8) (bytes : ByteArray) :
    bytes.data.toList.splitOn sep = match splitFirst sep bytes with
      | none => [bytes.data.toList]
      | some (x, y) => x.data.toList :: y.data.toList.splitOn sep := by
  have h := splitFirst_firstOf sep bytes
  split <;> rename_i hr <;> rw [hr] at h
  · exact List.splitOn_eq_singleton h
  · rw [h.1, List.splitOn_append_cons_of_beq _ _ (by simp), List.splitOn_eq_singleton h.2]
    rfl

theorem splitFirst_eq_some_iff {sep : UInt8} {bytes x y : ByteArray} :
    splitFirst sep bytes = some (x, y) ↔
      bytes.data.toList = x.data.toList ++ sep :: y.data.toList ∧ sep ∉ x.data.toList := by
  refine ⟨fun h => by simpa [h, FirstOf] using splitFirst_firstOf sep bytes, fun ⟨h, hx⟩ => ?_⟩
  have hs := splitOn_eq_splitFirst sep bytes
  have hf := splitFirst_firstOf sep bytes
  rw [h, List.splitOn_append_cons_of_beq _ _ (by simp), List.splitOn_eq_singleton hx] at hs
  cases hr : splitFirst sep bytes with
  | none => simp [hr, FirstOf, h] at hf
  | some p =>
    obtain ⟨x', y'⟩ := p
    simp only [hr, FirstOf, h, List.singleton_append, List.cons.injEq] at hs hf
    have hy := hf.1
    rw [hs.1] at hy
    simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hy
    simp [ByteArray.ext_iff, ← Array.toList_inj, hs.1, hy]

end MitosProtocol.ByteSplit
