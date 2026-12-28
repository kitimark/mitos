module

public import Mitos.Core.Snapshot.Version
public import Mitos.Impl.Snapshot

public section

/-! The reader cuts the file into the lines that the writer put there. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot

/-! ## A line ends with the only break in it -/

def IsLine (c : ByteArray) : Prop := ∃ l, c.data.toList = l ++ [10] ∧ 10 ∉ l

theorem break_of_mem {c : Char} (h : 10 ∈ String.utf8EncodeChar c) : c = '\n' := by
  have ofNat {n : Nat} (hn : n < 256) (h : 10 = UInt8.ofNat n) : n = 10 := by
    have := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat', UInt8.reduceToNat] at this
    omega
  unfold String.utf8EncodeChar at h
  dsimp only at h
  split at h
  · have hv := ofNat (by omega) (List.mem_singleton.1 h)
    exact Char.ext (UInt32.toNat_inj.1 hv)
  · repeat' split at h
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (refine Or.elim h ?_ ?_ <;> clear h <;> intro h)
      all_goals have := ofNat (by omega) h; omega

theorem encoding_isLine (v : Query.J) : IsLine (JsonText.encoding v) := by
  refine ⟨(JsonText.canonical v).flatMap String.utf8EncodeChar, ?_, fun h => ?_⟩
  · have : "\n".toByteArray.data.toList = [10] := by decide +kernel
    simp [this, JsonText.encoding, String.ofList_append, List.utf8Encode, List.flatMap]
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
    exact canonical_no_break v (break_of_mem h ▸ hc)

/-! ## The cut -/

theorem size_eq (b : ByteArray) : b.size = b.data.toList.length := Array.length_toList.symm

theorem getElem_of_toList {b : ByteArray} {l r : List UInt8} {x : UInt8}
    (h : b.data.toList = l ++ x :: r) : ∃ hi : l.length < b.size, b[l.length] = x := by
  have hs := size_eq b
  have hi : l.length < b.size := by rw [hs, h]; simp
  refine ⟨hi, ?_⟩
  have : b[l.length] = b.data.toList[l.length]'(by rw [← hs]; exact hi) := by
    simp [ByteArray.getElem_eq_getElem_data]
  rw [this]
  simp [h]

theorem lineEnd_eq {b : ByteArray} {post : List UInt8} : ∀ {l pre : List UInt8}, 10 ∉ l →
    b.data.toList = pre ++ (l ++ 10 :: post) → lineEnd b pre.length = pre.length + l.length + 1
  | [], pre, _, h => by
    obtain ⟨hi, hx⟩ := getElem_of_toList h
    unfold lineEnd
    simp [hi, hx]
  | x :: l, pre, hn, h => by
    obtain ⟨hi, hx⟩ := getElem_of_toList h
    have := lineEnd_eq (b := b) (post := post) (l := l) (pre := pre ++ [x])
      (fun h => hn (List.mem_cons_of_mem _ h)) (by simp [h])
    unfold lineEnd
    simp only [hi, hx, dite_true]
    rw [ite_eq_right fun e => hn (by simp [e])]
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    rw [Nat.zero_add] at this
    rw [this]; omega

theorem lines_eq {b : ByteArray} : ∀ {cs : List ByteArray} {pre : List UInt8},
    (∀ c ∈ cs, IsLine c) → b.data.toList = pre ++ cs.flatMap (·.data.toList) →
      Impl.Snapshot.lines b pre.length = cs
  | [], pre, _, h => by
    have : b.size = pre.length := by rw [size_eq, h]; simp
    unfold Impl.Snapshot.lines
    simp [this]
  | c :: cs, pre, hc, h => by
    obtain ⟨l, hl, hn⟩ := hc c (by simp)
    have h' : b.data.toList = pre ++ (l ++ 10 :: cs.flatMap (·.data.toList)) := by
      simp [h, hl]
    have he := lineEnd_eq hn h'
    have hs : pre.length < b.size := by
      rw [size_eq, h']; simp only [List.length_append, List.length_cons]; omega
    have ih := lines_eq (b := b) (cs := cs) (pre := pre ++ c.data.toList)
      (fun x hx => hc x (by simp [hx])) (by simp [h])
    have hp : (pre ++ c.data.toList).length = pre.length + l.length + 1 := by simp [hl]; omega
    unfold Impl.Snapshot.lines
    simp only [hs, dite_true, he]
    rw [hp] at ih
    rw [ih]
    congr 1
    apply ByteArray.ext
    apply Array.toList_inj.1
    have hd : b.data.toList = pre ++ (c.data.toList ++ cs.flatMap (·.data.toList)) := by
      simp [h]
    have hl' : c.data.toList.length = l.length + 1 := by simp [hl]
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, hd]
    rw [show pre.length + l.length + 1 - pre.length = c.data.toList.length by omega]
    simp

theorem lineEnd_le {b : ByteArray} {i : Nat} (h : i ≤ b.size) : lineEnd b i ≤ b.size := by
  fun_induction lineEnd b i with
  | case1 => omega
  | case2 i h' _ ih => exact ih h'
  | case3 => exact h

theorem lines_join (b : ByteArray) (i : Nat) (hi : i ≤ b.size) :
    (Impl.Snapshot.lines b i).foldr (· ++ ·) .empty = b.extract i b.size := by
  fun_induction Impl.Snapshot.lines b i with
  | case1 i h ih =>
    have := lt_lineEnd h
    have := lineEnd_le hi
    rw [List.foldr_cons, ih this]
    exact ByteArray.extract_append_extract .. |>.trans (by congr 1 <;> omega)
  | case2 i h => simp [show i = b.size by omega]

end Mitos.Proofs.Snapshot
