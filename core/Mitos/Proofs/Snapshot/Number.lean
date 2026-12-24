module

public import Mitos.Core.Snapshot.Version
public import Mitos.Impl.Snapshot
public import Mitos.Proofs.JsonText.Write
public import Mitos.Proofs.Snapshot.Lines
import Mathlib.Data.List.Induction

public section

/-! `Impl.Snapshot.number` finds exactly the number that a file has after a given start. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot

/-! ## The bytes of a number -/

theorem digit_toNat {n : Nat} {c : Char} (hc : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h0 : '0'.val.toNat = 48 := by decide
  have h9 : '9'.val.toNat = 57 := by decide
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt32.le_iff_toNat_le, h0, h9] at hd
  exact hd

@[expose] def digitByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

theorem digitByte_toNat {c : Char} (h : c.toNat ≤ 57) : (digitByte c).toNat = c.toNat := by
  simp only [digitByte, UInt8.toNat_ofNat']
  omega

theorem repr_bytes (n : Nat) : bytes (toString n) = (Nat.toDigits 10 n).map digitByte := by
  have h : bytes (toString n) = (Nat.toDigits 10 n).flatMap String.utf8EncodeChar := by
    simp [bytes, toString, Nat.repr_eq_ofList_toDigits, List.utf8Encode, List.flatMap]
  rw [h, List.map_eq_flatMap]
  refine List.flatMap_congr fun c hc => ?_
  have hv : c.val.toNat ≤ 0x7f := Nat.le_trans (digit_toNat hc).2 (by decide)
  unfold String.utf8EncodeChar
  dsimp only
  rw [ite_eq_left hv]
  rfl

theorem repr_isDigit (n : Nat) : ∀ x ∈ bytes (toString n), isDigit x = true := by
  intro x hx
  rw [repr_bytes] at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := digit_toNat hc
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    digitByte_toNat h2, UInt8.reduceToNat]
  exact ⟨h1, h2⟩

theorem repr_ne_nil (n : Nat) : bytes (toString n) ≠ [] := by
  rw [repr_bytes]
  exact fun h => Nat.toDigits_ne_nil (List.map_eq_nil_iff.1 h)

theorem repr_head {n : Nat} (h : (bytes (toString n)).head? = some 48) : n = 0 := by
  rw [repr_bytes, List.head?_map, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  have hm := (digit_toNat (List.mem_of_mem_head? hc)).2
  have := digitByte_toNat hm
  rw [h] at this
  refine JsonText.toDigits_head n (hc.trans (congrArg some ?_))
  exact Char.ext (UInt32.toNat_inj.1 this.symm)

theorem repr_zero : bytes (toString 0) = [48] := by
  rw [repr_bytes, Nat.toDigits_zero]
  decide

theorem repr_length {n : Nat} : (bytes (toString n)).length ≤ 16 ↔ n < 10 ^ 16 := by
  rw [repr_bytes, List.length_map, Nat.length_toDigits_le_iff (by decide) (by decide)]

theorem digitsValue_repr (n : Nat) : digitsValue (bytes (toString n)) = n := by
  have key : ∀ (cs : List Char) (a : Nat), (∀ c ∈ cs, c.toNat ≤ 57) →
      (cs.map digitByte).foldl (fun n d => 10 * n + (d.toNat - 48)) a = Nat.ofDigitChars 10 cs a := by
    intro cs
    induction cs with
    | nil => intro a _; simp
    | cons c cs ih =>
      intro a h
      rw [List.map_cons, List.foldl_cons, ih _ fun x hx => h x (List.mem_cons_of_mem _ hx),
        digitByte_toNat (h c List.mem_cons_self), Nat.ofDigitChars_cons]
      rfl
  rw [repr_bytes, digitsValue, key _ _ fun c hc => (digit_toNat hc).2,
    Nat.ofDigitChars_toDigits (by decide) (by decide)]

/-- Digits with no zero before others are those of a number. -/
theorem exists_repr (ds : List UInt8) (hd : ∀ d ∈ ds, isDigit d = true) (hn : ds ≠ [])
    (hz : ds.head? = some 48 → ds.length = 1) : ∃ n : Nat, bytes (toString n) = ds := by
  induction ds using List.reverseRecOn with
  | nil => exact absurd rfl hn
  | append_singleton init d ih =>
    have h := hd d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat] at h
    have hk : d.toNat - 48 < 10 := by omega
    have hb : digitByte (Nat.digitChar (d.toNat - 48)) = d := by
      apply UInt8.toNat_inj.1
      have := Nat.toNat_digitChar_of_lt_ten hk
      rw [digitByte_toNat (by omega), this]
      omega
    cases init with
    | nil =>
      exact ⟨d.toNat - 48, by rw [repr_bytes, Nat.toDigits_of_lt_base hk]; simp [hb]⟩
    | cons x init =>
      have hx : x ≠ 48 := fun e => by simpa using hz (by simp [e])
      obtain ⟨m, hm⟩ := ih (fun y hy => hd y (by simp at hy ⊢; tauto)) (by simp)
        (fun e => absurd (Option.some.inj e) hx)
      have hp : 0 < m := Nat.pos_of_ne_zero fun e => by
        rw [e, repr_zero] at hm
        exact hx (List.cons.inj hm).1.symm
      refine ⟨10 * m + (d.toNat - 48), ?_⟩
      rw [repr_bytes, ← Nat.toDigits_append_toDigits (by decide) hp hk, List.map_append,
        ← repr_bytes, hm, Nat.toDigits_of_lt_base hk]
      simp [hb]

/-! ## Its place in the file -/

theorem digitsEnd_eq {b : ByteArray} {post : List UInt8} (hp : ∀ x ∈ post.head?, isDigit x = false) :
    ∀ {ds pre : List UInt8}, (∀ d ∈ ds, isDigit d = true) → b.data.toList = pre ++ (ds ++ post) →
      digitsEnd b pre.length = pre.length + ds.length
  | [], pre, _, h => by
    cases post with
    | nil =>
      have : b.size = pre.length := by rw [size_eq, h]; simp
      unfold digitsEnd
      simp [this]
    | cons x post =>
      obtain ⟨hi, hx⟩ := getElem_of_toList h
      unfold digitsEnd
      simp [hi, hx, hp x rfl]
  | d :: ds, pre, hd, h => by
    obtain ⟨hi, hx⟩ := getElem_of_toList h
    have := digitsEnd_eq (b := b) hp (ds := ds) (pre := pre ++ [d])
      (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simp [h])
    unfold digitsEnd
    simp only [hi, hx, dite_true, hd d List.mem_cons_self, ite_true]
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    rw [Nat.zero_add] at this
    rw [this]; omega

theorem startsWith_iff {cs b : ByteArray} :
    startsWith cs b = true ↔ ∃ r, b.data.toList = cs.data.toList ++ r := by
  rw [startsWith, beq_iff_eq]
  constructor
  · intro h
    refine ⟨b.data.toList.drop cs.size, ?_⟩
    have := congrArg (·.data.toList) h
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero] at this
    rw [← this, List.take_append_drop]
  · rintro ⟨r, h⟩
    refine ByteArray.ext (Array.toList_inj.1 ?_)
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero, h, size_eq]
    simp

theorem endsWith_iff {cs b : ByteArray} :
    endsWith cs b = true ↔ ∃ l, b.data.toList = l ++ cs.data.toList := by
  have he : (b.extract (b.size - cs.size) b.size).data.toList =
      b.data.toList.drop (b.size - cs.size) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by rw [List.length_drop, ← size_eq]; exact Nat.le_refl _)
  rw [endsWith, beq_iff_eq]
  constructor
  · intro h
    have e : cs.data.toList = b.data.toList.drop (b.size - cs.size) :=
      (congrArg (·.data.toList) h).symm.trans he
    exact ⟨b.data.toList.take (b.size - cs.size), by rw [e, List.take_append_drop]⟩
  · rintro ⟨l, h⟩
    refine ByteArray.ext (Array.toList_inj.1 ?_)
    have : b.size - cs.size = l.length := by rw [size_eq, h, size_eq cs]; simp
    rw [he, this, h, List.drop_left]

/-- The file starts with `cs`, the number `n` and one of the bytes `ends`. -/
@[expose] def At (cs : ByteArray) (ends : List UInt8) (n : Nat) (b : ByteArray) : Prop :=
  ∃ x ∈ ends, ∃ r, b.data.toList = cs.data.toList ++ (bytes (toString n) ++ x :: r)

theorem number_of_at {cs b : ByteArray} {ends : List UInt8} (he : ∀ x ∈ ends, isDigit x = false)
    {n : Nat} (h : At cs ends n b) :
    number cs ends b = some (if n ≤ Query.maxNumber then some n else none) := by
  obtain ⟨x, hx, r, h⟩ := h
  have hlen : 0 < (bytes (toString n)).length := List.length_pos_iff.2 (repr_ne_nil n)
  have hend : digitsEnd b cs.size = cs.size + (bytes (toString n)).length := by
    rw [size_eq cs]
    exact digitsEnd_eq (post := x :: r) (by simpa using he x hx) (repr_isDigit n) h
  have hs : startsWith cs b = true := startsWith_iff.2 ⟨_, h⟩
  have hat : b[cs.size + (bytes (toString n)).length]? = some x := by
    obtain ⟨hi, e⟩ := getElem_of_toList (b := b) (l := cs.data.toList ++ bytes (toString n))
      (by rw [h, List.append_assoc])
    simp only [List.length_append, ← size_eq] at hi e
    rw [getElem?_pos b _ hi, e]
  have hz : b[cs.size]? ≠ some 48 ∨ (bytes (toString n)).length = 1 := by
    by_cases e : n = 0
    · exact .inr (by rw [e, repr_zero]; rfl)
    · refine .inl fun h48 => e (repr_head ?_)
      cases hd : bytes (toString n) with
      | nil => exact absurd hd (repr_ne_nil n)
      | cons y ys =>
        obtain ⟨hi, e'⟩ := getElem_of_toList (b := b) (l := cs.data.toList) (x := y)
          (r := ys ++ x :: r) (by rw [h, hd]; rfl)
        rw [← size_eq] at hi
        rw [getElem?_pos b _ hi] at h48
        simp only [← size_eq] at e'
        rw [e'] at h48
        exact h48
  have hv : (b.extract cs.size (cs.size + (bytes (toString n)).length)).data.toList =
      bytes (toString n) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, h,
      size_eq cs, List.drop_left, Nat.add_sub_cancel_left, List.take_left]
  unfold number
  dsimp only
  rw [hend, ite_eq_left ⟨hs, by omega, hz.imp_right (by omega), by rw [hat]; simp [hx]⟩]
  split
  · rw [hv, digitsValue_repr]
  · next hbig =>
    have : ¬ n < 10 ^ 16 := fun hlt => hbig (by have := repr_length.2 hlt; omega)
    have : ¬ n ≤ Query.maxNumber := by
      simp only [Query.maxNumber]
      omega
    rw [ite_eq_right this]

theorem at_of_number {cs b : ByteArray} {ends : List UInt8} {o : Option Nat}
    (h : number cs ends b = some o) : ∃ n, At cs ends n b := by
  unfold number at h
  dsimp only at h
  split at h
  case isFalse => cases h
  next hc =>
  obtain ⟨hs, hlt, hz, hx⟩ := hc
  obtain ⟨t, ht⟩ := startsWith_iff.1 hs
  have hd : ∀ d ∈ t.takeWhile isDigit, isDigit d = true := List.all_eq_true.1 List.all_takeWhile
  have hp : ∀ x ∈ (t.dropWhile isDigit).head?, isDigit x = false := by
    intro x hx
    simpa using List.head?_dropWhile_not isDigit t |> fun h => by simp_all
  have hend : digitsEnd b cs.size = cs.size + (t.takeWhile isDigit).length := by
    rw [size_eq cs]
    exact digitsEnd_eq hp hd (by rw [ht, List.takeWhile_append_dropWhile])
  rw [hend] at hlt hz hx
  have hne : t.takeWhile isDigit ≠ [] := by
    intro e
    simp [e] at hlt
  obtain ⟨n, hn⟩ := exists_repr _ hd hne fun h48 => by
    refine (hz.resolve_left fun h => h ?_) |> fun h => by omega
    cases hw : t.takeWhile isDigit with
    | nil => exact absurd hw hne
    | cons y ys =>
      rw [hw] at h48
      obtain ⟨hi, e⟩ := getElem_of_toList (b := b) (l := cs.data.toList) (x := y)
        (r := ys ++ t.dropWhile isDigit)
        (by rw [ht, ← List.cons_append, ← hw, List.takeWhile_append_dropWhile])
      simp only [← size_eq] at hi e
      rw [getElem?_pos b _ hi, e]
      exact h48
  cases hr : t.dropWhile isDigit with
  | nil =>
    have hsz : b.size = cs.size + (t.takeWhile isDigit).length := by
      have h := List.takeWhile_append_dropWhile (p := isDigit) (l := t)
      rw [hr, List.append_nil] at h
      rw [h, size_eq, ht, List.length_append, ← size_eq]
    rw [getElem?_neg b _ (by omega)] at hx
    simp at hx
  | cons x r =>
    have hb : b.data.toList = cs.data.toList ++ (bytes (toString n) ++ x :: r) := by
      rw [ht, hn, ← hr, List.takeWhile_append_dropWhile]
    obtain ⟨hi, e⟩ := getElem_of_toList (b := b) (l := cs.data.toList ++ bytes (toString n))
      (by rw [hb, List.append_assoc])
    simp only [List.length_append, ← size_eq, hn] at hi e
    rw [getElem?_pos b _ hi, e] at hx
    exact ⟨n, x, by simpa using hx, r, hb⟩

end Mitos.Proofs.Snapshot
