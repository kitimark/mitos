module

public section

/-!
# A kept file that is damaged is not used

In front of what is kept stand its length and a check sum. A file from which a line was taken out would else be a good file with fewer links in it, and
an answer would lack a user without a word.
-/

namespace Cli.Sealed

/-- One byte more. It takes two different sums, and two different bytes, to two different sums. -/
def step (h : UInt64) (x : UInt8) : UInt64 := (h ^^^ x.toUInt64) * 0x100000001b3

/-- FNV-1a, in a loop that needs no memory. -/
def sum (b : ByteArray) (i : Nat := 0) (h : UInt64 := 0xcbf29ce484222325) : UInt64 :=
  if hi : i < b.size then sum b (i + 1) (step h b[i]) else h
termination_by b.size - i

/-- The eight bytes of a number. -/
def bytes (n : UInt64) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8, (n >>> 32).toUInt8, (n >>> 40).toUInt8, (n >>> 48).toUInt8, (n >>> 56).toUInt8]

/-- What stands in front: 16 bytes. -/
def head (b : ByteArray) : ByteArray := (bytes b.size.toUInt64 ++ bytes (sum b)).toByteArray

/-- What is written for `b`. -/
def close (b : ByteArray) : ByteArray := head b ++ b

/-- What was written, or nothing if it is not the same any more. -/
def open? (c : ByteArray) : Option ByteArray :=
  let b := c.extract 16 c.size
  if c.extract 0 16 = head b then some b else none

theorem size_head (b : ByteArray) : (head b).size = 16 := by simp [head, bytes]

/-- **Only what was written is read.** A file is taken for `b` exactly if it is what `close b` wrote, byte for byte. -/
theorem open?_iff {b c : ByteArray} : open? c = some b ↔ c = close b := by
  unfold open? close
  constructor
  · intro h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [← h1, ByteArray.extract_append_extract]
    have : 16 ≤ c.size := by
      have := congrArg ByteArray.size h1
      rw [size_head, ByteArray.size_extract] at this; omega
    simp [Nat.max_eq_right this]
  · rintro rfl
    have hs := size_head b
    have h1 : (head b ++ b).extract 16 (head b ++ b).size = b :=
      ByteArray.extract_append_eq_right hs.symm (by simp)
    have h2 : (head b ++ b).extract 0 16 = head b := ByteArray.extract_append_eq_left hs.symm
    simp only [h1, h2, ite_true]

private theorem bytes_inj {n m : UInt64} (h : bytes n = bytes m) : n = m := by
  simp only [bytes, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.reduceToNat,
    Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow] at h
  have := n.toNat_lt
  have := m.toNat_lt
  apply UInt64.toNat_inj.1
  omega

private theorem head_inj {b c : ByteArray} (h : head b = head c) : b.size.toUInt64 = c.size.toUInt64 ∧ sum b = sum c := by
  have := List.append_inj (List.toByteArray_inj.1 h) (by simp [bytes])
  exact ⟨bytes_inj this.1, bytes_inj this.2⟩

private theorem sum_eq (b : ByteArray) (i : Nat) (h : UInt64) : sum b i h = (b.data.toList.drop i).foldl step h := by
  fun_induction sum b i h with
  | case1 i h hi ih =>
    have : i < b.data.toList.length := by simpa using hi
    rw [ih, List.drop_eq_getElem_cons this]
    rfl
  | case2 i h hi =>
    rw [List.drop_eq_nil_of_le (by simpa using hi)]; rfl

private theorem odd {a b : UInt64} (h : a * 0x100000001b3 = b * 0x100000001b3) : a = b := by
  have h := congrArg (· * 0xce965057aff6957b) h
  simp only [UInt64.mul_assoc] at h
  simpa using h

private theorem step_left {a b : UInt64} {x : UInt8} (h : step a x = step b x) : a = b := by
  exact (UInt64.xor_left_inj _).1 (odd h)
private theorem step_right {a : UInt64} {x y : UInt8} (h : step a x = step a y) : x = y := by
  have := congrArg UInt64.toNat ((UInt64.xor_right_inj _).1 (odd h))
  exact UInt8.toNat_inj.1 (by simpa using this)

private theorem fold_left : ∀ (l : List UInt8) {a b : UInt64}, l.foldl step a = l.foldl step b → a = b
  | [], _, _, h => h
  | _ :: l, _, _, h => step_left (fold_left l h)

private theorem same : ∀ {b d : ByteArray}, b.data.toList = d.data.toList → b = d
  | ⟨_⟩, ⟨_⟩, h => congrArg ByteArray.mk (Array.toList_inj.1 h)

/-- **One changed byte is noticed**, wherever it is. More than one is noticed too, unless two sums of 64 bits are the same by chance. That is not a theorem. -/
theorem open?_changed {b c : ByteArray} {l m : List UInt8} {x y : UInt8} (hb : (close b).data.toList = l ++ x :: m)
    (hc : c.data.toList = l ++ y :: m) (hx : x ≠ y) : open? c = none := by
  cases h : open? c with
  | none => rfl
  | some d =>
    exfalso
    have h := open?_iff.1 h
    subst h
    have sz : b.size = d.size := by
      have h1 := congrArg List.length hb
      have h2 := congrArg List.length hc
      simp [close, size_head] at h1 h2; omega
    simp only [close, ByteArray.data_append, Array.toList_append] at hb hc
    have hl (b : ByteArray) : (head b).data.toList.length = 16 := by simpa using size_head b
    by_cases hi : l.length < 16
    · -- The change is in front, so what follows is the same, and then what stands in front is the same too.
      have e : b.data.toList = d.data.toList := by
        have h1 := congrArg (List.drop 16) hb
        have h2 := congrArg (List.drop 16) hc
        rw [List.drop_left' (hl _)] at h1 h2
        rw [h1, h2]
        obtain ⟨k, hk⟩ : ∃ k, 16 - l.length = k + 1 := ⟨15 - l.length, by omega⟩
        simp [List.drop_append, hk, List.drop_eq_nil_of_le (Nat.le_of_lt hi)]
      cases same e
      exact hx (List.cons.inj (List.append_cancel_left (hb.symm.trans hc))).1
    · obtain ⟨l', hl1, hl2⟩ : ∃ l', b.data.toList = l' ++ x :: m ∧ d.data.toList = l' ++ y :: m := by
        have h1 := congrArg (List.drop 16) hb
        have h2 := congrArg (List.drop 16) hc
        rw [List.drop_left' (hl _), List.drop_append_of_le_length (by omega)] at h1 h2
        exact ⟨_, h1, h2⟩
      have e : head b = head d := by
        have h1 := congrArg (List.take 16) hb
        have h2 := congrArg (List.take 16) hc
        rw [List.take_left' (hl _), List.take_append_of_le_length (by omega)] at h1 h2
        exact same (h1.trans h2.symm)
      have := (head_inj e).2
      rw [sum_eq, sum_eq, List.drop_zero, List.drop_zero, hl1, hl2, List.foldl_append, List.foldl_append] at this
      exact hx (step_right (fold_left m this))

/-- **A file that was cut is noticed**, wherever it was cut. -/
theorem open?_cut {b : ByteArray} (hs : b.size < 2 ^ 64) {k : Nat} (hk : k < (close b).size) : open? ((close b).extract 0 k) = none := by
  cases h : open? ((close b).extract 0 k) with
  | none => rfl
  | some d =>
    exfalso
    have h := open?_iff.1 h
    have sz := congrArg ByteArray.size h
    simp only [close, ByteArray.size_extract, ByteArray.size_append, size_head] at sz hk
    have e : head b = head d := by
      have := congrArg (·.extract 0 16) h
      simp only [ByteArray.extract_extract, close] at this
      rw [ByteArray.extract_append_eq_left (size_head d).symm] at this
      rw [← this, show min (0 + 16) k = 16 by omega]
      exact (ByteArray.extract_append_eq_left (size_head b).symm).symm
    have := (head_inj e).1
    have := congrArg UInt64.toNat this
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at this
    omega

/-- info: 'Cli.Sealed.open?_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open?_changed
/-- info: 'Cli.Sealed.open?_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open?_cut

end Cli.Sealed
