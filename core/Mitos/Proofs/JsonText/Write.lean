module

public import Mitos.Impl.JsonText
import Init.Data.String.Lemmas.Iterate

@[expose] public section

namespace Mitos.Proofs.JsonText

open Mitos.JsonText Mitos.Impl.JsonText

/-! ## Fits -/

theorem distinct_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (as : List α) (seen : Std.HashSet α),
      distinct seen as = true ↔ as.Nodup ∧ ∀ a ∈ as, a ∉ seen
  | [], seen => by simp [distinct]
  | a :: as, seen => by
    have ha : (!seen.contains a) = true ↔ a ∉ seen := by
      rw [← Std.HashSet.contains_iff_mem]; simp
    rw [distinct, Bool.and_eq_true, ha, distinct_iff as, List.nodup_cons, List.forall_mem_cons]
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or]
    constructor
    · rintro ⟨h, hn, hs⟩
      exact ⟨⟨fun hk => (hs a hk).1 rfl, hn⟩, h, fun x hx => (hs x hx).2⟩
    · rintro ⟨⟨hk, hn⟩, h, hs⟩
      exact ⟨h, hn, fun x hx => ⟨fun e => hk (e ▸ hx), hs x hx⟩⟩

mutual
theorem fits_iff (m : Nat) : ∀ (d : Nat) (v : Value), fits m d v = true ↔ FitsAt m d v
  | d, .bool b => by cases d <;> simp only [fits, true_iff] <;> exact .bool
  | d, .num n => by cases d <;> simp only [fits, decide_eq_true_eq] <;>
      exact ⟨.num, fun h => by cases h; assumption⟩
  | d, .str s => by cases d <;> simp only [fits, true_iff] <;> exact .str
  | 0, .arr xs => by simp only [fits, Bool.false_eq_true, false_iff]; intro h; cases h
  | 0, .obj ms => by simp only [fits, Bool.false_eq_true, false_iff]; intro h; cases h
  | d + 1, .arr xs => by
    rw [fits, fitsItems_iff m d xs]
    exact ⟨.arr, fun h => by cases h; assumption⟩
  | d + 1, .obj ms => by
    rw [fits, Bool.and_eq_true, distinct_iff, fitsMembers_iff m d ms]
    exact ⟨fun h => .obj h.1.1 h.2, fun h => by cases h; exact ⟨⟨by assumption, by simp⟩, by assumption⟩⟩
theorem fitsItems_iff (m d : Nat) : ∀ xs : List Value,
    fits.items m d xs = true ↔ ∀ x ∈ xs, FitsAt m d x
  | [] => by simp [fits.items]
  | x :: xs => by simp [fits.items, fits_iff m d x, fitsItems_iff m d xs]
theorem fitsMembers_iff (m d : Nat) : ∀ ms : List (String × Value),
    fits.members m d ms = true ↔ ∀ p ∈ ms, FitsAt m d p.2
  | [] => by simp [fits.members]
  | (k, x) :: ms => by
    simp only [fits.members, Bool.and_eq_true, fits_iff m d x, fitsMembers_iff m d ms,
      List.forall_mem_cons]
end

/-! ## The writer writes the encoding -/

theorem putChar_toList (acc : String) (c : Char) :
    (putChar acc c).toList = acc.toList ++ escape c := by
  unfold putChar escape
  repeat' split
  all_goals simp [String.toList_append, String.toList_push]

theorem foldl_putChar (cs : List Char) : ∀ acc : String,
    (cs.foldl putChar acc).toList = acc.toList ++ cs.flatMap escape := by
  induction cs with
  | nil => simp
  | cons c cs ih => intro acc; simp [ih, putChar_toList, List.append_assoc]

theorem putString_toList (acc s : String) : (putString acc s).toList = acc.toList ++ quoted s := by
  simp [putString, String.foldl_eq_foldl_toList, foldl_putChar, quoted, String.toList_push]

mutual
theorem put_toList : ∀ (v : Value) (acc : String), (put acc v).toList = acc.toList ++ canonical v
  | .bool true, acc | .bool false, acc => by simp [put, canonical]
  | .num n, acc => by simp [put, canonical]
  | .str s, acc => by simp [put, canonical, putString_toList]
  | .arr xs, acc => by simp [put, canonical, putItems_toList xs, String.toList_push]
  | .obj ms, acc => by simp [put, canonical, putMembers_toList ms, String.toList_push]
theorem putItems_toList : ∀ (xs : List Value) (acc : String),
    (put.items acc xs).toList = acc.toList ++ canonicalItems xs
  | [], acc => by simp [put.items, canonicalItems]
  | [x], acc => by simp [put.items, canonicalItems, put_toList x]
  | x :: y :: xs, acc => by
    simp [put.items, canonicalItems, put_toList x, putItems_toList (y :: xs), String.toList_push]
theorem putMembers_toList : ∀ (ms : List (String × Value)) (acc : String),
    (put.members acc ms).toList = acc.toList ++ canonicalMembers ms
  | [], acc => by simp [put.members, canonicalMembers]
  | [(k, x)], acc => by
    simp [put.members, canonicalMembers, put_toList x, putString_toList, String.toList_push]
  | (k, x) :: m :: ms, acc => by
    simp [put.members, canonicalMembers, put_toList x, putString_toList,
      putMembers_toList (m :: ms), String.toList_push]
end

theorem json_write_exact : WriteExact write := by
  intro lim v b
  have e : (put "" v).push '\n' = String.ofList (canonical v ++ ['\n']) := by
    rw [← String.toList_inj]; simp [put_toList, String.toList_push]
  unfold write encoding Value.Fits
  rw [e, ← fits_iff]
  by_cases h : fits lim.nat lim.depth v = true
  · rw [ite_eq_left h, Option.some.injEq]; exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
  · rw [ite_eq_right h]; exact ⟨nofun, fun e => absurd e.1 h⟩

/-! ## The encoding is a JSON text of the value -/

theorem hexVal_hexDigit (n : Nat) : hexVal (hexDigit n) = some (n % 16) := by
  have : ∀ k < 16, hexVal (hexDigit k) = some k := by decide
  have h := this _ (Nat.mod_lt n (by decide))
  rwa [show hexDigit (n % 16) = hexDigit n by simp [hexDigit]] at h

theorem escape_text (c : Char) : CharText c (escape c) := by
  unfold escape
  split
  · next h => subst h; exact .quote
  split
  · next h => subst h; exact .backslash
  split
  · next h => subst h; exact .lineFeed
  split
  · next h => subst h; exact .carriageReturn
  split
  · next h => subst h; exact .tab
  split
  · next hc =>
    have hlt : c.toNat < 256 := by simp [isControl] at hc; omega
    refine .hex ?_
    have := Hex4.mk (a := '0') (b := '0') (w := 0) (x := 0) (by decide) (by decide)
      (hexVal_hexDigit (c.toNat / 16)) (hexVal_hexDigit c.toNat)
    have e : 0 * 4096 + 0 * 256 + c.toNat / 16 % 16 * 16 + c.toNat % 16 = c.toNat := by omega
    rwa [e] at this
  · next h1 h2 _ _ _ hc =>
    refine .raw ?_ h1 h2
    simp [isControl] at hc; omega

theorem quoted_text (s : String) : StrText s (quoted s) := by
  refine .mk ?_
  induction s.toList with
  | nil => exact .nil
  | cons c cs ih => exact .cons (escape_text c) ih

/-- No digit string but `0` starts with a zero. The pinned libraries do not state this. -/
theorem toDigits_head (n : Nat) (h : (Nat.toDigits 10 n).head? = some '0') : n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 10
    · rw [Nat.toDigits_of_lt_base hn] at h
      have : ∀ k < 10, some (Nat.digitChar k) = some '0' → k = 0 := by
        intro k hk; match k, hk with
        | 0, _ => simp
        | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp
      exact this n hn (by simpa using h)
    · rw [Nat.toDigits_of_base_le (by decide) (by omega),
        List.head?_append, Option.or_of_isSome (by simp [Nat.toDigits_ne_nil])] at h
      have := ih (n / 10) (by omega) h
      omega

theorem toDigits_text (n : Nat) : IntText n (Nat.toDigits 10 n) := by
  refine ⟨Nat.toDigits_ne_nil, fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc,
    fun h => ?_, Nat.ofDigitChars_ten_toDigits⟩
  rw [toDigits_head n h]; exact Nat.toDigits_zero 10

theorem ws_nil : Ws [] := by simp [Ws]

mutual
theorem canonical_text : ∀ v : Value, Text v (canonical v)
  | .bool true => by rw [canonical]; exact .true
  | .bool false => by rw [canonical]; exact .false
  | .num n => by rw [canonical]; exact .num (toDigits_text n)
  | .str s => by rw [canonical]; exact .str (quoted_text s)
  | .arr xs => by
    rw [canonical]
    by_cases h : xs = []
    · subst h; simpa [canonicalItems] using Text.arrNil ws_nil
    · exact .arr (items_text xs h)
  | .obj ms => by
    rw [canonical]
    by_cases h : ms = []
    · subst h; simpa [canonicalMembers] using Text.objNil ws_nil
    · exact .obj (members_text ms h)
theorem items_text : ∀ xs : List Value, xs ≠ [] → Items xs (canonicalItems xs)
  | [], h => absurd rfl h
  | [x], _ => by simpa [canonicalItems] using Items.one ws_nil (canonical_text x) ws_nil
  | x :: y :: xs, _ => by
    simpa [canonicalItems] using
      Items.cons ws_nil (canonical_text x) ws_nil (items_text (y :: xs) (by simp))
theorem members_text : ∀ ms : List (String × Value), ms ≠ [] → Members ms (canonicalMembers ms)
  | [], h => absurd rfl h
  | [(k, x)], _ => by
    simpa [canonicalMembers] using
      Members.one ws_nil (quoted_text k) ws_nil ws_nil (canonical_text x) ws_nil
  | (k, x) :: m :: ms, _ => by
    simpa [canonicalMembers] using
      Members.cons ws_nil (quoted_text k) ws_nil ws_nil (canonical_text x) ws_nil
        (members_text (m :: ms) (by simp))
end

theorem encoding_denotes (v : Value) : Denotes v (encoding v) :=
  ⟨[], canonical v, ['\n'], ws_nil, canonical_text v, by simp [Ws], by
    simp only [encoding, List.nil_append, String.toUTF8_eq_toByteArray, String.toByteArray_ofList]⟩

theorem json_write_valid : WriteValid write := fun lim v b h => by
  rw [((json_write_exact lim v b).1 h).2]; exact encoding_denotes v

end Mitos.Proofs.JsonText
