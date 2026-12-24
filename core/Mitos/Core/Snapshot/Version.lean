module

public import Mitos.Core.Snapshot.Injective
public import Mitos.Core.Snapshot.Obligation

public section

/-!
# Which version a file has

A file has at most one other version, and a snapshot that this version writes has none. So the
statements of `Obligation` ask for no two answers.
-/

namespace Mitos.Snapshot

@[expose] def bytes (cs : String) : List UInt8 := cs.toUTF8.data.toList

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]

theorem bytes_inj {a b : String} (h : bytes a = bytes b) : a = b :=
  String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 h))

theorem starts_iff {cs : String} {b : ByteArray} :
    Starts cs b ↔ ∃ r, b.data.toList = bytes cs ++ r :=
  ⟨fun ⟨r, h⟩ => ⟨r.data.toList, by simp [h, bytes]⟩,
    fun ⟨r, h⟩ => ⟨⟨r.toArray⟩, ByteArray.ext (Array.toList_inj.1 (by simp [h, bytes]))⟩⟩

theorem ends_iff {cs : String} {b : ByteArray} :
    Ends cs b ↔ ∃ l, b.data.toList = l ++ bytes cs :=
  ⟨fun ⟨r, h⟩ => ⟨r.data.toList, by simp [h, bytes]⟩,
    fun ⟨r, h⟩ => ⟨⟨r.toArray⟩, ByteArray.ext (Array.toList_inj.1 (by simp [h, bytes]))⟩⟩

/-! ## Numbers in bytes -/

def IsDigit (x : UInt8) : Prop := 48 ≤ x ∧ x ≤ 57

theorem repr_digits (n : Nat) : ∀ x ∈ bytes (toString n), IsDigit x := by
  intro x hx
  have h : bytes (toString n) = (Nat.toDigits 10 n).flatMap String.utf8EncodeChar := by
    simp [bytes, toString, Nat.repr_eq_ofList_toDigits, List.utf8Encode, List.flatMap]
  rw [h, List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h0 : '0'.val.toNat = 48 := by decide
  have h9 : '9'.val.toNat = 57 := by decide
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt32.le_iff_toNat_le, h0, h9] at hd
  have hv : c.val ≤ 127 := by rw [UInt32.le_iff_toNat_le]; exact Nat.le_trans hd.2 (by decide)
  rw [String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.2 hv), List.mem_singleton] at hx
  subst hx
  simp only [IsDigit, UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8, UInt8.reduceToNat]
  omega

theorem repr_inj {m n : Nat} (h : bytes (toString m) = bytes (toString n)) : m = n := by
  have h := bytes_inj h
  simp only [toString, Nat.repr_eq_ofList_toDigits, String.ofList_inj] at h
  rw [← Nat.ofDigitChars_toDigits (b := 10) (n := m) (by decide) (by decide), h,
    Nat.ofDigitChars_toDigits (by decide) (by decide)]

theorem digits_unique {a b r t : List UInt8} {x y : UInt8} (ha : ∀ z ∈ a, IsDigit z)
    (hb : ∀ z ∈ b, IsDigit z) (hx : ¬ IsDigit x) (hy : ¬ IsDigit y)
    (h : a ++ x :: r = b ++ y :: t) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons z b => exact absurd ((List.cons.inj h).1 ▸ hb z List.mem_cons_self) hx
  | cons w a ih =>
    cases b with
    | nil => exact absurd ((List.cons.inj h).1 ▸ ha w List.mem_cons_self) hy
    | cons z b =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [h1, ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz)) h2]

/-- A number after one text and before no digit is the only one there. -/
theorem starts_unique {cs c d : String} {m n : Nat} {b : ByteArray}
    (hc : c ∈ [",", "}"]) (hd : d ∈ [",", "}"]) (hm : Starts (cs ++ toString m ++ c) b)
    (hn : Starts (cs ++ toString n ++ d) b) : m = n := by
  obtain ⟨r, hr⟩ := starts_iff.1 hm
  obtain ⟨t, ht⟩ := starts_iff.1 hn
  have sep : ∀ e ∈ [",", "}"], ∃ x, ¬ IsDigit x ∧ bytes e = [x] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨44, by unfold IsDigit; decide, by decide +kernel⟩,
      ⟨125, by unfold IsDigit; decide, by decide +kernel⟩⟩
  obtain ⟨x, hx, ec⟩ := sep c hc
  obtain ⟨y, hy, ed⟩ := sep d hd
  simp only [bytes_append, ec, ed, List.append_assoc, List.singleton_append] at hr ht
  exact repr_inj (digits_unique (repr_digits m) (repr_digits n) hx hy
    (List.append_cancel_left (hr.symm.trans ht)))

theorem HasVersion.unique {m n : Nat} {b : ByteArray} (hm : HasVersion m b)
    (hn : HasVersion n b) : m = n := by
  obtain ⟨c, hc, hm⟩ := hm
  obtain ⟨d, hd, hn⟩ := hn
  exact starts_unique hc hd hm hn

theorem HasOldVersion.unique {m n : Nat} {b : ByteArray} (hm : HasOldVersion m b)
    (hn : HasOldVersion n b) : m = n := by
  obtain ⟨r, hr⟩ := ends_iff.1 hm
  obtain ⟨t, ht⟩ := ends_iff.1 hn
  have e : bytes "\"version\":" = bytes "\"version\"" ++ [58] := by decide +kernel
  simp only [bytes_append, ← List.append_assoc] at hr ht
  have h := congrArg List.reverse (List.append_cancel_right (hr.symm.trans ht))
  simp only [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h
  refine repr_inj (List.reverse_injective (digits_unique ?_ ?_ ?_ ?_ h))
  · simpa using repr_digits m
  · simpa using repr_digits n
  all_goals unfold IsDigit; decide

/-! ## One answer for a file -/

theorem OtherVersion.unique {m n : Nat} {b : ByteArray} (hm : OtherVersion m b)
    (hn : OtherVersion n b) : m = n := by
  obtain ⟨-, ⟨hm, -⟩ | ⟨hm', hm, -⟩⟩ := hm <;> obtain ⟨-, ⟨hn, -⟩ | ⟨hn', hn, -⟩⟩ := hn
  · exact hm.unique hn
  · exact absurd hm (hn' m)
  · exact absurd hn (hm' n)
  · exact hm.unique hn

/-- A file that starts as this version does. -/
theorem hasVersion_of_starts {cs : String} {b : ByteArray}
    (h : Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ cs) b) :
    HasVersion version b := by
  obtain ⟨r, hr⟩ := starts_iff.1 h
  refine ⟨",", by simp, starts_iff.2 ⟨bytes "\"rules\":" ++ (bytes cs ++ r), ?_⟩⟩
  have e : bytes ",\"rules\":" = bytes "," ++ bytes "\"rules\":" := by decide +kernel
  simp only [hr, bytes_append, e, List.append_assoc]

theorem OtherRules.unique {m n : Nat} {b : ByteArray} (hm : OtherRules m b)
    (hn : OtherRules n b) : m = n :=
  starts_unique (by simp) (by simp) hm.2.2 hn.2.2

theorem OtherRules.not_otherVersion {m n : Nat} {b : ByteArray} (h : OtherRules n b) :
    ¬ OtherVersion m b := by
  have hv : HasVersion version b := hasVersion_of_starts (cs := toString n ++ ",")
    (by simpa only [String.append_assoc] using h.2.2)
  rintro ⟨-, ⟨hm, hne⟩ | ⟨hm, -⟩⟩
  · exact hne (hm.unique hv)
  · exact hm _ hv

theorem encoding_starts (s : Snapshot) :
    Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString s.rules ++ ",")
      s.encoding := by
  have hq : JsonText.quoted "version" = "\"version\"".toList ∧
      JsonText.quoted "rules" = "\"rules\"".toList := by decide +kernel
  have hs : "{\"version\":".toList = '{' :: "\"version\"".toList ++ [':'] ∧
      ",\"rules\":".toList = ',' :: "\"rules\"".toList ++ [':'] ∧ ",".toList = [','] := by
    decide +kernel
  obtain ⟨rest, h⟩ : ∃ rest, (s.lines.flatMap fun v => JsonText.canonical v ++ ['\n']) =
      ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString s.rules ++ ",").toList ++
        rest := by
    simp only [lines, jManifest, List.flatMap_cons, JsonText.canonical, JsonText.canonicalMembers,
      hq.1, hq.2, String.toList_append, hs.1, hs.2.1, hs.2.2, toString, Nat.toList_repr,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨_, rfl⟩
  exact ⟨(String.ofList rest).toUTF8, by
    rw [encoding, joined_eq, h, String.ofList_append, String.ofList_toList]
    exact String.toByteArray_append⟩

theorem encoding_not_otherVersion (s : Snapshot) (n : Nat) : ¬ OtherVersion n s.encoding := by
  have hv : HasVersion version s.encoding :=
    hasVersion_of_starts (cs := toString s.rules ++ ",")
      (by simpa only [String.append_assoc] using encoding_starts s)
  rintro ⟨-, ⟨hm, hne⟩ | ⟨hm, -⟩⟩
  · exact hne (hm.unique hv)
  · exact hm _ hv

/-- A reader that refuses the file of a snapshot for its rules names the version that it has. -/
theorem encoding_otherRules {s : Snapshot} {n : Nat} (h : OtherRules n s.encoding) : n = s.rules :=
  starts_unique (by simp) (by simp) h.2.2 (encoding_starts s)

end Mitos.Snapshot
