module

@[expose] public section

/-!
The wire format of `--paths-from` is a sequence of UTF-8 paths, each with one
trailing NUL. There is no escaping. A NUL in the stream always separates entries.
The empty list has zero bytes. The caller's chunk budget and the receiver's file
size limit are separate policies.
-/
namespace MitosProtocol.PathList

def Valid (paths : List String) : Prop :=
  ∀ p ∈ paths, p ≠ "" ∧ '\x00' ∉ p.toList

def encode (paths : List String) : String := String.join (paths.map (· ++ "\x00"))

/-- Complete entries only. Re-encoding below detects any unterminated suffix. -/
def pieces (text : String) : List String :=
  ((text.split '\x00').toList.map String.Slice.copy).dropLast

def parse (text : String) : Except String (List String) :=
  let paths := pieces text
  if paths.contains "" then .error "a path is empty"
  else if encode paths != text then .error "the list does not end in a NUL"
  else .ok paths

/-- `none` preserves the distinct diagnostic for invalid UTF-8. -/
def decode (bytes : ByteArray) : Option (Except String (List String)) :=
  (String.fromUTF8? bytes).map parse

private theorem encode_eq_intercalate (ps : List String) :
    encode ps = String.intercalate (String.singleton '\x00') (ps ++ [""]) := by
  induction ps with
  | nil => simp [encode]
  | cons p ps ih =>
    rw [List.cons_append, String.intercalate_cons_of_ne_nil (by simp), ← ih]
    exact String.join_cons

private theorem pieces_encode {ps : List String} (h : Valid ps) : pieces (encode ps) = ps := by
  have noNul : ∀ p ∈ ps ++ [""], '\x00' ∉ p.toList := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (h p hp).2
    · simp_all
  rw [pieces, encode_eq_intercalate, String.toList_split_intercalate noNul]
  simp

private theorem noNul {s acc : List Char} (ha : '\x00' ∉ acc)
    {p : List Char} (hp : p ∈ List.splitOnPPrepend (· == '\x00') s acc) : '\x00' ∉ p := by
  induction s generalizing acc with
  | nil => simpa [show p = acc.reverse by simpa using hp] using ha
  | cons c s ih =>
    by_cases h : c = '\x00'
    · rw [List.splitOnPPrepend_cons_pos (by simp [h])] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa using ha
      · rw [List.splitOnP_eq_splitOnPPrepend] at hp
        exact ih (by simp : '\x00' ∉ []) hp
    · rw [List.splitOnPPrepend_cons_neg (by simp [h])] at hp
      exact ih (by simp [ha, Ne.symm h]) hp

theorem parse_eq_ok_iff {text : String} {ps : List String} :
    parse text = .ok ps ↔ Valid ps ∧ encode ps = text := by
  constructor
  · intro h
    simp only [parse] at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · rename_i he
        cases h
        refine ⟨?_, by simpa using he⟩
        intro p hp
        refine ⟨fun e => hne (List.contains_iff_mem.mpr (e ▸ hp)), ?_⟩
        unfold pieces at hp
        rw [String.toList_split_char] at hp
        obtain ⟨cs, hc, rfl⟩ := List.mem_map.mp (List.dropLast_subset _ hp)
        rw [String.toList_ofList]
        rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend] at hc
        exact noNul (by simp : '\x00' ∉ []) hc
  · rintro ⟨h, rfl⟩
    have ne : "" ∉ ps := fun hp => (h "" hp).1 rfl
    simp [parse, pieces_encode h, ne]

/-- Encoding then decoding preserves every entry in order, including duplicates.
Conversely every accepted byte sequence is exactly the encoding of its valid list. -/
theorem decode_eq_some_ok_iff {bytes : ByteArray} {ps : List String} :
    decode bytes = some (.ok ps) ↔ Valid ps ∧ (encode ps).toUTF8 = bytes := by
  rw [decode, Option.map_eq_some_iff]
  constructor
  · rintro ⟨text, hb, h⟩
    obtain ⟨valid, rfl⟩ := parse_eq_ok_iff.mp h
    refine ⟨valid, ?_⟩
    unfold String.fromUTF8? at hb
    split at hb
    · rw [← Option.some.inj hb]
      rfl
    · cases hb
  · rintro ⟨h, rfl⟩
    refine ⟨encode ps, ?_, parse_eq_ok_iff.mpr ⟨h, rfl⟩⟩
    rw [String.toUTF8_eq_toByteArray, String.fromUTF8?, dite_eq_left (encode ps).isValidUTF8]
    rfl

end MitosProtocol.PathList
