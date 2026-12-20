module

public import Mitos.Core.Spec.Run

@[expose] public section

/-!
`run/MitosRun/Admit.lean`: `Run.admit` by byte position. The spec reads a mark's key with
`Span.text`, over `text.toList`, so each mark costs its file's length. `spanText` reads the same
key by byte position: it checks that both ends of the span are character boundaries of the string
(`String.Pos.Raw.IsValid`, which looks at one byte) and copies the bytes between them.
`spanText_eq` proves it gives what `Span.text` gives, refusals included: a span that starts or ends
inside a multi-byte character, or past the end, reads as `none` in both. `admitSplit` admits the
readings and lists the refused ones in one pass, and `admitSplit_facts` and `admitSplit_refused`
prove it is `Run.admit` and the refused rows `MitosRun.build` lists.
-/

namespace MitosRun

open Mitos

/-! ## Byte offsets of a list of characters -/

/-- Batteries states this as `String.utf8Len_eq_zero` for its own `utf8Len`; the core has no copy
until #659 bridges the two counts or deletes Batteries' one. -/
theorem utf8Len_eq_zero_iff {l : List Char} : utf8Len l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [utf8Len]
  | cons c l => have := c.utf8Size_pos; simp [utf8Len]; omega

/-! ## Byte positions of a string -/

theorem isValid_iff {s : String} {n : Nat} :
    (⟨n⟩ : String.Pos.Raw).IsValid s ↔ ∃ a b, s.toList = a ++ b ∧ utf8Len a = n := by
  rw [String.Pos.Raw.isValid_iff_exists_append]
  constructor
  · rintro ⟨s₁, s₂, rfl, hp⟩
    refine ⟨s₁.toList, s₂.toList, String.toList_append, ?_⟩
    rw [← utf8ByteSize_ofList, String.ofList_toList, ← String.byteIdx_rawEndPos, ← hp]
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨String.ofList a, String.ofList b, ?_, ?_⟩
    · rw [← String.ofList_append, ← h, String.ofList_toList]
    · ext; simp [String.byteIdx_rawEndPos, utf8ByteSize_ofList]

private theorem extract_mid {a b c : ByteArray} :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

private theorem size_utf8Encode (l : List Char) : l.utf8Encode.size = utf8Len l := by
  rw [← String.toByteArray_ofList, String.size_toByteArray, utf8ByteSize_ofList]

/-- The bytes of `s` between two character boundaries are the characters between them. -/
theorem extract_eq {s : String} {a t b : List Char} {n₁ n₂ : Nat} (h : s.toList = a ++ t ++ b)
    (hn₁ : utf8Len a = n₁) (hn₂ : utf8Len a + utf8Len t = n₂)
    (h₁ : (⟨n₁⟩ : String.Pos.Raw).IsValid s) (h₂ : (⟨n₂⟩ : String.Pos.Raw).IsValid s) :
    s.extract (s.pos _ h₁) (s.pos _ h₂) = String.ofList t := by
  subst hn₁ hn₂
  rw [← String.toByteArray_inj, String.toByteArray_extract, String.toByteArray_ofList]
  have hs : s.toByteArray = a.utf8Encode ++ t.utf8Encode ++ b.utf8Encode := by
    rw [← String.ofList_toList (s := s), h, String.toByteArray_ofList, List.utf8Encode_append,
      List.utf8Encode_append]
  simp only [String.pos, String.Pos.ofToSlice]
  rw [hs]
  have := extract_mid (a := a.utf8Encode) (b := t.utf8Encode) (c := b.utf8Encode)
  rwa [size_utf8Encode, size_utf8Encode] at this

/-- The text of the span `sp` in `s`, by byte position: `none` unless both of its ends are
character boundaries of `s`. -/
def spanText (sp : Span) (s : String) : Option String :=
  if h₁ : (⟨sp.start⟩ : String.Pos.Raw).IsValid s then
    if h₂ : (⟨sp.start + sp.len⟩ : String.Pos.Raw).IsValid s then
      some (s.extract (s.pos _ h₁) (s.pos _ h₂))
    else none
  else none

/-- `spanText` reads what `Span.text` reads, and refuses what it refuses. -/
theorem spanText_eq (sp : Span) (s : String) :
    spanText sp s = (sp.text s.toList).map String.ofList := by
  cases ht : sp.text s.toList with
  | some t =>
    obtain ⟨a, b, h, ha, hl⟩ := Span.text_eq_some.1 ht
    have h₁ : (⟨sp.start⟩ : String.Pos.Raw).IsValid s :=
      isValid_iff.2 ⟨a, t ++ b, by simp [h], ha⟩
    have h₂ : (⟨sp.start + sp.len⟩ : String.Pos.Raw).IsValid s :=
      isValid_iff.2 ⟨a ++ t, b, h, by rw [utf8Len_append, ha, hl]⟩
    rw [spanText, dite_eq_left h₁, dite_eq_left h₂, Option.map_some]
    exact congrArg some (extract_eq h ha (by rw [ha, hl]) h₁ h₂)
  | none =>
    rw [Option.map_none, spanText]
    split
    · rename_i h₁
      split
      · rename_i h₂
        exfalso
        obtain ⟨a, x, hx, ha⟩ := isValid_iff.1 h₁
        obtain ⟨c, y, hy, hc⟩ := isValid_iff.1 h₂
        have hpre : a <+: c := by
          have hac : a <+: s.toList := ⟨x, hx.symm⟩
          have hcc : c <+: s.toList := ⟨y, hy.symm⟩
          rcases List.prefix_or_prefix_of_prefix hac hcc with hp | ⟨m, rfl⟩
          · exact hp
          · have := utf8Len_append c m
            have hm : utf8Len m = 0 := by omega
            rw [utf8Len_eq_zero_iff.1 hm, List.append_nil]
            exact List.prefix_refl c
        obtain ⟨m, rfl⟩ := hpre
        have hm : utf8Len m = sp.len := by rw [utf8Len_append] at hc; omega
        have := Span.text_eq_some.2 ⟨a, y, hy, ha, hm⟩
        rw [ht] at this; cases this
      · rfl
    · rfl

/-! ## Admitting the readings -/

/-- A reading, its position, and its key by `spanText`: computed once for each reading. -/
def keyed (rs : List Run.Reading) : List (Run.Reading × Nat × Option String) :=
  rs.zipIdx.map fun (r, i) => (r, i, spanText r.mark.span r.text)

/-- The fact a keyed reading gives. -/
def factOf (r : Run.Reading) (i : Nat) (key : String) : Located :=
  { id := i, repo := r.repo, rev := r.rev, path := r.path, origin := r.origin
    fact := { kind := r.mark.kind, ident := { kind := r.mark.identKind, key := key }
              span := r.mark.span, scope := r.mark.scope } }

/-- `Run.admit` by byte position, and the positions of the readings it refuses, from one reading
of each span. -/
def admitSplit (rs : List Run.Reading) : List Located × List (Run.Reading × Nat) :=
  let ks := keyed rs
  (ks.filterMap fun (r, i, k) => k.map (factOf r i),
   ks.filterMap fun (r, i, k) => if k.isNone then some (r, i) else none)

theorem admitSplit_facts (rs : List Run.Reading) : (admitSplit rs).1 = Run.admit rs := by
  simp only [admitSplit, keyed, Run.admit, List.filterMap_map]
  congr 1
  funext x
  obtain ⟨r, i⟩ := x
  simp only [Function.comp, spanText_eq, Option.map_map]
  rfl

/-- The readings `admitSplit` refuses are those whose span does not read, with their positions,
in order. -/
theorem admitSplit_refused (rs : List Run.Reading) :
    (admitSplit rs).2 = rs.zipIdx.filter fun x => (x.1.mark.span.text x.1.text.toList).isNone := by
  simp only [admitSplit, keyed, List.filterMap_map]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext x
  obtain ⟨r, i⟩ := x
  simp only [Function.comp, spanText_eq, Option.isNone_map]
  split <;> simp_all [Option.guard]

end MitosRun
