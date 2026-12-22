module

public import Batteries.Data.String.Lemmas

@[expose] public section

namespace Mitos

structure Identity where
  kind : String
  key  : String
  deriving DecidableEq, Repr

inductive Scope where
  | runtime
  | dev
  | test
  | build
  deriving DecidableEq, Repr

def splitBytes : Nat → List Char → Option (List Char × List Char)
  | 0, cs => some ([], cs)
  | _ + 1, [] => none
  | n + 1, c :: cs =>
    if c.utf8Size ≤ n + 1 then
      (splitBytes (n + 1 - c.utf8Size) cs).map fun (pre, post) => (c :: pre, post)
    else none

/-- A span of a source file: a UTF-8 byte offset and a length in bytes. -/
structure Span where
  start : Nat
  len   : Nat
  deriving DecidableEq, Repr

def Span.text (sp : Span) (src : List Char) : Option (List Char) := do
  let (_, rest) ← splitBytes sp.start src
  let (t, _) ← splitBytes sp.len rest
  pure t

/-- Use the stored byte sizes so a golden example can be replayed without
pulling the UTF-8 decoder into its export. -/
def Span.after (pre key : String) : Span :=
  ⟨pre.utf8ByteSize, key.utf8ByteSize⟩

theorem Span.after_eq_utf8Len (pre key : String) :
    Span.after pre key = ⟨String.utf8Len pre.toList, String.utf8Len key.toList⟩ := by
  simp only [Span.after, String.utf8Len_toList]

inductive FactKind where
  | provides
  | requires
  | binds (to : Identity)
  deriving DecidableEq, Repr

structure Fact where
  kind  : FactKind
  ident : Identity
  span  : Span
  scope : Scope := .runtime
  deriving DecidableEq, Repr

theorem splitBytes_eq_some {n : Nat} {cs pre post : List Char} :
    splitBytes n cs = some (pre, post) ↔ pre ++ post = cs ∧ String.utf8Len pre = n := by
  induction cs generalizing n pre with
  | nil =>
    cases n <;> cases pre <;> simp [splitBytes, eq_comm, Char.utf8Size_pos, Nat.ne_of_gt]
  | cons c cs ih =>
    cases n with
    | zero =>
      cases pre with
      | nil => simp [splitBytes, eq_comm]
      | cons d pre => have := d.utf8Size_pos; simp [splitBytes]; omega
    | succ n =>
      cases pre with
      | nil => simp [splitBytes]
      | cons d pre =>
        simp only [splitBytes, List.cons_append, List.cons.injEq, String.utf8Len_cons]
        constructor
        · intro h
          split at h
          · obtain ⟨⟨p, q⟩, hpq, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq, List.cons.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            obtain ⟨h1, h2⟩ := ih.1 hpq
            exact ⟨⟨rfl, h1⟩, by omega⟩
          · simp at h
        · rintro ⟨⟨rfl, rfl⟩, hn⟩
          split
          · rw [ih.2 ⟨rfl, by omega⟩]; rfl
          · omega

theorem Span.text_eq_some {sp : Span} {src t : List Char} :
    sp.text src = some t ↔
      ∃ pre post, src = pre ++ t ++ post ∧
        String.utf8Len pre = sp.start ∧ String.utf8Len t = sp.len := by
  constructor
  · intro h
    simp only [Span.text, Option.pure_def, Option.bind_eq_bind] at h
    obtain ⟨⟨pre, rest⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨t', post⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨rfl, hpre⟩ := splitBytes_eq_some.1 h1
    obtain ⟨rfl, ht⟩ := splitBytes_eq_some.1 h2
    exact ⟨pre, post, by simp, hpre, ht⟩
  · rintro ⟨pre, post, rfl, hpre, ht⟩
    simp only [Span.text, Option.pure_def, Option.bind_eq_bind, List.append_assoc,
      splitBytes_eq_some.2 ⟨rfl, hpre⟩, splitBytes_eq_some.2 ⟨rfl, ht⟩, Option.bind_some]

theorem Span.text_after (pre key post : String) :
    (Span.after pre key).text (pre ++ key ++ post).toList = some key.toList := by
  rw [Span.after_eq_utf8Len]
  refine Span.text_eq_some.2 ⟨pre.toList, post.toList, ?_, rfl, rfl⟩
  simp [String.toList_append]

theorem Span.text_toByteArray {sp : Span} {s : String} {t : List Char}
    (h : sp.text s.toList = some t) :
    s.toByteArray.extract sp.start (sp.start + sp.len) = (String.ofList t).toByteArray := by
  obtain ⟨pre, post, hs, hpre, ht⟩ := Span.text_eq_some.1 h
  have hs' : s = String.ofList pre ++ String.ofList t ++ String.ofList post := by
    rw [← String.ofList_toList (s := s), hs]; simp [String.ofList_append, String.append_assoc]
  subst hs'
  have hA : (String.ofList pre).toByteArray.size = sp.start := by
    rw [String.size_toByteArray, String.utf8ByteSize_ofList, hpre]
  have hB : (String.ofList t).toByteArray.size = sp.len := by
    rw [String.size_toByteArray, String.utf8ByteSize_ofList, ht]
  have e := ByteArray.extract_append_size_add' (i := 0) (j := sp.len)
    (b := (String.ofList t).toByteArray ++ (String.ofList post).toByteArray) hA.symm
  rw [Nat.add_zero, ByteArray.extract_append_eq_left hB.symm] at e
  rw [String.toByteArray_append, String.toByteArray_append, ByteArray.append_assoc, e]

theorem Span.text_isValid {sp : Span} {s : String} {t : List Char}
    (h : sp.text s.toList = some t) :
    (String.Pos.Raw.mk sp.start).IsValid s ∧
      (String.Pos.Raw.mk (sp.start + sp.len)).IsValid s := by
  obtain ⟨pre, post, hs, hpre, ht⟩ := Span.text_eq_some.1 h
  have hs' : s = String.ofList pre ++ String.ofList t ++ String.ofList post := by
    rw [← String.ofList_toList (s := s), hs]; simp [String.ofList_append, String.append_assoc]
  rw [hs']
  constructor
  · refine String.Pos.Raw.isValid_iff_exists_append.2
      ⟨String.ofList pre, String.ofList t ++ String.ofList post,
        by simp [String.append_assoc], ?_⟩
    simp [hpre]
  · refine String.Pos.Raw.isValid_iff_exists_append.2
      ⟨String.ofList pre ++ String.ofList t, String.ofList post, rfl, ?_⟩
    simp [String.Pos.Raw.ext_iff, String.utf8ByteSize_ofList, hpre, ht]

end Mitos
