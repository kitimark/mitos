module

public import Mitos.Core.Snapshot.ObligationExamples
public import Mitos.Proofs.Snapshot.Check
public import Mitos.Proofs.Snapshot.Look
public import Mitos.Proofs.Snapshot.Refusal

public section

/-!
The reader and the writer meet every obligation. The writer's bytes are the encoding, and the reader
keeps a line only when the writer gives it back. So what it reads is written like that, and the lookups
undo the schema for the other direction.
-/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot

theorem unique : Unique := fun h =>
  JsonText.denotes_unique (JsonText.encoding_denotes _) (h ▸ JsonText.encoding_denotes _)

/-- Two snapshots never have the same file. -/
theorem encoding_injective : Function.Injective encoding := Mitos.Snapshot.encoding_injective unique

/-! ## The writer -/

theorem line_eq_some {v : Query.J} {b : ByteArray} :
    Impl.JsonText.write limits v = some b ↔ v.Fits limits ∧ b = JsonText.encoding v :=
  JsonText.json_write_exact limits v b

theorem joined_cons (v : Query.J) (vs : List Query.J) :
    joined (v :: vs) = JsonText.encoding v ++ joined vs := rfl

theorem writeLines_eq_some {α : Type} {json : α → Query.J} : ∀ {xs : List α} {acc b : ByteArray},
    writeLines json xs acc = some b ↔
      (∀ x ∈ xs, (json x).Fits limits) ∧ b = acc ++ joined (xs.map json)
  | [], acc, b => by simp [writeLines, joined, eq_comm]
  | x :: xs, acc, b => by
    simp only [writeLines, Option.bind_eq_some_iff, line_eq_some, writeLines_eq_some (xs := xs),
      List.forall_mem_cons, List.map_cons, joined_cons]
    constructor
    · rintro ⟨_, ⟨h1, rfl⟩, h2, rfl⟩
      exact ⟨⟨h1, h2⟩, by rw [ByteArray.append_assoc]⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨h1, rfl⟩, h2, by rw [ByteArray.append_assoc]⟩

theorem joined_append (vs ws : List Query.J) : joined (vs ++ ws) = joined vs ++ joined ws := by
  induction vs with
  | nil => simp [joined]
  | cons v vs ih => rw [List.cons_append, joined_cons, joined_cons, ih, ByteArray.append_assoc]

theorem write_exact : WriteExact write := fun s b => by
  simp only [write, Option.bind_eq_some_iff, line_eq_some, writeLines_eq_some, Fits, encoding,
    Mitos.Snapshot.lines, List.forall_mem_cons, List.mem_append, or_imp, forall_and, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, joined_cons, joined_append]
  constructor
  · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3, rfl⟩
    exact ⟨⟨h1, h2, h3⟩, by rw [ByteArray.append_assoc]⟩
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3, by rw [ByteArray.append_assoc]⟩

/-! ## The reader -/

theorem read_encoding {v : Query.J} (h : v.Fits limits) :
    Impl.JsonText.read limits (JsonText.encoding v) = some v :=
  (JsonText.json_read_exact limits v _).2 ⟨JsonText.encoding_denotes v, h⟩

theorem readLine_eq_some {α : Type} {look : Query.J → Option α} {json : α → Query.J}
    (hl : ∀ x, look (json x) = some x) {c : ByteArray} {x : α} :
    readLine look json c = some x ↔ (json x).Fits limits ∧ c = JsonText.encoding (json x) := by
  simp only [readLine, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v, -, y, -, h⟩
    split at h
    · next hw => cases h; exact line_eq_some.1 hw
    · cases h
  · rintro ⟨hf, rfl⟩
    exact ⟨_, read_encoding hf, x, hl x, by rw [line_eq_some.2 ⟨hf, rfl⟩]; simp⟩

theorem mapM_readLine {α : Type} {look : Query.J → Option α} {json : α → Query.J}
    (hl : ∀ x, look (json x) = some x) {xs : List α} {cs : List ByteArray} :
    cs.mapM (readLine look json) = some xs ↔
      (∀ x ∈ xs, (json x).Fits limits) ∧ cs = xs.map (JsonText.encoding ∘ json) := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, readLine_eq_some hl, ih]
    constructor
    · rintro ⟨x, ⟨h1, rfl⟩, xs, ⟨h2, rfl⟩, rfl⟩
      exact ⟨List.forall_mem_cons.2 ⟨h1, h2⟩, rfl⟩
    · rintro ⟨h, e⟩
      cases xs with
      | nil => cases e
      | cons x xs =>
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact ⟨x, ⟨h1, rfl⟩, xs, ⟨h2, rfl⟩, rfl⟩

theorem readLines_eq_some {cs : List ByteArray} {s : Mitos.Snapshot} :
    readLines cs = some s ↔ s.Ok ∧ s.Fits ∧ cs = s.lines.map JsonText.encoding := by
  have hs : ∀ s : Mitos.Snapshot, s.lines.map JsonText.encoding =
      JsonText.encoding (jManifest s) ::
        (s.builds.map (JsonText.encoding ∘ jBuild) ++ s.files.map (JsonText.encoding ∘ jFile)) := by
    simp [Mitos.Snapshot.lines]
  cases cs with
  | nil => simp [readLines, hs]
  | cons first rest =>
    simp only [readLines, Option.bind_eq_bind, Option.bind_eq_some_iff, mapM_readLine build_eq,
      mapM_readLine file_eq]
    constructor
    · rintro ⟨v, -, m, -, bs, ⟨hb, eb⟩, fs, ⟨hf, ef⟩, h⟩
      split at h
      · next hw =>
        cases h
        obtain ⟨h1, h2⟩ := line_eq_some.1 hw.1
        refine ⟨(ok_iff _).1 hw.2, ?_, ?_⟩
        · simp only [Fits, Mitos.Snapshot.lines, List.forall_mem_cons, List.mem_append, or_imp,
            forall_and, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact ⟨h1, hb, hf⟩
        · rw [hs, h2, ← eb, ← ef, List.take_append_drop]
      · cases h
    · rintro ⟨ho, hf, e⟩
      rw [hs] at e
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      simp only [Fits, Mitos.Snapshot.lines, List.forall_mem_cons, List.mem_append, or_imp,
        forall_and, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hf
      obtain ⟨h1, h2, h3⟩ := hf
      refine ⟨_, read_encoding h1, _, manifest_eq s, s.builds, ⟨h2, ?_⟩, s.files, ⟨h3, ?_⟩, ?_⟩
      · exact List.take_left' (by simp)
      · exact List.drop_left' (by simp)
      · rw [ite_eq_left]
        exact ⟨line_eq_some.2 ⟨h1, rfl⟩, (ok_iff s).2 ho⟩

theorem lines_encoding (s : Mitos.Snapshot) :
    Impl.Snapshot.lines s.encoding 0 = s.lines.map JsonText.encoding := by
  refine lines_eq (pre := []) ?_ ?_
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun v _ => encoding_isLine v
  · rw [encoding]
    induction s.lines with
    | nil => rfl
    | cons v vs ih =>
      rw [joined_cons]
      simp only [List.nil_append, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [← ih]
      simp

theorem read_exact : ReadExact Impl.Snapshot.read := fun b s => by
  unfold Impl.Snapshot.read
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · next hr =>
        cases h
        obtain ⟨ho, hf, e⟩ := readLines_eq_some.1 hr
        refine ⟨ho, hf, ?_⟩
        have := lines_join b 0 (Nat.zero_le _)
        rw [e, ByteArray.extract_zero_size] at this
        exact this.symm
      · cases h
  · rintro ⟨ho, hf, rfl⟩
    simp only [refusal_encoding ho.rules, lines_encoding, readLines_eq_some.2 ⟨ho, hf, rfl⟩]

theorem read_error {b : ByteArray} {r : Refusal} (hr : r ≠ .malformed) :
    Impl.Snapshot.read b = .error r ↔ refusal? b = some r := by
  unfold Impl.Snapshot.read
  constructor
  · intro h
    split at h
    · next hs => cases h; exact hs
    · split at h
      · cases h
      · cases h; exact absurd rfl hr
  · intro h
    simp only [h]

theorem read_version : ReadVersion Impl.Snapshot.read := fun _ _ =>
  (read_error (r := .version _) (by simp)).trans refusal_version

theorem read_rules : ReadRules Impl.Snapshot.read := fun _ _ =>
  (read_error (r := .rules _) (by simp)).trans refusal_rules

end Mitos.Proofs.Snapshot

namespace Mitos.Proofs

theorem snapshot_correct : Snapshot.Correct ⟨Impl.Snapshot.write, Impl.Snapshot.read⟩
  | .write_exact  => Snapshot.write_exact
  | .read_exact   => Snapshot.read_exact
  | .read_version => Snapshot.read_version
  | .read_rules   => Snapshot.read_rules

end Mitos.Proofs
