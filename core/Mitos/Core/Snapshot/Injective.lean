module

public import Mitos.Core.Snapshot.Schema
public import Mitos.Core.Query.Injective

public section

/-!
The schema keeps all of a snapshot: two snapshots never have the same lines (`lines_injective`), and
never the same bytes (`encoding_injective`). The second takes from the codec that a text has one value,
which `Mitos.Proofs.Snapshot` proves.
-/

namespace Mitos.Snapshot

open Query (J jStrs opt arr_map jStrs_inj)

theorem jScope_inj (a b : Scope) : jScope a = jScope b ↔ a = b := by
  cases a <;> cases b <;> simp [jScope]
theorem jPart_inj (a b : Part) : jPart a = jPart b ↔ a = b := by
  cases a <;> cases b <;> simp [jPart]
theorem jKeyRule_inj (a b : KeyRule) : jKeyRule a = jKeyRule b ↔ a = b := by
  cases a; cases b; simp [jKeyRule, arr_map jPart_inj]
theorem jShape_inj (a b : Shape) : jShape a = jShape b ↔ a = b := by
  obtain ⟨_, k⟩ := a; obtain ⟨_, k'⟩ := b
  cases k <;> cases k' <;> simp [jShape, opt, jStrs_inj, jKeyRule_inj]
theorem jType_inj (a b : ObsType) : jType a = jType b ↔ a = b := by
  cases a; cases b; simp [jType, jScope_inj, arr_map jShape_inj]; tauto
theorem jExtractor_inj (a b : Extractor) : jExtractor a = jExtractor b ↔ a = b := by
  cases a; cases b; simp [jExtractor, arr_map jType_inj]
theorem jRepo_inj (a b : Repo) : jRepo a = jRepo b ↔ a = b := by
  cases a; cases b; simp [jRepo]
theorem jLoc_inj (a b : LeanProvider.Loc) : jLoc a = jLoc b ↔ a = b := by
  cases a; cases b; simp [jLoc, jStrs_inj]
theorem jGlob_inj (a b : LeanProvider.Glob) : jGlob a = jGlob b ↔ a = b := by
  cases a <;> cases b <;> simp [jGlob, jStrs_inj]
theorem jTargetShape_inj (a b : LeanProvider.Shape) : jTargetShape a = jTargetShape b ↔ a = b := by
  cases a <;> cases b <;> simp [jTargetShape, jStrs_inj, arr_map jStrs_inj, arr_map jGlob_inj]
theorem jTarget_inj (a b : LeanProvider.Target) : jTarget a = jTarget b ↔ a = b := by
  cases a; cases b; simp [jTarget, jLoc_inj, jTargetShape_inj]
theorem jMapping_inj (a b : LeanProvider.Mapping) : jMapping a = jMapping b ↔ a = b := by
  cases a <;> cases b <;> simp [jMapping]
theorem jPackage_inj (a b : LeanProvider.Package) : jPackage a = jPackage b ↔ a = b := by
  cases a; cases b; simp [jPackage, jMapping_inj, arr_map jTarget_inj, jStrs_inj]
theorem jInput_inj (a b : Input) : jInput a = jInput b ↔ a = b := by
  cases a; cases b; simp [jInput]
theorem jBuild_inj (a b : Build) : jBuild a = jBuild b ↔ a = b := by
  obtain ⟨_, ⟨_, _, _, _⟩, _⟩ := a; obtain ⟨_, ⟨_, _, _, _⟩, _⟩ := b
  simp [jBuild, arr_map jInput_inj, arr_map jPackage_inj, arr_map jLoc_inj]; tauto
theorem jRole_inj (a b : Role) : jRole a = jRole b ↔ a = b := by
  cases a <;> cases b <;> simp [jRole]
theorem jField_inj (a b : Field) : jField a = jField b ↔ a = b := by
  obtain ⟨_, ⟨_, _⟩, _⟩ := a; obtain ⟨_, ⟨_, _⟩, _⟩ := b; simp [jField, and_assoc]
theorem jEntry_inj (a b : Entry) : jEntry a = jEntry b ↔ a = b := by
  obtain ⟨_, ⟨_, _⟩⟩ := a; obtain ⟨_, ⟨_, _⟩⟩ := b; simp [jEntry, arr_map jField_inj]
theorem jProblem_inj (a b : Problem) : jProblem a = jProblem b ↔ a = b := by
  cases a <;> cases b <;> simp [jProblem, jStrs_inj]
theorem jSkip_inj (a b : Skip) : jSkip a = jSkip b ↔ a = b := by
  cases a <;> cases b <;> simp [jSkip]
theorem jExclusion_inj (a b : Exclusion) : jExclusion a = jExclusion b ↔ a = b := by
  cases a <;> cases b <;> simp [jExclusion]
theorem outcomeFields_inj (a b : Outcome) : outcomeFields a = outcomeFields b ↔ a = b := by
  cases a <;> cases b <;>
    simp [outcomeFields, jRole_inj, arr_map jEntry_inj, jProblem_inj, jSkip_inj, jExclusion_inj]
theorem jFile_inj (a b : File) : jFile a = jFile b ↔ a = b := by
  obtain ⟨x, _, _, _⟩ := a; obtain ⟨x', _, _, _⟩ := b
  cases x <;> cases x' <;> simp [jFile, opt, outcomeFields_inj]

/-- Nothing of a snapshot is lost in its lines, and the manifest says where the builds end. -/
theorem lines_injective : Function.Injective lines := by
  intro a b h
  simp only [lines, List.cons.injEq] at h
  obtain ⟨hm, hr⟩ := h
  simp only [jManifest, JsonText.Value.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and,
    JsonText.Value.num.injEq, JsonText.Value.arr.injEq, arr_map jRepo_inj, arr_map jExtractor_inj,
    and_true] at hm
  obtain ⟨h1, h2, -, -, h3, h4⟩ := hm
  obtain ⟨hb, hf⟩ := List.append_inj hr (by simpa using h2)
  rw [arr_map jBuild_inj] at hb
  rw [arr_map jFile_inj] at hf
  cases a; cases b; simp_all

/-! ## Lines -/

theorem escape_no_break (c : Char) : '\n' ∉ JsonText.escape c := by
  have hex (n : Nat) : '\n' ≠ JsonText.hexDigit n := by
    have : ∀ k < 16, '\n' ≠ JsonText.hexDigit k := by decide
    simpa [JsonText.hexDigit] using this (n % 16) (Nat.mod_lt _ (by decide))
  unfold JsonText.escape
  split_ifs with h1 h2 h3 h4 h5 h6
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨by decide, by decide, by decide, by decide, hex _, hex _⟩
  · exact fun h => h3 (List.mem_singleton.1 h).symm

theorem quoted_no_break (s : String) : '\n' ∉ JsonText.quoted s := by
  simp [JsonText.quoted, escape_no_break]

theorem digits_no_break (n : Nat) : '\n' ∉ Nat.toDigits 10 n := fun h => by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

mutual

theorem canonical_no_break : ∀ v : J, '\n' ∉ JsonText.canonical v
  | .bool true | .bool false => by simp [JsonText.canonical]
  | .num n => by simpa [JsonText.canonical] using digits_no_break n
  | .str s => by simpa [JsonText.canonical] using quoted_no_break s
  | .arr xs => by simp [JsonText.canonical, items_no_break xs]
  | .obj ms => by simp [JsonText.canonical, members_no_break ms]

theorem items_no_break : ∀ xs : List J, '\n' ∉ JsonText.canonicalItems xs
  | [] => by simp [JsonText.canonicalItems]
  | [x] => by simpa [JsonText.canonicalItems] using canonical_no_break x
  | x :: y :: xs => by
    simp [JsonText.canonicalItems, canonical_no_break x, items_no_break (y :: xs)]

theorem members_no_break : ∀ ms : List (String × J), '\n' ∉ JsonText.canonicalMembers ms
  | [] => by simp [JsonText.canonicalMembers]
  | [(k, x)] => by
    simp [JsonText.canonicalMembers, canonical_no_break x, quoted_no_break k]
  | (k, x) :: m :: ms => by
    simp [JsonText.canonicalMembers, canonical_no_break x, quoted_no_break k,
      members_no_break (m :: ms)]

end

/-- The characters of the file. -/
theorem joined_eq (vs : List J) :
    joined vs = (String.ofList (vs.flatMap fun v => JsonText.canonical v ++ ['\n'])).toUTF8 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [joined, List.map_cons, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    simp [JsonText.encoding, String.ofList_append, ByteArray.append_assoc]

theorem append_break_inj {a b r t : List Char} (ha : '\n' ∉ a) (hb : '\n' ∉ b)
    (h : a ++ '\n' :: r = b ++ '\n' :: t) : a = b ∧ r = t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons y b => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) hb
  | cons x a ih =>
    cases b with
    | nil => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) ha
    | cons y b =>
      simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at h ha hb
      obtain ⟨h1, h2⟩ := ih ha.2 hb.2 h.2
      exact ⟨by rw [h.1, h1], h2⟩

/-- The bytes say where each line ends, given that a text has one value
(`Mitos.Proofs.JsonText.denotes_unique`). -/
theorem joined_injective
    (unique : ∀ {v w : J}, JsonText.encoding v = JsonText.encoding w → v = w) :
    Function.Injective joined := by
  intro vs ws h
  rw [joined_eq, joined_eq] at h
  replace h := String.ofList_injective (String.toByteArray_inj.1 h)
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨h1, h2⟩ := append_break_inj (canonical_no_break v) (canonical_no_break w) h
      rw [ih h2, unique (v := v) (w := w) (by simp [JsonText.encoding, h1])]

/-- Two snapshots never have the same file. So `ReadExact` asks for one answer at most. -/
theorem encoding_injective
    (unique : ∀ {v w : J}, JsonText.encoding v = JsonText.encoding w → v = w) :
    Function.Injective encoding := fun _ _ h => lines_injective (joined_injective unique h)

/-- The manifest says how many lines there are. -/
theorem lines_length {s t : Snapshot} (h : jManifest s = jManifest t) :
    s.lines.length = t.lines.length := by
  simp only [jManifest, JsonText.Value.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and,
    JsonText.Value.num.injEq] at h
  simp [lines, h.2.1, h.2.2.1]

end Mitos.Snapshot
