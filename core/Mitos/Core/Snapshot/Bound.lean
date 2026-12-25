module

public import Mitos.Core.Snapshot.Obligation
public import Mitos.Core.Query.Bound

public section

/-! A line is never too deep to write and never repeats a name, so `Snapshot.Fits` is a statement
about its numbers alone. -/

namespace Mitos.Snapshot

open JsonText (Within)
open Query (J jStrs opt within_map jStrs_within)

/-- An object whose names differ, with each of its values in one level less. -/
local macro "fields" "[" ts:term,* "]" : tactic => `(tactic|
  (refine .obj (by simp [opt]) ?_; simp [opt, Within.str, Within.num, Within.bool, $[$ts:term],*]))

theorem jScope_within {d} (s) : Within d (jScope s) := by cases s <;> exact .str
theorem jPart_within {d} (p) : Within (d + 1) (jPart p) := by cases p <;> fields []
theorem jKeyRule_within {d} (k) : Within (d + 3) (jKeyRule k) := by
  fields [within_map jPart_within]
theorem jShape_within {d} : ∀ s, Within (d + 4) (jShape s)
  | ⟨_, none⟩ | ⟨_, some _⟩ => by fields [jStrs_within, jKeyRule_within]
theorem jType_within {d} (t) : Within (d + 6) (jType t) := by
  fields [jScope_within, within_map jShape_within]
theorem jExtractor_within {d} (x) : Within (d + 8) (jExtractor x) := by
  fields [within_map jType_within]
theorem jRelease_within {d} (r) : Within (d + 1) (jRelease r) := by fields []
theorem jOutside_within {d} (o) : Within (d + 1) (jOutside o) := by fields []
theorem jRepo_within {d} (r) : Within (d + 3) (jRepo r) := by
  fields [within_map jRelease_within, within_map jOutside_within]
theorem jManifest_within {d} (s) : Within (d + 10) (jManifest s) := by
  fields [within_map jRepo_within, within_map jExtractor_within]
theorem jLoc_within {d} (l) : Within (d + 2) (jLoc l) := by fields [jStrs_within]
theorem jGlob_within {d} (g) : Within (d + 2) (jGlob g) := by cases g <;> fields [jStrs_within]
theorem jTargetShape_within {d} (s) : Within (d + 4) (jTargetShape s) := by
  cases s <;> fields [jStrs_within, within_map jStrs_within, within_map jGlob_within]
theorem jTarget_within {d} (t) : Within (d + 5) (jTarget t) := by
  fields [jLoc_within, jTargetShape_within]
theorem jMapping_within {d} (m) : Within d (jMapping m) := by cases m <;> exact .str
theorem jPackage_within {d} (p) : Within (d + 7) (jPackage p) := by
  fields [jMapping_within, within_map jTarget_within, jStrs_within]
theorem jInput_within {d} (i) : Within (d + 1) (jInput i) := by fields []
theorem jBuild_within {d} (b) : Within (d + 9) (jBuild b) := by
  fields [within_map jInput_within, within_map jPackage_within, within_map jLoc_within]
theorem jRole_within {d} (r) : Within d (jRole r) := by cases r <;> exact .str
theorem jField_within {d} (f) : Within (d + 1) (jField f) := by fields []
theorem jEntry_within {d} (e) : Within (d + 3) (jEntry e) := by fields [within_map jField_within]
theorem jProblem_within {d} (p) : Within (d + 2) (jProblem p) := by
  cases p <;> fields [jStrs_within]
theorem jSkip_within {d} (s) : Within d (jSkip s) := by cases s <;> exact .str
theorem jExclusion_within {d} (e) : Within d (jExclusion e) := by cases e <;> exact .str
theorem jFile_within {d} (f) : Within (d + 5) (jFile f) := by
  obtain ⟨x, _, _, _ | _ | _ | ⟨_, _ | _⟩ | _⟩ := f <;> cases x <;> simp only [jFile, outcomeFields] <;>
    fields [jRole_within, within_map jEntry_within, jProblem_within, jSkip_within,
      jExclusion_within]

/-- Ten levels hold every line, and its names differ. -/
theorem lines_within {s : Snapshot} : ∀ v ∈ s.lines, Within 10 v := by
  simp only [lines, List.mem_cons, List.mem_append, List.mem_map]
  rintro _ (rfl | ⟨b, -, rfl⟩ | ⟨f, -, rfl⟩)
  exacts [jManifest_within _, jBuild_within b, jFile_within f]

/-- Only a number can be too large to write. -/
theorem fits_iff {s : Snapshot} : s.Fits ↔ ∀ v ∈ s.lines, ∀ n ∈ v.numbers, n ≤ Query.maxNumber :=
  ⟨fun h v hv => (h v hv).numbers_le, fun h v hv => (lines_within v hv).fitsAt (h v hv)⟩

end Mitos.Snapshot
