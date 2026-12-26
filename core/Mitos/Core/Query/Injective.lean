module

public import Mitos.Core.Query.Schema
public import Mitos.Core.Query.Codec
public import Mathlib.Data.List.Nodup

public section

/-! The schema keeps all of a response: two responses never have one encoding. -/

namespace Mitos.Query

open Rules (Key)

theorem arr_map {α : Type} {f : α → J} (h : ∀ a b, f a = f b ↔ a = b) (xs ys : List α) :
    xs.map f = ys.map f ↔ xs = ys :=
  List.map_inj_right fun a b => (h a b).1

theorem str_inj (a b : String) : JsonText.Value.str a = .str b ↔ a = b := by simp
theorem num_inj (a b : Nat) : JsonText.Value.num a = .num b ↔ a = b := by simp
theorem jStrs_inj (a b : List String) : jStrs a = jStrs b ↔ a = b := by
  simp [jStrs, arr_map str_inj]
theorem jNums_inj (a b : List Nat) : jNums a = jNums b ↔ a = b := by simp [jNums, arr_map num_inj]
theorem jSpan_inj (a b : Span) : jSpan a = jSpan b ↔ a = b := by
  cases a; cases b; simp [jSpan]
theorem jIdentity_inj (a b : Identity) : jIdentity a = jIdentity b ↔ a = b := by
  cases a; cases b; simp [jIdentity]
theorem jScope_inj (a b : Scope) : jScope a = jScope b ↔ a = b := by
  cases a <;> cases b <;> simp [jScope]
theorem jRole_inj (a b : Role) : jRole a = jRole b ↔ a = b := by
  cases a <;> cases b <;> simp [jRole]
theorem jStatus_inj (a b : Status) : jStatus a = jStatus b ↔ a = b := by
  cases a <;> cases b <;> simp [jStatus]
theorem jAssumption_inj (a b : Assumption) : jAssumption a = jAssumption b ↔ a = b := by
  cases a <;> cases b <;> simp [jAssumption]
theorem jFile_inj (a b : FileRef) : jFile a = jFile b ↔ a = b := by cases a; cases b; simp [jFile]
theorem jSubject_inj (a b : Subject) : jSubject a = jSubject b ↔ a = b := by
  cases a <;> cases b <;> simp [jSubject, jFile_inj]
theorem jQuery_inj (a b : Query) : jQuery a = jQuery b ↔ a = b := by
  cases a with
  | trace _ _ _ e => cases b with
    | trace _ _ _ e' => cases e <;> cases e' <;> simp [jQuery, opt]
    | _ => simp [jQuery]
  | consumers k _ => cases b with
    | consumers k' _ => cases k <;> cases k' <;> simp [jQuery, opt]
    | _ => simp [jQuery]
  | impact _ c => cases b with
    | impact _ c' => cases c <;> cases c' <;> simp [jQuery, opt, jSubject_inj]
    | _ => simp [jQuery]
  | path _ _ n c => cases b with
    | path _ _ n' c' =>
      cases n <;> cases n' <;> cases c <;> cases c' <;> simp [jQuery, opt, jFile_inj]
    | _ => simp [jQuery]
  | _ => cases b <;> simp [jQuery]
theorem jRequest_inj (a b : Request) : jRequest a = jRequest b ↔ a = b := by
  cases a; cases b; simp [jRequest, jQuery_inj, arr_map jScope_inj]
theorem Topic.code_inj (a b : Topic) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> simp [Topic.code]
theorem Outcome.code_inj (a b : Outcome) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> simp [Outcome.code]
theorem jKey_inj (a b : Key) : jKey a = jKey b ↔ a = b := by
  cases a; cases b; simp [jKey, jStrs_inj, jNums_inj]
theorem jValue_inj (a b : Rules.Value) : jValue a = jValue b ↔ a = b := by
  cases a with
  | registration _ p => cases b with
    | registration _ p' => cases p <;> cases p' <;> simp [jValue, opt]
    | _ => simp [jValue]
  | _ => cases b <;> simp [jValue]
theorem jWitness_inj (a b : Witness) : jWitness a = jWitness b ↔ a = b := by
  cases a; cases b; simp [jWitness, jKey_inj, arr_map jAssumption_inj, jStatus_inj]
theorem jAnswer_inj (a b : Answer) : jAnswer a = jAnswer b ↔ a = b := by
  cases a; cases b; simp [jAnswer, jValue_inj, arr_map jWitness_inj]
theorem jEnvName_inj (a b : EnvName) : jEnvName a = jEnvName b ↔ a = b := by
  cases a; cases b; simp [jEnvName, jNums_inj]
theorem jReason_inj (a b : Reason) : jReason a = jReason b ↔ a = b := by
  cases a <;> cases b <;>
    simp [jReason, arr_map jEnvName_inj, jStrs_inj, jNums_inj, Topic.code_inj, Outcome.code_inj]
theorem jFinding_inj (a b : Finding) : jFinding a = jFinding b ↔ a = b := by
  obtain ⟨_, _, e, _, _, _, _⟩ := a; obtain ⟨_, _, e', _, _, _, _⟩ := b
  cases e <;> cases e' <;>
    simp [jFinding, opt, Topic.code_inj, Outcome.code_inj, arr_map jAnswer_inj, arr_map jReason_inj,
      jNums_inj]
theorem FileGap.code_inj (a b : FileGap) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> simp [FileGap.code]
theorem jGap_inj (a b : Gap) : jGap a = jGap b ↔ a = b := by
  cases a with
  | file _ _ e o _ => cases b with
    | file _ _ e' o' _ =>
      cases e <;> cases e' <;> cases o <;> cases o' <;> simp [jGap, opt, FileGap.code_inj, jRole_inj]
    | _ => simp [jGap]
  | question _ e _ => cases b with
    | question _ e' _ => cases e <;> cases e' <;> simp [jGap, opt, Topic.code_inj]
    | _ => simp [jGap]
  | _ => cases b <;> simp [jGap]
theorem jCoverage_inj (a b : Coverage) : jCoverage a = jCoverage b ↔ a = b := by
  cases a; cases b; simp [jCoverage, arr_map jGap_inj]
theorem jExclusion_inj (a b : Exclusion) : jExclusion a = jExclusion b ↔ a = b := by
  cases a <;> cases b <;> simp [jExclusion]
theorem jExcluded_inj (a b : Excluded) : jExcluded a = jExcluded b ↔ a = b := by
  cases a; cases b; simp [jExcluded, jExclusion_inj]
theorem jTrace_inj (a b : Trace) : jTrace a = jTrace b ↔ a = b := by
  cases a <;> cases b <;>
    simp [jTrace, jNums_inj, arr_map jFinding_inj, arr_map jExcluded_inj, arr_map jNums_inj]
theorem dependencyFields_inj (a b : Dependencies) :
    dependencyFields a = dependencyFields b ↔ a = b := by
  cases a; cases b; simp [dependencyFields, jNums_inj, arr_map jFinding_inj]
theorem jEdge_inj (a b : RepoEdge) : jEdge a = jEdge b ↔ a = b := by
  obtain ⟨⟨_, _, _, _⟩, _, _⟩ := a; obtain ⟨⟨_, _, _, _⟩, _, _⟩ := b
  simp [jEdge, jIdentity_inj, jScope_inj, jStrs_inj, jKey_inj, and_assoc]
theorem jStep_inj (a b : ImportStep) : jStep a = jStep b ↔ a = b := by
  cases a; cases b; simp [jStep, jFile_inj, arr_map jWitness_inj]
theorem jImportReason_inj (a b : ImportReason) : jImportReason a = jImportReason b ↔ a = b := by
  cases a <;> cases b <;> simp [jImportReason, jFile_inj]
theorem jImportGap_inj (a b : ImportGap) : jImportGap a = jImportGap b ↔ a = b := by
  cases a <;> cases b <;> simp [jImportGap, jFile_inj, jImportReason_inj]
theorem jAffected_inj {α : Type} {name : String} {f : α → J} (h : ∀ a b, f a = f b ↔ a = b)
    (a b : Modules.Affected α) : jAffected name f a = jAffected name f b ↔ a = b := by
  cases a; cases b; simp [jAffected, h, jNums_inj, jStatus_inj]
theorem jRouteList_inj (a b : RouteList) : jRouteList a = jRouteList b ↔ a = b := by
  cases a; cases b; simp [jRouteList, arr_map jNums_inj]
theorem jReached_inj (a b : Reached) : jReached a = jReached b ↔ a = b := by
  cases a with
  | routes _ l _ => cases b with
    | routes _ l' _ => cases l <;> cases l' <;> simp [jReached, opt, jNums_inj, jRouteList_inj]
    | _ => simp [jReached]
  | _ =>
    cases b <;> simp [jReached, jStrs_inj, arr_map (jAffected_inj jFile_inj), arr_map (jAffected_inj str_inj)]
theorem jImportAnswer_inj (a b : ImportAnswer) : jImportAnswer a = jImportAnswer b ↔ a = b := by
  cases a; cases b
  simp [jImportAnswer, jReached_inj, arr_map jStep_inj, arr_map jImportGap_inj, jNums_inj]
theorem jBody_inj (a b : Body) : jBody a = jBody b ↔ a = b := by
  cases a with
  | trace t => cases b <;> simp [jBody, jTrace_inj]
  | dependencies d => cases b <;> simp [jBody, dependencyFields_inj]
  | graph d es =>
    cases b with
    | trace t => simp [jBody]
    | dependencies d' => simp [jBody]
    | imports x => simp [jBody]
    | graph d' es' =>
      obtain ⟨_, _, _⟩ := d; obtain ⟨_, _, _⟩ := d'
      simp [jBody, dependencyFields, jNums_inj, arr_map jFinding_inj, arr_map jEdge_inj, and_assoc]
  | imports x =>
    cases b with
    | imports y => cases x; cases y; simp [jBody, jStrs_inj, arr_map jImportAnswer_inj]
    | _ => simp [jBody]
theorem jField_inj (a b : Field) : jField a = jField b ↔ a = b := by
  obtain ⟨_, ⟨_, _⟩, _⟩ := a; obtain ⟨_, ⟨_, _⟩, _⟩ := b; simp [jField, and_assoc]
theorem jPlaced_inj (a b : Run.Placed) : jPlaced a = jPlaced b ↔ a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, i, _, ⟨_, _⟩⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, i', _, ⟨_, _⟩⟩ := b
  cases i <;> cases i' <;>
    simp [jPlaced, opt, jRole_inj, jScope_inj, jAssumption_inj, jIdentity_inj, jSpan_inj,
      arr_map jField_inj] <;> tauto
theorem jNote_inj (a b : Note) : jNote a = jNote b ↔ a = b := by
  cases a; cases b; simp [jNote, jStrs_inj]
theorem jPlace_inj (a b : Place) : jPlace a = jPlace b ↔ a = b := by
  obtain ⟨_, p, s, t⟩ := a; obtain ⟨_, p', s', t'⟩ := b
  cases p <;> cases p' <;> cases s <;> cases s' <;> cases t <;> cases t' <;>
    simp [jPlace, opt, jSpan_inj]
theorem Found.code_inj (a b : Found) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> simp [Found.code]
theorem jDiagnosticSupport_inj (a b : DiagnosticSupport) :
    jDiagnosticSupport a = jDiagnosticSupport b ↔ a = b := by
  cases a; cases b; simp [jDiagnosticSupport, jNums_inj, arr_map jNote_inj]
theorem jDiagnosticAnswer_inj (a b : DiagnosticAnswer) :
    jDiagnosticAnswer a = jDiagnosticAnswer b ↔ a = b := by
  obtain ⟨_, p, s, _, _⟩ := a; obtain ⟨_, p', s', _, _⟩ := b
  cases p <;> cases p' <;> cases s <;> cases s' <;>
    simp [jDiagnosticAnswer, opt, arr_map jDiagnosticSupport_inj]
theorem jDiagnostic_inj (a b : Diagnostic) : jDiagnostic a = jDiagnostic b ↔ a = b := by
  obtain ⟨⟨_, _, _⟩, _, _, _, s, _, l, _, _, _, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _, _, _, s', _, l', _, _, _, _⟩ := b
  cases s <;> cases s' <;> cases l <;> cases l' <;>
    simp [jDiagnostic, opt, Found.code_inj, Bound.ext_iff, arr_map jDiagnosticAnswer_inj,
      arr_map jNote_inj, arr_map jPlace_inj, and_assoc]
theorem jResult_inj (a b : Result) : jResult a = jResult b ↔ a = b := by
  obtain ⟨_, ⟨⟩, _, _, _, _⟩ := a; obtain ⟨_, ⟨⟩, _, _, _, _⟩ := b
  simp [jResult, jRequest_inj, jBody_inj, jCoverage_inj, arr_map jPlaced_inj,
    arr_map jDiagnostic_inj]
theorem ErrorCode.code_inj (a b : ErrorCode) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> simp [ErrorCode.code]

/-- Nothing of a response is lost in its JSON, and a result is never an error. -/
theorem encode_injective : Function.Injective encode := by
  intro a b h
  cases a with
  | result r => cases b with
    | result s => simpa [encode, jResult_inj] using h
    | error e => simp [encode] at h
  | error e => cases b with
    | result s => simp [encode] at h
    | error f => cases e; cases f; simpa [encode, ErrorCode.code_inj] using h

open Classical in
/-- The schema statement can be met: some decoder is exact for `encode`. -/
theorem schema_satisfiable : ∃ d, SchemaExact encode d := by
  refine ⟨fun j => if h : ∃ r : Response, r.Ok ∧ encode r = j then some h.choose else none,
    fun j r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · dsimp only at h
    split at h
    · rename_i hx; cases h; exact hx.choose_spec
    · cases h
  · have hx : ∃ r : Response, r.Ok ∧ encode r = j := ⟨r, h⟩
    simp only [hx, dite_eq_left]
    exact congrArg some (encode_injective (hx.choose_spec.2.trans h.2.symm))

end Mitos.Query
