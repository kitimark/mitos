module

public import Mitos.Core.Query.Injective
public import Mitos.Impl.Query
public import Mitos.Proofs.JsonText

public section

/-! `lookResponse` undoes `encode`, and the check in `decode` does the rest. -/

namespace Mitos.Proofs.Query

open Mitos.Query Mitos.Impl.Query

/-! ## `same` is equality -/

mutual

theorem same_iff : ∀ {a b : J}, same a b = true ↔ a = b
  | .bool _, b | .num _, b | .str _, b => by cases b <;> simp [same]
  | .arr xs, b => by cases b <;> simp [same, sameItems_iff (xs := xs)]
  | .obj ms, b => by cases b <;> simp [same, sameMembers_iff (ms := ms)]

theorem sameItems_iff : ∀ {xs ys : List J}, same.items xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [same.items]
  | x :: xs, ys => by
    cases ys <;> simp [same.items, same_iff (a := x), sameItems_iff (xs := xs)]

theorem sameMembers_iff : ∀ {ms ns : List (String × J)}, same.members ms ns = true ↔ ms = ns
  | [], ns => by cases ns <;> simp [same.members]
  | (k, x) :: ms, ns => by
    cases ns <;> simp [same.members, same_iff (a := x), sameMembers_iff (ms := ms), Prod.ext_iff]

end

/-! ## `lookResponse` undoes `encode`, object by object -/

theorem list_map {α : Type} {f : J → Option α} {g : α → J} (h : ∀ a, f (g a) = some a)
    (xs : List α) : asList f (.arr (xs.map g)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [asList]

theorem strs_eq (xs) : asList asStr (jStrs xs) = some xs := list_map (g := .str) (fun _ => rfl) xs
theorem nums_eq (xs) : asList asNum (jNums xs) = some xs := list_map (g := .num) (fun _ => rfl) xs

/-- Look each field up in the object that `encode` writes. -/
macro "found" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [J.get, J.opt, Mitos.Query.opt, List.lookup, asStr, asNum, asBool, strs_eq, nums_eq, $ts,*])

theorem span_eq (a : Span) : lookSpan (jSpan a) = some a := by
  found [lookSpan, jSpan]
theorem identity_eq (a : Identity) : lookIdentity (jIdentity a) = some a := by
  found [lookIdentity, jIdentity]
theorem scope_eq (a : Scope) : lookScope (jScope a) = some a := by
  cases a <;> rfl
theorem role_eq (a : Role) : lookRole (jRole a) = some a := by
  cases a <;> rfl
theorem status_eq (a : Status) : lookStatus (jStatus a) = some a := by
  cases a <;> rfl
theorem assumption_eq (a : Assumption) : lookAssumption (jAssumption a) = some a := by
  cases a <;> found [lookAssumption, jAssumption]
theorem file_eq (a : FileRef) : lookFile (jFile a) = some a := by found [lookFile, jFile]
theorem subject_eq (a : Subject) : lookSubject (jSubject a) = some a := by
  cases a <;> found [lookSubject, jSubject, file_eq]
theorem query_eq (a : Query) : lookQuery (jQuery a) = some a := by
  rcases a with ⟨_, _, _, _ | _⟩ | _ | ⟨_ | _, _⟩ | _ | _ | ⟨_, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ <;>
    found [lookQuery, jQuery, file_eq, subject_eq]
theorem request_eq (a : Request) : lookRequest (jRequest a) = some a := by
  found [lookRequest, jRequest, query_eq, list_map scope_eq]
theorem topic_eq (a : Topic) : lookTopic (.str a.code) = some a := by cases a <;> rfl
theorem outcome_eq (a : Outcome) : lookOutcome (.str a.code) = some a := by cases a <;> rfl
theorem key_eq (a : Rules.Key) : lookKey (jKey a) = some a := by
  found [lookKey, jKey]
theorem value_eq (a : Rules.Value) : lookValue (jValue a) = some a := by
  rcases a with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ <;> found [lookValue, jValue]
theorem witness_eq (a : Witness) : lookWitness (jWitness a) = some a := by
  found [lookWitness, jWitness, key_eq, list_map assumption_eq, status_eq]
theorem answer_eq (a : Answer) : lookAnswer (jAnswer a) = some a := by
  found [lookAnswer, jAnswer, value_eq, list_map witness_eq]
theorem envName_eq (a : EnvName) : lookEnvName (jEnvName a) = some a := by
  found [lookEnvName, jEnvName]
theorem reason_eq (a : Reason) : lookReason (jReason a) = some a := by
  cases a <;> found [lookReason, jReason, list_map envName_eq, topic_eq, outcome_eq]
theorem finding_eq (a : Finding) : lookFinding (jFinding a) = some a := by
  rcases a with ⟨_, _, _ | _, _, _, _, _⟩ <;>
    found [lookFinding, jFinding, topic_eq, outcome_eq, list_map answer_eq, list_map reason_eq]
theorem fileGap_eq (a : FileGap) : lookFileGap (.str a.code) = some a := by cases a <;> rfl
theorem gap_eq (a : Gap) : lookGap (jGap a) = some a := by
  rcases a with ⟨_, _, _ | _, _ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ <;>
    found [lookGap, jGap, fileGap_eq, topic_eq, role_eq]
theorem coverage_eq (a : Coverage) : lookCoverage (jCoverage a) = some a := by
  found [lookCoverage, jCoverage, list_map gap_eq]
theorem exclusion_eq (a : Exclusion) : lookExclusion (jExclusion a) = some a := by cases a <;> rfl
theorem excluded_eq (a : Excluded) : lookExcluded (jExcluded a) = some a := by
  found [lookExcluded, jExcluded, exclusion_eq]
theorem trace_eq (a : Trace) : lookTrace (jTrace a) = some a := by
  cases a <;> found [lookTrace, jTrace, list_map finding_eq, list_map excluded_eq, list_map nums_eq]
theorem edge_eq (a : RepoEdge) : lookEdge (jEdge a) = some a := by
  found [lookEdge, jEdge, identity_eq, scope_eq, key_eq]
theorem step_eq (a : ImportStep) : lookStep (jStep a) = some a := by
  found [lookStep, jStep, file_eq, list_map witness_eq]
theorem importReason_eq (a : ImportReason) : lookImportReason (jImportReason a) = some a := by
  cases a <;> found [lookImportReason, jImportReason, file_eq]
theorem importGap_eq (a : ImportGap) : lookImportGap (jImportGap a) = some a := by
  cases a <;> found [lookImportGap, jImportGap, file_eq, importReason_eq]
theorem affectedFile_eq (a : Mitos.Modules.Affected FileRef) :
    lookAffected "file" lookFile (jAffected "file" jFile a) = some a := by
  found [lookAffected, jAffected, file_eq, status_eq]
theorem affectedRepo_eq (a : Mitos.Modules.Affected String) :
    lookAffected "repo" asStr (jAffected "repo" .str a) = some a := by
  found [lookAffected, jAffected, status_eq]
theorem routeList_eq (a : RouteList) : lookRouteList (jRouteList a) = some a := by
  found [lookRouteList, jRouteList, list_map nums_eq]
theorem reached_eq (a : Reached) : lookReached (jReached a) = some a := by
  rcases a with _ | _ | _ | ⟨_, _ | _, _⟩ <;>
    found [lookReached, jReached, list_map affectedFile_eq, list_map affectedRepo_eq, routeList_eq]
theorem importAnswer_eq (a : ImportAnswer) : lookImportAnswer (jImportAnswer a) = some a := by
  found [lookImportAnswer, jImportAnswer, reached_eq, list_map step_eq, list_map importGap_eq]
theorem body_eq (a : Body) : lookBody (jBody a) = some a := by
  cases a <;>
    found [lookBody, lookDependencies, jBody, dependencyFields, trace_eq, list_map finding_eq,
      list_map edge_eq, list_map importAnswer_eq]
theorem field_eq (a : Field) : lookField (jField a) = some a := by
  found [lookField, lookSpan, jField]
theorem placed_eq (a : Run.Placed) : lookPlaced (jPlaced a) = some a := by
  rcases a with ⟨_, _, _, _, _, _, _, _, _ | _, _, _⟩ <;>
    found [lookPlaced, jPlaced, role_eq, scope_eq, assumption_eq, identity_eq, span_eq,
      list_map field_eq]
theorem note_eq (a : Note) : lookNote (jNote a) = some a := by
  found [lookNote, jNote]
theorem place_eq (a : Place) : lookPlace (jPlace a) = some a := by
  rcases a with ⟨_, _ | _, _ | _, _ | _⟩ <;> found [lookPlace, jPlace, span_eq]
theorem found_eq (a : Found) : lookFound (.str a.code) = some a := by cases a <;> rfl
theorem support_eq (a : DiagnosticSupport) : lookSupport (jDiagnosticSupport a) = some a := by
  found [lookSupport, jDiagnosticSupport, list_map note_eq]
theorem diagnosticAnswer_eq (a : DiagnosticAnswer) : lookDiagnosticAnswer (jDiagnosticAnswer a) = some a := by
  rcases a with ⟨_, _ | _, _ | _, _, _⟩ <;>
    found [lookDiagnosticAnswer, jDiagnosticAnswer, list_map support_eq]
theorem diagnostic_eq (a : Diagnostic) : lookDiagnostic (jDiagnostic a) = some a := by
  rcases a with ⟨_, _, _, _, _ | _, _, _ | _, _, _, _, _⟩ <;>
    found [lookDiagnostic, jDiagnostic, lookOrigin, lookBound, found_eq,
      list_map diagnosticAnswer_eq, list_map note_eq, list_map place_eq]
theorem result_eq (a : Result) : lookResult (jResult a) = some a := by
  rcases a with ⟨_, ⟨⟩, _, _, _, _⟩
  found [lookResult, jResult, request_eq, body_eq, coverage_eq, list_map placed_eq,
    list_map diagnostic_eq]
theorem errorCode_eq (a : ErrorCode) : lookErrorCode (.str a.code) = some a := by cases a <;> rfl

theorem lookResponse_encode (r : Response) : lookResponse (encode r) = some r := by
  cases r <;> found [lookResponse, encode, result_eq, lookFailure, errorCode_eq]

/-! ## The obligations -/

theorem schema_exact : SchemaExact encode decode := fun j r => by
  simp only [decode, Option.filter_eq_some_iff, Bool.and_eq_true, same_iff, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.2 ▸ lookResponse_encode r, h.2, h.1⟩⟩

theorem print_exact : PrintExact print := fun r b => JsonText.json_write_exact limits (encode r) b

theorem print_valid : PrintValid print := fun r b => JsonText.json_write_valid limits (encode r) b

theorem parse_exact : ParseExact parse := fun b r => by
  simp only [parse, Option.bind_eq_some_iff, schema_exact _ r, JsonText.json_read_exact limits _ b]
  constructor
  · rintro ⟨_, ⟨hd, hf⟩, ho, rfl⟩
    exact ⟨ho, hf, hd⟩
  · exact fun ⟨ho, hf, hd⟩ => ⟨_, ⟨hd, hf⟩, ho, rfl⟩

theorem parse_refuses : ParseRefuses parse := fun b r h => ((parse_exact b r).1 h).1

theorem bytes_round_trip : BytesRoundTrip Response.Fits print (·.bind parse) := fun r ho hf => by
  have hp := (print_exact r _).2 ⟨hf, rfl⟩
  exact hp ▸ (parse_exact _ r).2 ⟨ho, hf, print_valid r _ hp⟩

end Mitos.Proofs.Query

namespace Mitos.Proofs

theorem response_correct :
    Query.Correct ⟨Impl.Query.decode, Impl.Query.print, Impl.Query.parse⟩
  | .schema_exact     => Query.schema_exact
  | .print_exact      => Query.print_exact
  | .print_valid      => Query.print_valid
  | .parse_exact      => Query.parse_exact
  | .parse_refuses    => Query.parse_refuses
  | .bytes_round_trip => Query.bytes_round_trip

end Mitos.Proofs
