module

public import Mitos.Core.Respond.Go
public import Mitos.Core.Respond.Trace
public import Mitos.Impl.Query
public import Mitos.Impl.Respond
public import Mitos.Impl.Respond.Trace
public import Mitos.Proofs.Query
public import Mitos.Proofs.Respond
public import Mitos.Proofs.Rules.Grpc
public import MitosRun.ImpactAnswer
public import MitosRun.Saved
public import MitosRun.Sha256

@[expose] public section

/-!
The one answer that a query command shows, as text or as JSON (#1366). `Impl.Respond.respond` works it out, or
`Impact.respond` for a query about Lean imports (#1391), and `Impl.Query.print` writes it. All three are proved. What this file adds is the reading of the file and its
errors, and the theorems say that nothing is lost between the bytes of the file and those of the document.
-/

namespace MitosRun.Answer

open Mitos Mitos.Query

/-- The code of a file that is not a snapshot of this version. -/
def failure (r : Snapshot.Refusal) : Failure :=
  ⟨match r with
    | .version _ | .rules _ => .unsupportedSnapshotVersion
    | .malformed => .malformedSnapshot, refusalWhy r⟩

/-- A snapshot is named by the digest of its bytes, as `mitos verify` prints it. -/
def request (b : ByteArray) (q : Query) (scopes : List Scope) : Request :=
  ⟨"sha256:" ++ Sha256.hex b, q, scopes⟩

/-- The rules behind a query. A trace has a view of its own, so a scan that lacks one of its types still
answers about dependencies. A query about imports takes neither. -/
def rules : Query → Respond.View
  | .trace .. => Respond.Trace.view
  | _ => Respond.Go.view

theorem rules_ok (q : Query) (s : Snapshot) : (rules q).Ok s := by
  cases q <;> first | exact Respond.Trace.view_ok s | exact Respond.Go.view_ok s

/-- `rules`, with the `go.mod` lines looked up. -/
def quick : Query → Respond.View
  | .trace .. => Impl.Respond.Trace.view
  | _ => Respond.Go.view

theorem quick_eq (q : Query) : quick q = rules q := by
  cases q <;> first
    | rfl
    | exact congrArg Respond.Trace.over (funext fun _ => Impl.Rules.Grpc.withLines_eq ..)

/-- The response to a query of the bytes of a file. -/
def answer (b : ByteArray) (q : Query) (scopes : List Scope) : Response :=
  match Impl.Snapshot.read b with
  | .error r => .error (failure r)
  | .ok s =>
    if q.aboutImports then Impact.respond s (request b q scopes)
    else Impl.Respond.respond (quick q) s (request b q scopes)

/-- The body and the evidence are those of the rules, and for imports those of `Mitos.Modules`. -/
def Exact (s : Snapshot) (req : Request) (r : Result) : Prop :=
  if req.query.aboutImports then Impact.Holds s req r.body
  else Respond.AnswersExact (rules req.query) s req r

/-- The scan looked for each type that the query needs. -/
def Covered (s : Snapshot) (q : Query) : Prop :=
  if q.aboutImports then Modules.Covered s else Respond.Covered (rules q) s

/-- **An answer is that of the snapshot.** It is well formed, repeats the request, holds no diagnostic, and
gives the gaps, answers, supports and reasons of the rules in that snapshot, and no other. -/
theorem answer_right {b : ByteArray} {q : Query} {scopes : List Scope} {r : Result}
    (h : answer b q scopes = .result r) :
    ∃ s : Snapshot, s.Ok ∧ b = s.encoding ∧ r.Ok ∧ r.request = request b q scopes ∧ r.diagnostics = [] ∧
      Respond.CoverageExact s r ∧ Exact s (request b q scopes) r := by
  unfold answer at h
  split at h
  · cases h
  next s hs =>
    obtain ⟨ok, -, hb⟩ := (Proofs.Snapshot.read_exact b s).1 hs
    refine ⟨s, ok, hb, ?_⟩
    unfold Exact
    split at h
    next hq =>
      rw [show (request b q scopes).query.aboutImports = true from hq]
      exact Impact.respond_right ok h
    next hq =>
      rw [show (request b q scopes).query.aboutImports = false by simpa [request] using hq]
      rw [quick_eq] at h
      have hv := rules_ok q s
      obtain ⟨h1, h2, h3⟩ := Proofs.respond_correct .respond_ok _ _ _ ok hv r h
      exact ⟨h1, h2, h3, Proofs.respond_correct .respond_coverage _ _ _ ok hv r h,
        Proofs.respond_correct .respond_answers _ _ _ ok hv r h⟩

/-- **An error has the right code.** It is that of the reader for bytes that no scan writes, and else
`invalid_request` for a request that is not well formed or names no build context of the snapshot,
`incomplete_scan`, or `malformed_snapshot` for contexts that no answer about imports can tell apart. -/
theorem answer_error {b : ByteArray} {q : Query} {scopes : List Scope} {e : Failure}
    (h : answer b q scopes = .error e) :
    (∃ r, Impl.Snapshot.read b = .error r ∧ e = failure r) ∨
      ∃ s : Snapshot, s.Ok ∧ b = s.encoding ∧
        ((e.code = .invalidRequest ∧ (¬ (request b q scopes).Ok ∨
            ∃ c ∈ q.context, c ∉ (contexts s).map (·.name))) ∨
          (e.code = .incompleteScan ∧ (request b q scopes).Ok ∧ ¬ Covered s q) ∨
          (e.code = .malformedSnapshot ∧ (request b q scopes).Ok ∧ q.aboutImports = true ∧
            ¬ Rules.LeanImport.Valid (contexts s))) := by
  unfold answer at h
  split at h
  next r hr => cases h; exact .inl ⟨r, hr, rfl⟩
  next s hs =>
    obtain ⟨ok, -, hb⟩ := (Proofs.Snapshot.read_exact b s).1 hs
    refine .inr ⟨s, ok, hb, ?_⟩
    unfold Covered
    split at h
    next ha =>
      rw [ite_eq_left ha]
      rcases Impact.respond_error h with ⟨h1, h2 | h2 | h2⟩ | h2 | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, .inl h2⟩
      · exact absurd (h2.symm.trans ha) (by simp)
      · exact .inl ⟨h1, .inr h2⟩
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, h2, ha, h3⟩)
    next ha =>
      rw [ite_eq_right ha]
      have takes : Respond.Takes (request b q scopes) ↔ (request b q scopes).Ok :=
        ⟨fun h => h.1, fun h => ⟨h, by simpa [request] using ha⟩⟩
      rw [quick_eq] at h
      obtain ⟨h1, h2, h3⟩ := Proofs.respond_correct .respond_refuses _ _ (request b q scopes) ok
        (rules_ok q s)
      simp only [h, takes, Response.error.injEq, reduceCtorEq, exists_false, iff_false, not_and] at h1 h2 h3
      by_cases hq : (request b q scopes).Ok
      · obtain ⟨m, rfl⟩ := h2.1 ⟨hq, h3 hq⟩
        exact .inr (.inl ⟨rfl, hq, h3 hq⟩)
      · obtain ⟨m, rfl⟩ := h1.1 hq
        exact .inl ⟨rfl, .inl hq⟩

/-- **The document reads back as the response that it was written from**, whatever that is. -/
theorem document_reads_back {b d : ByteArray} {q : Query} {scopes : List Scope}
    (h : Impl.Query.print (answer b q scopes) = some d) :
    Impl.Query.parse d = some (answer b q scopes) := by
  have ok : (answer b q scopes).Ok := by
    cases hr : answer b q scopes with
    | error e => trivial
    | result r => exact (answer_right hr).choose_spec.2.2.1
  have := Proofs.response_correct .bytes_round_trip _ ok ((Proofs.response_correct .print_exact _ _).1 h).1
  simpa [h] using this

/-- An answer that is not about imports has a document. Only a snapshot with more than 2^53 - 1 gaps or unreadable paths could have none. -/
theorem document_exists {b : ByteArray} {q : Query} {scopes : List Scope} {r : Result} {s : Snapshot}
    (hs : Impl.Snapshot.read b = .ok s) (hq : q.aboutImports = false)
    (h : answer b q scopes = .result r)
    (hu : Respond.unnamed s ≤ maxNumber) (hg : (Respond.gapsOf s).length ≤ maxNumber) :
    ∃ d, Impl.Query.print (.result r) = some d := by
  obtain ⟨ok, fits, -⟩ := (Proofs.Snapshot.read_exact b s).1 hs
  simp only [answer, hs, hq, Bool.false_eq_true, ite_false, quick_eq] at h
  exact ⟨_, (Proofs.response_correct .print_exact _ _).2
    ⟨Proofs.respond_correct .respond_fits _ _ _ ok (rules_ok q s) r h fits hu hg, rfl⟩⟩

end MitosRun.Answer
