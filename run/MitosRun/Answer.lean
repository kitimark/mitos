module

public import Mitos.Core.Respond.Go
public import Mitos.Impl.Query
public import Mitos.Impl.Respond
public import Mitos.Proofs.Query
public import Mitos.Proofs.Respond
public import MitosRun.Saved
public import MitosRun.Sha256

@[expose] public section

/-!
The one answer that a query command shows, as text or as JSON (#1366). `Impl.Respond.respond` works it out and
`Impl.Query.print` writes it, and both are proved. What this file adds is the reading of the file and its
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

/-- The response to a query of the bytes of a file. -/
def answer (b : ByteArray) (q : Query) (scopes : List Scope) : Response :=
  match Impl.Snapshot.read b with
  | .error r => .error (failure r)
  | .ok s => Impl.Respond.respond Respond.Go.view s (request b q scopes)

/-- **An answer is that of the snapshot.** It is well formed, repeats the request, holds no diagnostic, and
gives the gaps, answers, supports and reasons of the rules in that snapshot, and no other. -/
theorem answer_right {b : ByteArray} {q : Query} {scopes : List Scope} {r : Result}
    (h : answer b q scopes = .result r) :
    ∃ s : Snapshot, s.Ok ∧ b = s.encoding ∧ r.Ok ∧ r.request = request b q scopes ∧ r.diagnostics = [] ∧
      Respond.CoverageExact s r ∧ Respond.AnswersExact Respond.Go.view s (request b q scopes) r := by
  unfold answer at h
  split at h
  · cases h
  next s hs =>
    obtain ⟨ok, -, hb⟩ := (Proofs.Snapshot.read_exact b s).1 hs
    have hv := Respond.Go.view_ok s
    obtain ⟨h1, h2, h3⟩ := Proofs.respond_correct .respond_ok _ _ _ ok hv r h
    exact ⟨s, ok, hb, h1, h2, h3, Proofs.respond_correct .respond_coverage _ _ _ ok hv r h,
      Proofs.respond_correct .respond_answers _ _ _ ok hv r h⟩

/-- **An error has the right code.** It is that of the reader for bytes that no scan writes, and else
`invalid_request` for a request that is not well formed, or `incomplete_scan`. -/
theorem answer_error {b : ByteArray} {q : Query} {scopes : List Scope} {e : Failure}
    (h : answer b q scopes = .error e) :
    (∃ r, Impl.Snapshot.read b = .error r ∧ e = failure r) ∨
      ∃ s : Snapshot, s.Ok ∧ b = s.encoding ∧
        ((e.code = .invalidRequest ∧ ¬ (request b q scopes).Ok) ∨
          (e.code = .incompleteScan ∧ (request b q scopes).Ok ∧ ¬ Respond.Covered Respond.Go.view s)) := by
  unfold answer at h
  split at h
  next r hr => cases h; exact .inl ⟨r, hr, rfl⟩
  next s hs =>
    obtain ⟨ok, -, hb⟩ := (Proofs.Snapshot.read_exact b s).1 hs
    obtain ⟨h1, h2, h3⟩ := Proofs.respond_correct .respond_refuses _ _ (request b q scopes) ok
      (Respond.Go.view_ok s)
    simp only [h, Response.error.injEq, reduceCtorEq, exists_false, iff_false, not_and] at h1 h2 h3
    refine .inr ⟨s, ok, hb, ?_⟩
    by_cases hq : (request b q scopes).Ok
    · obtain ⟨m, rfl⟩ := h2.1 ⟨hq, h3 hq⟩
      exact .inr ⟨rfl, hq, h3 hq⟩
    · obtain ⟨m, rfl⟩ := h1.1 hq
      exact .inl ⟨rfl, hq⟩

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

/-- An answer has a document. Only a snapshot with more than 2^53 - 1 gaps or unreadable paths could have none. -/
theorem document_exists {b : ByteArray} {q : Query} {scopes : List Scope} {r : Result} {s : Snapshot}
    (hs : Impl.Snapshot.read b = .ok s) (h : answer b q scopes = .result r)
    (hu : Respond.unnamed s ≤ maxNumber) (hg : (Respond.gapsOf s).length ≤ maxNumber) :
    ∃ d, Impl.Query.print (.result r) = some d := by
  obtain ⟨ok, fits, -⟩ := (Proofs.Snapshot.read_exact b s).1 hs
  simp only [answer, hs] at h
  exact ⟨_, (Proofs.response_correct .print_exact _ _).2
    ⟨Proofs.respond_correct .respond_fits _ _ _ ok (Respond.Go.view_ok s) r h fits hu hg, rfl⟩⟩

end MitosRun.Answer
