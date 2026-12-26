module

public import Mitos.Core.Query.Obligation
public import Mitos.Impl.JsonText

@[expose] public section

/-! The codec of responses. `lookResponse` finds each field by its name and is lenient about the rest. `decode`
then keeps a response only when it is well formed and `encode` gives the same JSON back, so nothing
else that `lookResponse` lets through gets out. -/

namespace Mitos.Impl.Query

open Mitos.Query

/-- Whether two values are the same, names and order included. -/
def same : J → J → Bool
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => items xs ys
  | .obj ms, .obj ns => members ms ns
  | _, _ => false
where
  items : List J → List J → Bool
    | [], [] => true
    | x :: xs, y :: ys => same x y && items xs ys
    | _, _ => false
  members : List (String × J) → List (String × J) → Bool
    | [], [] => true
    | (k, x) :: ms, (l, y) :: ns => k == l && same x y && members ms ns
    | _, _ => false

/-! ## Reading one field -/

def asStr : J → Option String | .str s => some s | _ => none
def asNum : J → Option Nat | .num n => some n | _ => none
def asBool : J → Option Bool | .bool b => some b | _ => none
def asList {α : Type} (f : J → Option α) : J → Option (List α) | .arr xs => xs.mapM f | _ => none

def J.get {α : Type} (j : J) (name : String) (f : J → Option α) : Option α :=
  match j with
  | .obj ms => (ms.lookup name).bind f
  | _ => none

/-- A field that may be left out. -/
def J.opt {α : Type} (j : J) (name : String) (f : J → Option α) : Option (Option α) :=
  match j with
  | .obj ms => match ms.lookup name with
    | none => some none
    | some x => (f x).map some
  | _ => none

/-! ## Each object of the schema -/

def lookSpan (j : J) : Option Span := return ⟨← J.get j "start" asNum, ← J.get j "len" asNum⟩
def lookIdentity (j : J) : Option Identity := return ⟨← J.get j "kind" asStr, ← J.get j "key" asStr⟩

def lookScope : J → Option Scope
  | .str "runtime" => some .runtime | .str "dev" => some .dev | .str "test" => some .test
  | .str "build" => some .build | _ => none
def lookRole : J → Option Role
  | .str "source" => some .source | .str "test" => some .test | .str "example" => some .example
  | .str "generated" => some .generated | .str "vendored" => some .vendored
  | .str "fixture" => some .fixture | _ => none
def lookStatus : J → Option Status
  | .str "confirmed" => some .confirmed | .str "inferred" => some .inferred | _ => none
def lookAssumption (j : J) : Option Assumption := do
  match ← J.get j "kind" asStr with
  | "extractor" => return .extractor (← J.get j "name" asStr)
  | "human_declared" => return .humanDeclaredOutsideSource (← J.get j "id" asStr)
  | "ai" => return .ai (← J.get j "id" asStr)
  | _ => none

def lookFile (j : J) : Option FileRef := return ⟨← J.get j "repo" asStr, ← J.get j "path" asStr⟩
def lookSubject (j : J) : Option Subject := do
  match ← J.get j "kind" asStr with
  | "file" => return .file (← J.get j "file" lookFile)
  | "repository" => return .repository (← J.get j "repo" asStr)
  | _ => none

def lookQuery (j : J) : Option Query := do
  match ← J.get j "kind" asStr with
  | "trace" =>
    return .trace (← J.get j "repo" asStr) (← J.get j "path" asStr) (← J.get j "byte" asNum)
      (← J.opt j "env" asStr)
  | "providers" => return .providers
  | "consumers" => return .consumers (← J.opt j "ident_kind" asStr) (← J.get j "key" asStr)
  | "explain" => return .explain (← J.get j "consumer" asStr) (← J.get j "provider" asStr)
  | "graph" => return .graph
  | "impact" => return .impact (← J.get j "subject" lookSubject) (← J.opt j "context" asStr)
  | "path" =>
    return .path (← J.get j "start" lookFile) (← J.get j "finish" lookFile)
      (← J.opt j "steps" asNum) (← J.opt j "context" asStr)
  | _ => none
def lookRequest (j : J) : Option Request :=
  return ⟨← J.get j "snapshot" asStr, ← J.get j "query" lookQuery, ← J.get j "scopes" (asList lookScope)⟩

def lookTopic : J → Option Topic
  | .str "dependency" => some .dependency | .str "operation" => some .operation
  | .str "contract" => some .contract | .str "registrations" => some .registrations
  | .str "definitions" => some .definitions | .str "destination" => some .destination
  | .str "source" => some .source | _ => none
def lookOutcome : J → Option Outcome
  | .str "unresolved" => some .unresolved | .str "one" => some .one
  | .str "alternatives" => some .alternatives | .str "conflict" => some .conflict | _ => none

def lookKey (j : J) : Option Rules.Key :=
  return ⟨← J.get j "rule" asStr, ← J.get j "param" (asList asStr), ← J.get j "support" (asList asNum)⟩
def lookValue (j : J) : Option Rules.Value := do
  match ← J.get j "kind" asStr with
  | "occurrence" => return .occurrence (← J.get j "id" asNum)
  | "operation" => return .operation (← J.get j "name" asStr)
  | "registration" => return .registration (← J.get j "id" asNum) (← J.opt j "program" asStr)
  | "definition" => return .definition (← J.get j "name" asStr)
  | "destination" => return .destination (← J.get j "env" asStr) (← J.get j "service" asStr)
  | "source" => return .source (← J.get j "program" asStr) (← J.get j "definition" asStr)
  | "file" => return .file (← J.get j "repo" asStr) (← J.get j "path" asStr)
  | _ => none
def lookWitness (j : J) : Option Witness :=
  return ⟨← J.get j "key" lookKey, ← J.get j "assumes" (asList lookAssumption),
    ← J.get j "status" lookStatus⟩
def lookAnswer (j : J) : Option Answer :=
  return ⟨← J.get j "value" lookValue, ← J.get j "witnesses" (asList lookWitness)⟩
def lookEnvName (j : J) : Option EnvName :=
  return ⟨← J.get j "name" asStr, ← J.get j "support" (asList asNum)⟩

def lookReason (j : J) : Option Reason := do
  match ← J.get j "kind" asStr with
  | "no_rule" => return .noRule
  | "no_environment" => return .noEnvironment (← J.get j "known" (asList lookEnvName))
  | "unknown_environment" => return .unknownEnvironment (← J.get j "known" (asList lookEnvName))
  | "stopped" =>
    return .stopped (← J.get j "rule" asStr) (← J.get j "param" (asList asStr))
      (← J.get j "support" (asList asNum)) (← J.get j "wants" (asList asStr))
  | "unlinked" => return .unlinked (← J.get j "support" (asList asNum)) (← J.get j "wants" (asList asStr))
  | "rests_on" => return .restsOn (← J.get j "question" lookTopic) (← J.get j "outcome" lookOutcome)
  | _ => none
def lookFinding (j : J) : Option Finding :=
  return ⟨← J.get j "question" lookTopic, ← J.get j "subject" asNum, ← J.opt j "env" asStr,
    ← J.get j "outcome" lookOutcome, ← J.get j "answers" (asList lookAnswer),
    ← J.get j "reasons" (asList lookReason), ← J.get j "gaps" (asList asNum)⟩

def lookFileGap : J → Option FileGap
  | .str "unaskable" => some .unaskable | .str "link" => some .link
  | .str "submodule" => some .submodule | .str "not_utf8" => some .notUtf8
  | .str "too_large" => some .tooLarge | .str "failed" => some .failed
  | .str "refused" => some .refused | _ => none
def lookGap (j : J) : Option Gap := do
  match ← J.get j "kind" asStr with
  | "file" =>
    return .file (← J.get j "repo" asStr) (← J.get j "path" asStr) (← J.opt j "extractor" asStr)
      (← J.opt j "role" lookRole) (← J.get j "why" lookFileGap)
  | "form" => return .form (← J.get j "id" asNum)
  | "question" =>
    return .question (← J.get j "question" lookTopic) (← J.opt j "env" asStr)
      (← J.get j "why" asStr)
  | "unnamed" => return .unnamed (← J.get j "count" asNum)
  | _ => none
def lookCoverage (j : J) : Option Coverage :=
  return ⟨← J.get j "read" asNum, ← J.get j "excluded" asNum, ← J.get j "gaps" (asList lookGap)⟩

def lookExclusion : J → Option Exclusion
  | .str "vendored" => some .vendored | .str "testdata" => some .testdata
  | .str "ignored" => some .ignored | _ => none
def lookExcluded (j : J) : Option Excluded :=
  return ⟨← J.get j "extractor" asStr, ← J.get j "why" lookExclusion⟩

def lookTrace (j : J) : Option Trace := do
  match ← J.get j "kind" asStr with
  | "no_file" => return .noFile (← J.get j "gaps" (asList asNum)) (← J.get j "excluded" (asList lookExcluded))
  | "no_site" =>
    return .noSite (← J.get j "gaps" (asList asNum)) (← J.get j "excluded" (asList lookExcluded))
      (← J.get j "clients" (asList (asList asNum)))
  | "choose" => return .choose (← J.get j "sites" (asList asNum))
  | "site" => return .site (← J.get j "id" asNum) (← J.get j "findings" (asList lookFinding))
  | _ => none
def lookDependencies (j : J) : Option Dependencies :=
  return ⟨← J.get j "providers" (asList asNum), ← J.get j "findings" (asList lookFinding),
    ← J.get j "unlisted" asNum⟩
def lookEdge (j : J) : Option RepoEdge :=
  return ⟨⟨← J.get j "consumer" asStr, ← J.get j "provider" asStr, ← J.get j "ident" lookIdentity,
    ← J.get j "scope" lookScope⟩, ← J.get j "through" (asList asStr), ← J.get j "key" lookKey⟩
def lookStep (j : J) : Option ImportStep :=
  return ⟨← J.get j "import" asNum, ← J.get j "file" lookFile, ← J.get j "witnesses" (asList lookWitness)⟩
def lookImportReason (j : J) : Option ImportReason := do
  match ← J.get j "kind" asStr with
  | "not_pinned" => return .notPinned (← J.get j "file" lookFile)
  | "no_file" => return .noFile (← J.get j "file" lookFile)
  | "no_target" => return .noTarget
  | "executable_root" => return .executableRoot (← J.get j "package" asStr) (← J.get j "target" asStr)
  | "toolchain" => return .toolchain
  | "unsupported_part" => return .unsupportedPart
  | "no_context" => return .noContext
  | _ => none
def lookImportGap (j : J) : Option ImportGap := do
  match ← J.get j "kind" asStr with
  | "context" => return .context (← J.get j "why" asStr)
  | "unread" => return .unread (← J.get j "file" lookFile)
  | "unresolved" => return .unresolved (← J.get j "import" asNum) (← J.get j "why" lookImportReason)
  | "outside" => return .outside (← J.get j "file" lookFile)
  | "unlisted" => return .unlisted (← J.get j "repo" asStr)
  | _ => none
def lookAffected {α : Type} (name : String) (f : J → Option α) (j : J) : Option (Modules.Affected α) :=
  return ⟨← J.get j name f, ← J.get j "distance" asNum, ← J.get j "supports" (asList asNum),
    ← J.get j "status" lookStatus⟩
def lookRouteList (j : J) : Option RouteList :=
  return ⟨← J.get j "routes" (asList (asList asNum)), ← J.get j "longer" asBool⟩
def lookReached (j : J) : Option Reached := do
  match ← J.get j "kind" asStr with
  | "unknown" => return .unknown (← J.get j "what" (asList asStr))
  | "files" => return .files (← J.get j "files" (asList (lookAffected "file" lookFile)))
  | "repositories" => return .repositories (← J.get j "repositories" (asList (lookAffected "repo" asStr)))
  | "routes" =>
    return .routes (← J.get j "bound" asNum) (← J.opt j "listed" lookRouteList)
      (← J.get j "sole" (asList asNum))
  | _ => none
def lookImportAnswer (j : J) : Option ImportAnswer :=
  return ⟨← J.get j "context" asStr, ← J.get j "found" lookReached, ← J.get j "steps" (asList lookStep),
    ← J.get j "gaps" (asList lookImportGap), ← J.get j "likely" (asList asNum)⟩
def lookBody (j : J) : Option Body := do
  match ← J.get j "kind" asStr with
  | "trace" => return .trace (← J.get j "trace" lookTrace)
  | "dependencies" => return .dependencies (← lookDependencies j)
  | "graph" => return .graph (← lookDependencies j) (← J.get j "edges" (asList lookEdge))
  | "imports" =>
    return .imports ⟨← J.get j "contexts" (asList asStr),
      ← J.get j "answers" (asList lookImportAnswer)⟩
  | _ => none

def lookField (j : J) : Option Field :=
  return ⟨← J.get j "name" asStr, ← lookSpan j, ← J.get j "text" asStr⟩
def lookPlaced (j : J) : Option Run.Placed := do
  return { id := ← J.get j "id" asNum, repo := ← J.get j "repo" asStr, rev := ← J.get j "rev" asStr
           path := ← J.get j "path" asStr, role := ← J.get j "role" lookRole
           scope := ← J.get j "scope" lookScope, origin := ← J.get j "origin" lookAssumption
           obs := ⟨← J.get j "type" asStr, ← J.get j "fields" (asList lookField)⟩
           gap := ← J.get j "unsupported" asBool, ident := ← J.opt j "ident" lookIdentity
           site := ← J.get j "site" lookSpan }

def lookNote (j : J) : Option Note :=
  return ⟨← J.get j "code" asStr, ← J.get j "about" (asList asStr)⟩
def lookPlace (j : J) : Option Place :=
  return ⟨← J.get j "repo" asStr, ← J.opt j "path" asStr, ← J.opt j "span" lookSpan,
    ← J.opt j "text" asStr⟩
def lookFound : J → Option Found
  | .str "found" => some .found | .str "none_found" => some .noneFound
  | .str "unknown" => some .unknown | _ => none
def lookSupport (j : J) : Option DiagnosticSupport :=
  return ⟨← J.get j "places" (asList asNum), ← J.get j "notes" (asList lookNote)⟩
def lookDiagnosticAnswer (j : J) : Option DiagnosticAnswer :=
  return ⟨← J.get j "name" asStr, ← J.opt j "place" asNum, ← J.opt j "steps" asNum,
    ← J.get j "sure" asBool, ← J.get j "supports" (asList lookSupport)⟩
def lookOrigin (j : J) : Option DiagnosticOrigin :=
  return ⟨← J.get j "tool" asStr, ← J.get j "toolchain" asStr, ← J.get j "inputs" asStr⟩
def lookBound (j : J) : Option Bound := return ⟨← J.get j "steps" asNum, ← J.get j "more" asBool⟩
def lookDiagnostic (j : J) : Option Diagnostic := do
  return { origin := ← J.get j "origin" lookOrigin, relation := ← J.get j "relation" asStr
           context := ← J.get j "context" asStr, subject := ← J.get j "subject" asNum
           start := ← J.opt j "start" asNum, found := ← J.get j "found" lookFound
           bound := ← J.opt j "bound" lookBound
           answers := ← J.get j "answers" (asList lookDiagnosticAnswer)
           reasons := ← J.get j "reasons" (asList lookNote), gaps := ← J.get j "gaps" (asList lookNote)
           places := ← J.get j "places" (asList lookPlace) }

def lookResult (j : J) : Option Result := do
  return { request := ← J.get j "request" lookRequest, verification := .unverified
           body := ← J.get j "answer" lookBody, coverage := ← J.get j "coverage" lookCoverage
           evidence := ← J.get j "evidence" (asList lookPlaced)
           diagnostics := ← J.get j "diagnostics" (asList lookDiagnostic) }
def lookErrorCode : J → Option ErrorCode
  | .str "invalid_request" => some .invalidRequest
  | .str "unreadable_snapshot" => some .unreadableSnapshot
  | .str "malformed_snapshot" => some .malformedSnapshot
  | .str "unsupported_snapshot_version" => some .unsupportedSnapshotVersion
  | .str "incomplete_scan" => some .incompleteScan
  | _ => none
def lookFailure (j : J) : Option Failure :=
  return ⟨← J.get j "code" lookErrorCode, ← J.get j "message" asStr⟩
def lookResponse (j : J) : Option Response :=
  match J.get j "result" lookResult with
  | some r => some (.result r)
  | none => (J.get j "error" lookFailure).map .error

/-! ## The codec -/

def decode (j : J) : Option Response :=
  (lookResponse j).filter fun r => same (encode r) j && decide r.Ok

def print (r : Response) : Option ByteArray := JsonText.write limits (encode r)

/-- For checks of the printer, not for commands. The check of `Ok` compares evidence pairwise, so the
time grows with the square of its length: 30,000 observations took 28 s in one run. -/
def parse (b : ByteArray) : Option Response := (JsonText.read limits b).bind decode

end Mitos.Impl.Query
