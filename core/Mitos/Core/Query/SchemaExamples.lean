module

public import Mitos.Core.Query.Schema
public import Mitos.Core.Query.Examples

@[expose] public section

/-!
# The responses behind the example files

`files` gives the response of each `run/RunTest/Query/<name>.json`. A suite of `run/` reads the files
and compares them with `encode`. Together they show each name of the schema, but for the value that no
answer has yet.
-/

namespace Mitos.Query.Examples

open Run (Placed)

/-- Two services register the operation, and production configures one of them. No rule tells which
program runs a registration. -/
def twoRegistrations : Result :=
  let regS := tp 10 "south" "main.go" "go.registration" [("register", 70, "s.RegisterSServer")]
  let hanS := tp 11 "south" "main.go" "go.handler" [("method", 30, "Check")]
  let two (rule : String) (north south : Rules.Value) (n s : List Placed) : List Answer :=
    [⟨north, [w rule [] ([call, wire] ++ n) .inferred]⟩,
      ⟨south, [w rule [] ([call, wire] ++ s) .inferred]⟩]
  traceOf (some "production") 92 (.site 1 (head.take 2 ++
    [fnd .registrations none (two "trace.registration" (.registration 5 none)
        (.registration 10 none) [regN] [regS]) [],
      fnd .definitions none (two "trace.definition" (.definition "north.S.Check")
        (.definition "south.S.Check") [regN, han] [regS, hanS]) [],
      fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [oneSource "production" .confirmed] []]))
    (ev7 ++ [regS, hanS])

/-- The snapshot names production only. -/
def unknownEnv : Result := traceOf (some "staging") 92 (.site 1 (head ++
    [fnd .destination (some "staging") [] [.unknownEnvironment known],
      fnd .source (some "staging") [] [.restsOn .destination .unresolved]])) ev7

/-- Nothing has the key, and the coverage has each kind of gap. -/
def everyGap : Result :=
  { nothingFor (.consumers (some "go-module") "x/none") with
    evidence := [{ envRead with gap := true, ident := none }]
    coverage := ⟨12, 4,
      [.file "web" "a" (some "GoMod") .unaskable, .file "web" "b" none .link,
        .file "web" "c" none .submodule, .file "web" "d" (some "GoMod") .notUtf8,
        .file "web" "e" (some "GoMod") .tooLarge, .file "web" "f" (some "GoMod") .failed,
        .file "web" "g" (some "GoMod") .refused, .form 2,
        .question .dependency none "go.work was not read",
        .question .destination (some "production") "the chart was not rendered", .unnamed 3]⟩ }

/-- Declarations of each role, scope and origin. -/
def everyOrigin : Result :=
  let of (id : Nat) (role : Role) (scope : Scope) (origin : Assumption) : Placed :=
    { web with id, role, scope, origin }
  base .providers (.dependencies ⟨[0, 1, 2, 3, 4, 5], [], 7⟩)
    [of 0 .source .runtime (.extractor "GoMod"), of 1 .test .test (.extractor "GoMod"),
      of 2 .example .dev (.extractor "GoMod"), of 3 .generated .build (.extractor "GoMod"),
      of 4 .vendored .runtime (.humanDeclaredOutsideSource "sdk-owner"),
      of 5 .fixture .test (.ai "reader-1")]

/-- What the Lean queries can report: an answer from a list that was cut short, nothing found, and a
subject that is not there. -/
def everyDiagnostic : Result :=
  let spec : Place := ⟨"mitos", some "core/Mitos/Core/Spec.lean", some ⟨15, 10⟩, some "Mitos.Core"⟩
  let core : Place := ⟨"mitos", some "core/Mitos/Core.lean", none, none⟩
  let found : Diagnostic := { imported with
    bound := some ⟨4, true⟩
    answers := [⟨"Mitos.Core", some 1, some 2, true, [⟨[0, 1], [⟨"public", ["Mitos.Core"]⟩]⟩]⟩]
    places := [spec, core] }
  let none' : Diagnostic := { imported with
    relation := "lean.impact", start := some 1, found := .noneFound
    answers := [], gaps := [⟨"file_failed", ["core/Mitos/Impl/Resolve.lean"]⟩]
    places := [core, spec] }
  let absent : Diagnostic := { imported with
    found := .unknown, answers := [], reasons := [⟨"no_module", ["Mitos.Cor"]⟩]
    places := [⟨"mitos", none, none, none⟩] }
  { base .providers (.dependencies ⟨[], [], 0⟩) [] with diagnostics := [found, none', absent] }

def files : List (String × Response) :=
  [("consumers", .result consumers),
    ("consumers-absent", .result absent),
    ("consumers-gaps", .result everyGap),
    ("diagnostics", .result everyDiagnostic),
    ("error-incomplete-scan", .error ⟨.incompleteScan, "No extractor looked for go.env-read."⟩),
    ("error-invalid-request", .error ⟨.invalidRequest, "The byte offset is not a number."⟩),
    ("error-malformed-snapshot", .error ⟨.malformedSnapshot, "The snapshot ends too early."⟩),
    ("error-unreadable-snapshot", .error ⟨.unreadableSnapshot, "The file does not exist."⟩),
    ("error-unsupported-snapshot-version", .error ⟨.unsupportedSnapshotVersion,
      "Rebuild the snapshot from the pinned repositories."⟩),
    ("explain", .result explain),
    ("graph", .result graph),
    ("graph-no-rule", .result noRule),
    ("graph-through", .result (through ["deploy"])),
    ("providers", .result providers),
    ("providers-origins", .result everyOrigin),
    ("trace", .result trace),
    ("trace-excluded-file", .result (excludedFile everyExclusion)),
    ("trace-gap", .result partial'),
    ("trace-no-call", .result (atForm [0])),
    ("trace-no-environment", .result noEnv),
    ("trace-open-item", .result openItem),
    ("trace-overlap", .result overlap),
    ("trace-skipped-file", .result (tooLarge [0])),
    ("trace-two-registrations", .result twoRegistrations),
    ("trace-unknown-environment", .result unknownEnv)]

/-- Twelve levels hold every example, the deepest being a witness of a trace. -/
theorem files_ok : ∀ f ∈ files, f.2.Ok ∧ (encode f.2).Fits ⟨12, maxNumber⟩ := by decide +kernel

theorem depth_reached : ¬ (encode (.result trace)).Fits ⟨11, maxNumber⟩ := by decide +kernel

/-- No topic takes this value yet (`Topic.takes`), so no file shows it. -/
theorem file_value :
    jValue (.file "mitos" "A.lean") =
      .obj [("kind", .str "file"), ("repo", .str "mitos"), ("path", .str "A.lean")] := rfl

end Mitos.Query.Examples
