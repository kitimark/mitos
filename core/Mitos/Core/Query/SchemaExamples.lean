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
      [.file "web" "a" (some "GoMod") none .unaskable, .file "web" "b" none none .link,
        .file "web" "c" none (some .test) .submodule, .file "web" "d" (some "GoMod") (some .source) .notUtf8,
        .file "web" "e" (some "GoMod") (some .test) .tooLarge, .file "web" "f" (some "GoMod") (some .example) .failed,
        .file "web" "g" (some "GoMod") (some .generated) .refused, .form 2,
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

/-! ### Lean imports: `Top` imports `Use`, which imports `Base` of another repository -/

def importAt (id : Nat) (repo path : String) (start : Nat) (name : String) : Placed :=
  { tp id repo path "lean.import" [("import", start, "import"), ("name", start + 7, name)] with
    scope := .build, origin := .extractor "LeanImport" }

def useBase := importAt 20 "app" "App/Use.lean" 0 "Lib.Base"
def topUse := importAt 21 "app" "App/Top.lean" 0 "App.Use"
def topOther := importAt 22 "app" "App/Top.lean" 15 "Other.File"
/-- In a file that no context builds. -/
def tryUse := importAt 23 "app" "notes/Try.lean" 0 "App.Use"

def baseFile : FileRef := ⟨"lib", "Lib/Base.lean"⟩
def useFile : FileRef := ⟨"app", "App/Use.lean"⟩
def topFile : FileRef := ⟨"app", "App/Top.lean"⟩

/-- An import of the context `app` with a file, by the library of its repository. -/
def stepTo (p : Placed) (f : FileRef) (st : Status) : ImportStep :=
  ⟨p.id, f, [⟨⟨"lean.import", ["app", f.repo, f.repo], [p.id]⟩, [p.origin], st⟩]⟩

/-- What an answer about imports could not see, and each reason against an import. -/
def importGaps : List ImportGap :=
  [.context "not every file is known", .unread ⟨"app", "App/Broken.lean"⟩, .outside ⟨"app", "notes/Try.lean"⟩,
    .unlisted "lib"] ++
  ([.notPinned ⟨"other", "Other/File.lean"⟩, .noFile ⟨"app", "Other/File.lean"⟩, .noTarget,
    .executableRoot "app" "tool", .toolchain, .unsupportedPart, .noContext] : List ImportReason).map (.unresolved 22)

def impactFile : Result :=
  base (.impact (.file baseFile) none) (.imports ⟨["app", "lib"],
    [{ context := "app"
       found := .files [⟨useFile, 1, [20], .confirmed⟩, ⟨topFile, 2, [21], .inferred⟩]
       steps := [stepTo useBase baseFile .confirmed, stepTo topUse useFile .inferred]
       gaps := importGaps, likely := [23] },
      { context := "lib", found := .files [], steps := [], gaps := [], likely := [] }]⟩)
    [useBase, topUse, topOther, tryUse]

def impactRepository : Result :=
  base (.impact (.repository "lib") (some "app")) (.imports ⟨["app", "lib"],
    [{ context := "app", found := .repositories [⟨"app", 1, [20], .confirmed⟩]
       steps := [stepTo useBase baseFile .confirmed], gaps := [], likely := [] }]⟩) [useBase]

/-- The context that was asked for does not build the file. -/
def impactUnknown : Result :=
  base (.impact (.file useFile) (some "lib")) (.imports ⟨["app", "lib"],
    [{ context := "lib", found := .unknown ["app/App/Use.lean"], steps := [], gaps := [], likely := [] }]⟩) []

/-- No context builds the file, so none answers. -/
def impactNoBuild : Result :=
  base (.impact (.file ⟨"app", "notes/Try.lean"⟩) none) (.imports ⟨["app", "lib"], []⟩) []

def pathOf (steps : Option Nat) (bound : Nat) (listed : Option RouteList) (sole : List Nat) : Result :=
  base (.path topFile baseFile steps none) (.imports ⟨["app", "lib"],
    [{ context := "app", found := .routes bound listed sole
       steps := [stepTo useBase baseFile .confirmed, stepTo topUse useFile .confirmed]
       gaps := [], likely := [] }]⟩) [useBase, topUse]

/-- `Use` imports `Base` twice, so there are two routes, and both need the import of `Use`. -/
def path : Result :=
  base (.path topFile baseFile none none) (.imports ⟨["app", "lib"],
    [{ context := "app", found := .routes 2 (some ⟨[[1, 0], [1, 2]], false⟩) [21]
       steps := [stepTo useBase baseFile .confirmed, stepTo topUse useFile .confirmed,
        stepTo (importAt 24 "app" "App/Use.lean" 16 "Lib.Base") baseFile .confirmed]
       gaps := [], likely := [] }]⟩) [useBase, topUse, importAt 24 "app" "App/Use.lean" 16 "Lib.Base"]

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
    ("impact", .result impactFile),
    ("impact-in-no-build", .result impactNoBuild),
    ("impact-repository", .result impactRepository),
    ("impact-unknown", .result impactUnknown),
    ("path", .result path),
    ("path-too-many", .result (pathOf (some 9) 9 none [])),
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
    ("trace-unknown-environment", .result unknownEnv),
    ("trace-unread-call", .result (unread toApi))]

/-- Twelve levels hold every example, the deepest being a witness of a trace. -/
theorem files_ok : ∀ f ∈ files, f.2.Ok ∧ (encode f.2).Fits ⟨12, maxNumber⟩ := by decide +kernel

theorem depth_reached : ¬ (encode (.result trace)).Fits ⟨11, maxNumber⟩ := by decide +kernel

/-- No topic takes this value yet (`Topic.takes`), so no file shows it. -/
theorem file_value :
    jValue (.file "mitos" "A.lean") =
      .obj [("kind", .str "file"), ("repo", .str "mitos"), ("path", .str "A.lean")] := rfl

/-! ## Wrong answers about imports -/

/-- `impactFile` with another first answer. -/
def withAnswer (f : ImportAnswer → ImportAnswer) : Result :=
  match impactFile.body with
  | .imports ⟨cs, a :: as⟩ => { impactFile with body := .imports ⟨cs, f a :: as⟩ }
  | _ => impactFile

/-- An answer that leaves out the step of a support, one that says two things of one import, a step without a
witness, a far file first, a support in another file, a file that nothing leads to, a confirmed file whose only
support is inferred, a step that supports nothing, an answer of the wrong kind, and one of a context that the
snapshot does not have. -/
theorem impact_wrong : ∀ f ∈ ([fun a => { a with steps := a.steps.take 1 },
      fun a => { a with steps := a.steps ++ [stepTo useBase baseFile .inferred] },
      fun a => { a with steps := a.steps.map fun x => { x with witnesses := [] } },
      fun a => { a with found := .files [⟨topFile, 2, [21], .inferred⟩, ⟨useFile, 1, [20], .confirmed⟩] },
      fun a => { a with found := .files [⟨useFile, 1, [21], .inferred⟩, ⟨topFile, 2, [20], .inferred⟩] },
      fun a => { a with found := .files [⟨useFile, 1, [20], .confirmed⟩, ⟨topFile, 2, [21], .inferred⟩, ⟨baseFile, 2, [], .inferred⟩] },
      fun a => { a with found := .files [⟨useFile, 1, [20], .confirmed⟩, ⟨topFile, 2, [21], .confirmed⟩] },
      fun a => { a with found := .files [⟨useFile, 1, [20], .confirmed⟩] },
      fun a => { a with found := .repositories [⟨"app", 1, [20], .confirmed⟩] },
      fun a => { a with context := "other" }] : List (ImportAnswer → ImportAnswer)),
    ¬ (withAnswer f).Ok := by decide +kernel

/-- A route of a step that is not there, one longer than the bound, another bound than was asked for, a route in
the wrong order, half of one and an empty one. -/
theorem path_wrong : ∀ r ∈ [pathOf none 2 (some ⟨[[1, 2]], false⟩) [], pathOf none 1 (some ⟨[[1, 0]], false⟩) [],
      pathOf (some 9) 2 (some ⟨[[1, 0]], false⟩) [], pathOf none 2 (some ⟨[[0, 1]], false⟩) [],
      pathOf none 2 (some ⟨[[1]], false⟩) [], pathOf none 2 (some ⟨[[]], false⟩) []], ¬ r.Ok := by decide +kernel

/-- A context that knows nothing and was not asked for, an answer of another context than the one that was, a
name that is empty, a number that is too large, and a scope that is left out. -/
theorem imports_wrong : ∀ r ∈ [{ impactUnknown with request.query := .impact (.file useFile) none },
      { impactUnknown with request.query := .impact (.file useFile) (some "app") },
      { impactNoBuild with request.query := .impact (.file ⟨"app", ""⟩) none },
      { impactNoBuild with request.query := .impact (.file ⟨"", "A.lean"⟩) none },
      { impactNoBuild with request.query := .impact (.repository "") none },
      { impactRepository with request.query := .impact (.repository "lib") (some "") },
      { impactNoBuild with request.scopes := [.build] },
      { path with request.query := .path ⟨"", "A.lean"⟩ baseFile none none },
      { impactNoBuild with request.query := .path topFile baseFile (some (2 ^ 53)) none }],
    ¬ r.Ok := by decide +kernel

end Mitos.Query.Examples
