module

public import Mitos.Core.Query.Result
public import Mitos.Core.Spec.JsonText

@[expose] public section

/-!
# The JSON of a response, version 1

`encode` is the schema. An object has its fields in the order below. A field with no value is left
out, and nothing is `null`. A value with cases is an object whose first field is `kind`, or a string
when no case carries data. Only the response itself tells its cases by the field `result` or `error`.
Offsets and lengths count UTF-8 bytes.

No proof can tell two names that are swapped everywhere, so the names here are to be read. The files
in `run/RunTest/Query/` show them, but for the value `file`, which no answer has yet.
-/

namespace Mitos.Query

open Rules (Key)

/-- `Rules.Value` is what an answer says, so the JSON values have this name here. -/
abbrev J := JsonText.Value

def jStrs (xs : List String) : J := .arr (xs.map .str)
def jNums (xs : List Nat) : J := .arr (xs.map .num)
/-- A field that is left out when it has no value. -/
def opt {α : Type} (name : String) (f : α → J) : Option α → List (String × J)
  | none => []
  | some a => [(name, f a)]

def jSpan (s : Span) : J := .obj [("start", .num s.start), ("len", .num s.len)]
def jIdentity (i : Identity) : J := .obj [("kind", .str i.kind), ("key", .str i.key)]

def jScope : Scope → J
  | .runtime => .str "runtime" | .dev => .str "dev" | .test => .str "test" | .build => .str "build"
def jRole : Role → J
  | .source => .str "source" | .test => .str "test" | .example => .str "example"
  | .generated => .str "generated" | .vendored => .str "vendored" | .fixture => .str "fixture"
def jStatus : Status → J
  | .confirmed => .str "confirmed" | .inferred => .str "inferred"
def jAssumption : Assumption → J
  | .extractor n => .obj [("kind", .str "extractor"), ("name", .str n)]
  | .humanDeclaredOutsideSource i => .obj [("kind", .str "human_declared"), ("id", .str i)]
  | .ai i => .obj [("kind", .str "ai"), ("id", .str i)]

def jFile (f : FileRef) : J := .obj [("repo", .str f.repo), ("path", .str f.path)]
def jSubject : Subject → J
  | .file f => .obj [("kind", .str "file"), ("file", jFile f)]
  | .repository r => .obj [("kind", .str "repository"), ("repo", .str r)]

def jQuery : Query → J
  | .trace r p b e => .obj ([("kind", .str "trace"), ("repo", .str r), ("path", .str p),
      ("byte", .num b)] ++ opt "env" .str e)
  | .providers => .obj [("kind", .str "providers")]
  | .consumers k key => .obj ([("kind", .str "consumers")] ++ opt "ident_kind" .str k ++
      [("key", .str key)])
  | .explain c p => .obj [("kind", .str "explain"), ("consumer", .str c), ("provider", .str p)]
  | .graph => .obj [("kind", .str "graph")]
  | .impact x c => .obj ([("kind", .str "impact"), ("subject", jSubject x)] ++ opt "context" .str c)
  | .path a b n c => .obj ([("kind", .str "path"), ("start", jFile a), ("finish", jFile b)] ++
      opt "steps" .num n ++ opt "context" .str c)

def jRequest (r : Request) : J :=
  .obj [("snapshot", .str r.snapshot), ("query", jQuery r.query),
    ("scopes", .arr (r.scopes.map jScope))]

def Topic.code : Topic → String
  | .dependency => "dependency" | .operation => "operation" | .contract => "contract"
  | .registrations => "registrations" | .definitions => "definitions"
  | .destination => "destination" | .source => "source"
def Outcome.code : Outcome → String
  | .unresolved => "unresolved" | .one => "one" | .alternatives => "alternatives"
  | .conflict => "conflict"

def jKey (k : Key) : J :=
  .obj [("rule", .str k.rule), ("param", jStrs k.param), ("support", jNums k.support)]

def jValue : Rules.Value → J
  | .occurrence i => .obj [("kind", .str "occurrence"), ("id", .num i)]
  | .operation n => .obj [("kind", .str "operation"), ("name", .str n)]
  | .registration i p =>
    .obj ([("kind", .str "registration"), ("id", .num i)] ++ opt "program" .str p)
  | .definition n => .obj [("kind", .str "definition"), ("name", .str n)]
  | .destination e s => .obj [("kind", .str "destination"), ("env", .str e), ("service", .str s)]
  | .source p d => .obj [("kind", .str "source"), ("program", .str p), ("definition", .str d)]
  | .file r p => .obj [("kind", .str "file"), ("repo", .str r), ("path", .str p)]

def jWitness (w : Witness) : J :=
  .obj [("key", jKey w.key), ("assumes", .arr (w.assumes.map jAssumption)),
    ("status", jStatus w.status)]
def jAnswer (a : Answer) : J :=
  .obj [("value", jValue a.value), ("witnesses", .arr (a.witnesses.map jWitness))]
def jEnvName (e : EnvName) : J := .obj [("name", .str e.name), ("support", jNums e.support)]

def jReason : Reason → J
  | .noRule => .obj [("kind", .str "no_rule")]
  | .noEnvironment ks => .obj [("kind", .str "no_environment"), ("known", .arr (ks.map jEnvName))]
  | .unknownEnvironment ks =>
    .obj [("kind", .str "unknown_environment"), ("known", .arr (ks.map jEnvName))]
  | .stopped r p s w => .obj [("kind", .str "stopped"), ("rule", .str r), ("param", jStrs p),
      ("support", jNums s), ("wants", jStrs w)]
  | .unlinked s w => .obj [("kind", .str "unlinked"), ("support", jNums s), ("wants", jStrs w)]
  | .restsOn t o => .obj [("kind", .str "rests_on"), ("question", .str t.code),
      ("outcome", .str o.code)]

def jFinding (f : Finding) : J :=
  .obj ([("question", .str f.topic.code), ("subject", .num f.subject)] ++ opt "env" .str f.env ++
    [("outcome", .str f.outcome.code), ("answers", .arr (f.answers.map jAnswer)),
      ("reasons", .arr (f.reasons.map jReason)), ("gaps", jNums f.gaps)])

def FileGap.code : FileGap → String
  | .unaskable => "unaskable" | .link => "link" | .submodule => "submodule"
  | .notUtf8 => "not_utf8" | .tooLarge => "too_large" | .failed => "failed" | .refused => "refused"

def jGap : Gap → J
  | .file r p e o w => .obj ([("kind", .str "file"), ("repo", .str r), ("path", .str p)] ++
      opt "extractor" .str e ++ opt "role" jRole o ++ [("why", .str w.code)])
  | .form i => .obj [("kind", .str "form"), ("id", .num i)]
  | .question t e w => .obj ([("kind", .str "question"), ("question", .str t.code)] ++
      opt "env" .str e ++ [("why", .str w)])
  | .unnamed n => .obj [("kind", .str "unnamed"), ("count", .num n)]

def jCoverage (c : Coverage) : J :=
  .obj [("read", .num c.read), ("excluded", .num c.excluded), ("gaps", .arr (c.gaps.map jGap))]

def jExclusion : Exclusion → J
  | .vendored => .str "vendored"
  | .testdata => .str "testdata"
  | .ignored  => .str "ignored"

def jExcluded (x : Excluded) : J :=
  .obj [("extractor", .str x.extractor), ("why", jExclusion x.why)]

def jTrace : Trace → J
  | .noFile gs xs =>
    .obj [("kind", .str "no_file"), ("gaps", jNums gs), ("excluded", .arr (xs.map jExcluded))]
  | .noSite gs xs cs =>
    .obj [("kind", .str "no_site"), ("gaps", jNums gs), ("excluded", .arr (xs.map jExcluded)),
      ("clients", .arr (cs.map jNums))]
  | .choose ss => .obj [("kind", .str "choose"), ("sites", jNums ss)]
  | .site i fs => .obj [("kind", .str "site"), ("id", .num i), ("findings", .arr (fs.map jFinding))]

def dependencyFields (d : Dependencies) : List (String × J) :=
  [("providers", jNums d.providers), ("findings", .arr (d.findings.map jFinding)),
    ("unlisted", .num d.unlisted)]

def jEdge (e : RepoEdge) : J :=
  .obj [("consumer", .str e.requiringRepo), ("provider", .str e.providingRepo),
    ("ident", jIdentity e.ident), ("scope", jScope e.scope), ("through", jStrs e.through),
    ("key", jKey e.key)]

def jStep (s : ImportStep) : J :=
  .obj [("import", .num s.imp), ("file", jFile s.file), ("witnesses", .arr (s.witnesses.map jWitness))]

def jImportReason : ImportReason → J
  | .notPinned f => .obj [("kind", .str "not_pinned"), ("file", jFile f)]
  | .noFile f => .obj [("kind", .str "no_file"), ("file", jFile f)]
  | .noTarget => .obj [("kind", .str "no_target")]
  | .executableRoot p t =>
    .obj [("kind", .str "executable_root"), ("package", .str p), ("target", .str t)]
  | .toolchain => .obj [("kind", .str "toolchain")]
  | .unsupportedPart => .obj [("kind", .str "unsupported_part")]
  | .noContext => .obj [("kind", .str "no_context")]

def jImportGap : ImportGap → J
  | .context w => .obj [("kind", .str "context"), ("why", .str w)]
  | .unread f => .obj [("kind", .str "unread"), ("file", jFile f)]
  | .unresolved i w => .obj [("kind", .str "unresolved"), ("import", .num i), ("why", jImportReason w)]
  | .outside f => .obj [("kind", .str "outside"), ("file", jFile f)]
  | .unlisted r => .obj [("kind", .str "unlisted"), ("repo", .str r)]

def jAffected {α : Type} (name : String) (f : α → J) (a : Modules.Affected α) : J :=
  .obj [(name, f a.node), ("distance", .num a.distance), ("supports", jNums a.supports),
    ("status", jStatus a.status)]

def jRouteList (l : RouteList) : J :=
  .obj [("routes", .arr (l.routes.map jNums)), ("longer", .bool l.longer)]

def jReached : Reached → J
  | .unknown w => .obj [("kind", .str "unknown"), ("what", jStrs w)]
  | .files l => .obj [("kind", .str "files"), ("files", .arr (l.map (jAffected "file" jFile)))]
  | .repositories l =>
    .obj [("kind", .str "repositories"), ("repositories", .arr (l.map (jAffected "repo" .str)))]
  | .routes n l sole => .obj ([("kind", .str "routes"), ("bound", .num n)] ++
      opt "listed" jRouteList l ++ [("sole", jNums sole)])

def jImportAnswer (a : ImportAnswer) : J :=
  .obj [("context", .str a.context), ("found", jReached a.found), ("steps", .arr (a.steps.map jStep)),
    ("gaps", .arr (a.gaps.map jImportGap)), ("likely", jNums a.likely)]

def jBody : Body → J
  | .trace t => .obj [("kind", .str "trace"), ("trace", jTrace t)]
  | .dependencies d => .obj (("kind", .str "dependencies") :: dependencyFields d)
  | .graph d es => .obj (("kind", .str "graph") :: dependencyFields d ++
      [("edges", .arr (es.map jEdge))])
  | .imports x => .obj [("kind", .str "imports"), ("contexts", jStrs x.contexts),
      ("answers", .arr (x.answers.map jImportAnswer))]

def jField (f : Field) : J :=
  .obj [("name", .str f.name), ("start", .num f.span.start), ("len", .num f.span.len),
    ("text", .str f.text)]

def jPlaced (p : Run.Placed) : J :=
  .obj ([("id", .num p.id), ("repo", .str p.repo), ("rev", .str p.rev), ("path", .str p.path),
    ("role", jRole p.role), ("scope", jScope p.scope), ("origin", jAssumption p.origin),
    ("type", .str p.obs.type), ("unsupported", .bool p.gap)] ++
    opt "ident" jIdentity p.ident ++
    [("site", jSpan p.site), ("fields", .arr (p.obs.fields.map jField))])

def jNote (n : Note) : J := .obj [("code", .str n.code), ("about", jStrs n.about)]
def jPlace (p : Place) : J :=
  .obj ([("repo", .str p.repo)] ++ opt "path" .str p.path ++ opt "span" jSpan p.span ++
    opt "text" .str p.text)
def Found.code : Found → String
  | .found => "found" | .noneFound => "none_found" | .unknown => "unknown"
def jDiagnosticSupport (s : DiagnosticSupport) : J :=
  .obj [("places", jNums s.places), ("notes", .arr (s.notes.map jNote))]
def jDiagnosticAnswer (a : DiagnosticAnswer) : J :=
  .obj ([("name", .str a.name)] ++ opt "place" .num a.place ++ opt "steps" .num a.steps ++
    [("sure", .bool a.sure), ("supports", .arr (a.supports.map jDiagnosticSupport))])
def jDiagnostic (d : Diagnostic) : J :=
  .obj ([("origin", .obj [("tool", .str d.origin.tool), ("toolchain", .str d.origin.toolchain),
      ("inputs", .str d.origin.inputs)]),
    ("relation", .str d.relation), ("context", .str d.context), ("subject", .num d.subject)] ++
    opt "start" .num d.start ++ [("found", .str d.found.code)] ++
    opt "bound" (fun b => .obj [("steps", .num b.steps), ("more", .bool b.more)]) d.bound ++
    [("answers", .arr (d.answers.map jDiagnosticAnswer)), ("reasons", .arr (d.reasons.map jNote)),
    ("gaps", .arr (d.gaps.map jNote)), ("places", .arr (d.places.map jPlace))])

def Verification.code : Verification → String
  | .unverified => "unverified"

def jResult (r : Result) : J :=
  .obj [("request", jRequest r.request), ("verification", .str r.verification.code),
    ("answer", jBody r.body), ("coverage", jCoverage r.coverage),
    ("evidence", .arr (r.evidence.map jPlaced)),
    ("diagnostics", .arr (r.diagnostics.map jDiagnostic))]

def ErrorCode.code : ErrorCode → String
  | .invalidRequest => "invalid_request"
  | .unreadableSnapshot => "unreadable_snapshot"
  | .malformedSnapshot => "malformed_snapshot"
  | .unsupportedSnapshotVersion => "unsupported_snapshot_version"
  | .incompleteScan => "incomplete_scan"

def encode : Response → J
  | .result r => .obj [("version", .num version), ("result", jResult r)]
  | .error e => .obj [("version", .num version),
      ("error", .obj [("code", .str e.code.code), ("message", .str e.message)])]

end Mitos.Query
