module

public import Mitos.Core.Query.Check
public import Mitos.Core.Query.Codec

@[expose] public section

/-! One well-formed result for each query, and the wrong results that `Result.Ok` refuses. -/

namespace Mitos.Query.Examples

open Run (Placed)
open Rules (Key Value)

def placed (id : Nat) (repo path type key : String) (kind field : String) (start : Nat) : Placed :=
  { id, repo, rev := "c0ffee", path, origin := .extractor "GoMod", role := .source
    scope := .runtime, gap := false, ident := some ⟨kind, key⟩
    site := ⟨start, key.utf8ByteSize⟩
    obs := ⟨type, [⟨field, ⟨start, key.utf8ByteSize⟩, key⟩]⟩ }

/-- `web` requires `x/sdk`. `sdk` declares it, and so does `fork`. Nothing uses `web` itself. -/
def web : Placed := placed 0 "web" "go.mod" "go.module" "x/web" "go-module" "path" 7
def req : Placed := placed 1 "web" "go.mod" "go.require" "x/sdk" "go-module" "path" 22
def sdk : Placed := placed 4 "sdk" "go.mod" "go.module" "x/sdk" "go-module" "path" 7
def fork : Placed := placed 9 "fork" "go.mod" "go.module" "x/sdk" "go-module" "path" 7

def wit (support : List Nat) (st : Status) : Witness :=
  ⟨⟨"go.require", [], support⟩, [.extractor "GoMod"], st⟩

def found : Finding :=
  { topic := .dependency, subject := 1, env := none, outcome := .one
    answers := [⟨.occurrence 4, [wit [1, 4] .confirmed]⟩], reasons := [], gaps := [] }

def ambiguous : Finding :=
  { found with
    outcome := .conflict
    answers := [⟨.occurrence 4, [wit [1, 4] .inferred]⟩, ⟨.occurrence 9, [wit [1, 9] .inferred]⟩] }

def base (q : Query) (b : Body) (ev : List Placed) : Result :=
  { request := ⟨"sha256:5e1f", q, q.defaultScopes⟩, verification := .unverified, body := b
    coverage := ⟨3, 0, []⟩, evidence := ev, diagnostics := [] }

def providers : Result :=
  base .providers (.dependencies ⟨[0, 4], [found], 0⟩) [web, req, sdk]
def consumers : Result :=
  base (.consumers none "x/sdk") (.dependencies ⟨[4, 9], [ambiguous], 0⟩) [req, sdk, fork]
def absent : Result := base (.consumers none "x/none") (.dependencies ⟨[], [], 0⟩) []
/-- The fork is in the answer although the question names only `sdk`. -/
def explain : Result :=
  base (.explain "web" "sdk") (.dependencies ⟨[4], [ambiguous], 0⟩) [req, sdk, fork]
def edge : RepoEdge :=
  { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "x/sdk"⟩
    scope := .runtime, through := [], key := ⟨"go.require", [], [1, 4]⟩ }
def graph : Result := base .graph (.graph ⟨[0, 4], [found], 0⟩ [edge]) [web, req, sdk]

/-! A trace: two bindings to `north`, one to `west`, and no source for `west`. -/

def tp (id : Nat) (repo path type : String) (fs : List (String × Nat × String)) : Placed :=
  { id, repo, rev := "c0ffee", path, origin := .extractor type, role := .source, scope := .runtime
    gap := false, ident := none
    site := ⟨(fs.headD ("", 0, "")).2.1, (fs.headD ("", 0, "")).2.2.utf8ByteSize⟩
    obs := ⟨type, fs.map fun (n, s, t) => ⟨n, ⟨s, t.utf8ByteSize⟩, t⟩⟩ }

def call := tp 1 "shop" "main.go" "go.call" [("method", 90, "Check"), ("function", 20, "ready")]
def call' := tp 2 "shop" "main.go" "go.call" [("method", 140, "Check"), ("function", 20, "ready")]
def wire := tp 3 "api" "s_grpc.pb.go" "go.wire" [("operation", 50, "/s.S/Check")]
def rpc := tp 4 "api" "s.proto" "proto.rpc" [("method", 60, "Check")]
def rpcAI := { tp 13 "api" "s.proto" "proto.rpc" [("method", 60, "Check")] with origin := .ai "m" }
def regN := tp 5 "north" "main.go" "go.registration" [("register", 70, "s.RegisterSServer")]
def han := tp 6 "north" "main.go" "go.handler" [("method", 30, "Check")]
def bindN := tp 7 "deploy" "prod/a.yaml" "deploy.binding" [("service", 40, "north")]
def bindN' := tp 8 "deploy" "prod/b.yaml" "deploy.binding" [("service", 40, "north")]
def bindW := tp 9 "deploy" "prod/c.yaml" "deploy.binding" [("service", 40, "west")]

def w (rule : String) (param : List String) (ps : List Placed) (st : Status) : Witness :=
  ⟨⟨rule, param, ps.map (·.id)⟩, (ps.map (·.origin)).dedup, st⟩

def fnd (t : Topic) (env : Option String) (as : List Answer) (rs : List Reason) : Finding :=
  ⟨t, 1, env, t.outcome as.length, as, rs, []⟩

def prod (rule : String) := w rule ["production"]

def head : List Finding :=
  [ fnd .operation none
      [⟨.operation "/s.S/Check", [w "trace.operation" [] [call, wire] .confirmed]⟩] [],
    fnd .contract none
      [⟨.operation "/s.S/Check", [w "trace.contract" [] [call, wire, rpc] .confirmed]⟩] [],
    fnd .registrations none
      [⟨.registration 5 (some "north"),
        [w "trace.registration" [] [call, wire, regN] .confirmed]⟩] [],
    fnd .definitions none
      [⟨.definition "north.S.Check",
        [w "trace.definition" [] [call, wire, regN, han] .confirmed]⟩] [] ]

def toNorth (st : Status) : Answer := ⟨.destination "production" "north",
  [prod "trace.destination" [call, bindN] st, prod "trace.destination" [call, bindN'] st]⟩

def srcNorth (st : Status) : Answer := ⟨.source "north" "north.S.Check",
  [prod "trace.source" [call, bindN, regN, han] st,
    prod "trace.source" [call, bindN', regN, han] st]⟩

def conflict : List Finding :=
  [ fnd .destination (some "production") [toNorth .inferred,
      ⟨.destination "production" "west", [prod "trace.destination" [call, bindW] .inferred]⟩] [],
    fnd .source (some "production") [srcNorth .inferred]
      [.stopped "trace.source" ["production"] [1, 9] ["go.registration"],
        .restsOn .destination .conflict] ]

def traceOf (env : Option String) (b : Nat) (t : Trace) (ev : List Placed) : Result :=
  base (.trace "shop" "main.go" b env) (.trace t) ev

def trace : Result := traceOf (some "production") 92 (.site 1 (head ++ conflict))
  [call, wire, rpc, regN, han, bindN, bindN', bindW]

def known : List EnvName := [⟨"production", [7]⟩]

def noEnv : Result := traceOf none 92 (.site 1 (head ++
    [fnd .destination none [] [.noEnvironment known],
      fnd .source none [] [.restsOn .destination .unresolved]]))
  [call, wire, rpc, regN, han, bindN]

/-- Byte 22 is in the name of the function that holds both calls. -/
def overlap : Result := traceOf (some "production") 22 (.choose [1, 2]) [call, call']

/-- A read that no rule takes stays in the graph (`GoEnv` and `GhaUses` have none). -/
def envRead : Placed := placed 2 "web" "main.go" "go.env-read" "ADDR" "env" "key" 40
def noRule : Result :=
  base .graph
    (.graph ⟨[], [⟨.dependency, 2, none, .unresolved, [], [.noRule], []⟩], 0⟩ []) [envRead]

/-- Only a test of `web` uses `sdk`, and only tests are asked about. `sdk` is declared at
runtime. -/
def testReq : Placed := { req with path := "a_test.go", role := .test, scope := .test }
def narrow : Result :=
  { base (.consumers none "x/sdk") (.dependencies ⟨[4], [found], 0⟩) [testReq, sdk] with
    request := ⟨"sha256:5e1f", .consumers none "x/sdk", [.test]⟩ }

/-- A binding in `deploy` links the two. -/
def link : Placed := placed 2 "deploy" "w.yaml" "chain.binding" "x/sdk" "go-module" "key" 3
def linked : Finding := { found with answers :=
  [⟨.occurrence 4, [⟨⟨"chain.bound", [], [1, 2, 4]⟩, [.extractor "GoMod"], .confirmed⟩]⟩] }
def through (rs : List String) : Result :=
  base .graph (.graph ⟨[4], [linked], 0⟩
    [{ edge with through := rs, key := ⟨"chain.bound", [], [1, 2, 4]⟩ }]) [req, link, sdk]

def skipped : Gap := .file "deploy" "prod/west.yaml" (some "Deploy") (some .source) .tooLarge
def ev7 : List Placed := [call, wire, rpc, regN, han, bindN]
def oneNorth (env : String) (st : Status) : Answer :=
  ⟨.destination env "north", [w "trace.destination" [env] [call, bindN] st]⟩
def oneSource (env : String) (st : Status) : Answer :=
  ⟨.source "north" "north.S.Check", [w "trace.source" [env] [call, bindN, regN, han] st]⟩
/-- A skipped file could hold a second target, so neither the target nor the source is confirmed. -/
def partly (source : Finding) : Result :=
  { traceOf (some "production") 92 (.site 1 (head ++
      [{ fnd .destination (some "production") [oneNorth "production" .inferred] [] with
          gaps := [0] },
        source])) ev7 with coverage := ⟨3, 0, [skipped]⟩ }
def partial' : Result :=
  partly (fnd .source (some "production") [oneSource "production" .inferred]
    [.restsOn .destination .one])

/-- The file is there, and it was too large to read. -/
def tooLarge (gs : List Nat) : Result :=
  { traceOf none 92 (.noFile gs []) [] with
    coverage := ⟨2, 0, [.file "shop" "main.go" (some "GoCall") (some .source) .tooLarge]⟩ }

/-- The file is there, and the policy kept each extractor from it. -/
def excludedFile (xs : List Excluded) : Result :=
  { base (.trace "shop" "vendor/testdata/_x/main.go" 9 none) (.trace (.noFile [] xs)) [] with
    coverage := ⟨3, 3, []⟩ }
def everyExclusion : List Excluded :=
  [⟨"GoCall", .vendored⟩, ⟨"GoStub", .testdata⟩, ⟨"GoTool", .ignored⟩]
theorem excludedFile_ok : (excludedFile everyExclusion).Ok ∧
    ¬ (excludedFile everyExclusion.reverse).Ok ∧
    ¬ (excludedFile [⟨"GoCall", .vendored⟩, ⟨"GoCall", .ignored⟩]).Ok := by decide +kernel

/-- An unsupported form at the position. It is no call, and the answer points at it. -/
def oddCall : Placed := { call with obs := ⟨"go.call-unsupported", call.obs.fields⟩, gap := true }
def atForm (gs : List Nat) : Result :=
  { traceOf none 92 (.noSite gs [] []) [oddCall] with coverage := ⟨3, 0, [.form 1]⟩ }
/-! No call that an extractor reads is at the position. The file imports the package of a generated client. -/

def importApi := tp 2 "shop" "main.go" "go.import" [("package", 5, "x/api")]
def requireApi := tp 6 "shop" "go.mod" "go.requirement" [("module", 20, "x/api")]
def moduleApi := tp 9 "api" "go.mod" "go.module" [("module", 7, "x/api")]
def checkApi := tp 12 "api" "s_grpc.pb.go" "grpc.stub-method"
  [("method", 30, "Check"), ("constructor", 10, "NewSClient"), ("operation", 50, "/s.S/Check")]
def watchApi := tp 13 "api" "s_grpc.pb.go" "grpc.stub-method"
  [("method", 130, "Watch"), ("constructor", 10, "NewSClient"), ("operation", 150, "/s.S/Watch")]
def unread (clients : List (List Nat)) : Result :=
  traceOf none 200 (.noSite [] [] clients) [importApi, requireApi, moduleApi, checkApi, watchApi]
def toApi : List (List Nat) := [[2, 6, 9, 12], [2, 6, 9, 13]]

/-- The clients stand in order, each once. Each starts in the file, and none rests on an unsupported form. -/
theorem unread_wrong : ∀ r ∈ [unread toApi.reverse, unread (toApi ++ [[2, 6, 9, 13]]), unread ([] :: toApi),
      unread (toApi ++ [[9, 12]]),
      { unread toApi with
        evidence := [importApi, requireApi, moduleApi, checkApi, { watchApi with gap := true }]
        coverage := ⟨3, 0, [.form 13]⟩ }], ¬ r.Ok := by decide +kernel

/-- The file is inside a submodule that was not read. -/
def inSubmodule (gs : List Nat) : Result :=
  { base (.trace "shop" "third/main.go" 9 none) (.trace (.noFile gs [])) [] with
    coverage := ⟨3, 0, [.file "shop" "third" none none .submodule]⟩ }
/-- The position is on a call in a test, which production does not run. -/
def inTest : Result :=
  let blocked (t : Topic) : Finding :=
    let on := [Topic.operation, .contract, .destination].filter (· ∈ t.restsOn)
    fnd t none [] (.noRule :: on.map (.restsOn · .unresolved))
  traceOf none 92 (.site 1 (Topic.ofTrace.map blocked))
    [{ call with role := .test, scope := .test }]

/-! A second registration, `regX`, may be for the called service, and nothing says which package its
function comes from. -/

def regX : Placed :=
  tp 11 "south" "main.go" "go.registration" [("register", 70, "p.RegisterSServer")]
def loose : Reason := .unlinked [1, 3, 11] ["go.import"]
def weak (f : Finding) (rs : List Reason) : Finding :=
  { f with reasons := rs, answers := f.answers.map fun a =>
    { a with witnesses := a.witnesses.map ({ · with status := .inferred }) } }
def openTrace (registrations definitions : Finding → Finding) : Result :=
  let fs := head.map fun f =>
    if f.topic = .registrations then registrations f
    else if f.topic = .definitions then definitions f else f
  let below : List Reason :=
    if fs.any fun f => f.topic = .definitions && f.hasOpen then [.restsOn .definitions .one] else []
  traceOf none 92 (.site 1 (fs ++ [fnd .destination none [] [.noEnvironment known],
    fnd .source none [] ([.restsOn .registrations .one] ++ below ++
      [.restsOn .destination .unresolved])])) (ev7 ++ [regX])
/-- A table can state the open item at the definitions too, as well as say that they rest on it. -/
def openItem : Result := openTrace (weak · [loose]) (weak · [loose, .restsOn .registrations .one])

/-- The handler of a linked registration is open. The chain ends at the stub's operation, 12, and
not at the registration, 5. -/
def openHandler : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .definitions then weak f [.unlinked [1, 3, 5, 12] ["go.method"]] else f) ++
    [fnd .destination none [] [.noEnvironment known],
      fnd .source none [] [.restsOn .definitions .one, .restsOn .destination .unresolved]]))
  (ev7 ++ [tp 12 "api" "s_grpc.pb.go" "go.wire" [("operation", 80, "/s.S/Check")]])

/-- A table need not tell which program runs a registration. -/
def named (value : Value) : Result := traceOf (some "production") 92 (.site 1 ((head.map fun f =>
    if f.topic = .registrations then
      { f with answers := f.answers.map fun a => { a with value } } else f) ++
    [fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [oneSource "production" .confirmed] []])) ev7

/-- The declaration of the operation, reported by `ps`. -/
def declaredBy (ps : List Placed) (st : Status) : Finding :=
  fnd .contract none [⟨.operation "/s.S/Check",
    ps.map fun p => w "trace.contract" [] [call, wire, p]
      (if p.origin.isAI then .inferred else st)⟩] []
def rest : List Finding :=
  [fnd .destination none [] [.noEnvironment known],
    fnd .source none [] [.restsOn .destination .unresolved]]
/-- A trace whose contract has the support `ps`. Each other answer has the reasons `rs`. -/
def declared (ps : List Placed) (rs : List Reason) : Result :=
  let block (f : Finding) : Finding := if rs = [] then f else weak f (rs ++ f.reasons)
  traceOf none 92 (.site 1 ((head.map fun f =>
      if f.topic = .contract then declaredBy ps .confirmed else block f) ++
      rest.map fun f => if f.topic = .source then block f else f))
    ([call, wire, rpc, regN, han, bindN, rpcAI].filter fun p => p ∉ [rpc, rpcAI] ∨ p ∈ ps)
/-- Only an AI reports the declaration, so nothing that rests on it is confirmed. -/
def aiDeclared : Result := declared [rpcAI] [.restsOn .contract .one]
/-- An AI reports it too, and the other report is enough. -/
def aiBeside : Result := declared [rpc, rpcAI] []

theorem examples_ok : ∀ r ∈ [providers, consumers, absent, explain, graph, trace, noEnv, overlap,
    noRule, narrow, through ["deploy"], partial', tooLarge [0],
    atForm [0], unread toApi, inSubmodule [0], inTest, openItem, openHandler, named (.registration 5 none),
    named (.registration 5 (some "north")), aiDeclared, aiBeside], r.Ok := by decide +kernel

/-! ## What is refused -/

def withFinding (f : Finding) : Result :=
  { consumers with body := .dependencies ⟨[4, 9], [f], 0⟩ }

/-- `consumers` with `sdk` missing from the evidence. -/
def dangling : Result := { consumers with evidence := [req, fork] }
def spare : Result := { consumers with evidence := [web, req, sdk, fork] }
def repeated : Result := { consumers with evidence := [req, sdk, sdk, fork] }
/-- The conflict is shown as one answer. -/
def sure : List Answer :=
  [⟨.occurrence 4, [wit [1, 4] .confirmed]⟩, ⟨.occurrence 9, [wit [1, 9] .confirmed]⟩]
def hidden : Result := withFinding { ambiguous with outcome := .one, answers := sure }
def bothSure : Result := withFinding { ambiguous with answers := sure }
def sureConflict : Result := withFinding { ambiguous with
  answers := [⟨.occurrence 4, [wit [1, 4] .confirmed]⟩, ⟨.occurrence 9, [wit [1, 9] .inferred]⟩] }
def lostAssumption : Result := withFinding { ambiguous with
  answers := ambiguous.answers.map fun a =>
    { a with witnesses := a.witnesses.map ({ · with assumes := [] }) } }
def unsupported : Result := withFinding { ambiguous with
  answers := [⟨.occurrence 4, []⟩, ⟨.occurrence 9, [wit [1, 9] .inferred]⟩] }
def reordered : Result := withFinding { ambiguous with answers := ambiguous.answers.reverse }
/-- `web` does not depend on `sdk` in this order of the pair. -/
def backwards : Result :=
  { explain with request := { explain.request with query := .explain "sdk" "web" } }
def gapIgnored : Result :=
  { providers with
    body := .dependencies ⟨[0, 4], [{ found with gaps := [0] }], 0⟩
    coverage := ⟨3, 0, [.file "web" "vendor.mod" (some "GoMod") (some .source) .tooLarge]⟩ }
/-- `north` is confirmed as the source although `west` competes. -/
def pathWins : Result := traceOf (some "production") 92 (.site 1 (head ++ conflict.take 1 ++
    [fnd .source (some "production") [srcNorth .confirmed] []]))
  [call, wire, rpc, regN, han, bindN, bindN', bindW]
/-- Production is chosen although the request names no environment. -/
def chosen : Result := { trace with request := noEnv.request }

/-- A reason names an occurrence that is not there. -/
def danglingReason : Result := withFinding { ambiguous with
  reasons := [.stopped "go.require" [] [1, 77] ["go.module"]] }
/-- The finding admits that no environment was named, and gives `north` all the same. -/
def silent : Result := traceOf none 92 (.site 1 (head ++
    [fnd .destination none [toNorth .inferred] [.noEnvironment known],
      fnd .source none [] [.restsOn .destination .one]]))
  [call, wire, rpc, regN, han, bindN, bindN']

/-- Production is asked about, and staging is answered. -/
def otherEnv : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [oneNorth "staging" .confirmed] [],
      fnd .source (some "production") [oneSource "production" .confirmed] []])) ev7
/-- The value is right, and its key belongs to staging. -/
def otherParam : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [oneSource "staging" .confirmed] []])) ev7
/-- The source is confirmed over a destination that has a gap. -/
def overGap : Result :=
  partly (fnd .source (some "production") [oneSource "production" .confirmed] [])
/-- As `partial'`, without saying what stands in the way. -/
def unsaid : Result :=
  partly (fnd .source (some "production") [oneSource "production" .inferred] [])
/-- The operation is confirmed although no contract was found for it. -/
def noContract : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .contract then
      fnd .contract none [] [.stopped "trace.contract" [] [1, 3] ["proto.rpc"]] else f) ++ rest))
  [call, wire, regN, han, bindN]
/-- A registration in a test stands in for production. -/
def double : Result := traceOf none 92 (.site 1 (head ++ rest))
  [call, wire, rpc, { regN with role := .test, scope := .test }, han, bindN]
/-- The support ends at `sdk`, and the answer is `fork`. -/
def elsewhere : Result :=
  withFinding { found with answers := [⟨.occurrence 9, [wit [1, 4] .confirmed]⟩] }
/-- Nothing stands against the answer, and it is not confirmed. -/
def timid : Result := { explain with
  body := .dependencies
    ⟨[4], [{ found with answers := [⟨.occurrence 4, [wit [1, 4] .inferred]⟩] }], 0⟩
  evidence := [req, sdk] }
/-- `rest` for an environment that the request did name. -/
def lyingReason : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [] [.noEnvironment known],
      fnd .source (some "production") [] [.restsOn .destination .unresolved]])) ev7
def knownAfterAll : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [] [.unknownEnvironment known],
      fnd .source (some "production") [] [.restsOn .destination .unresolved]])) ev7
def g (path : String) : Gap := .file "web" path none none .tooLarge
def swappedGaps : Result := { consumers with coverage := ⟨3, 0, [g "b", g "a"]⟩ }
def swappedReasons : Result := withFinding { ambiguous with
  reasons := [.stopped "b" [] [1] [], .stopped "a" [] [1] []] }
def swappedAssumes : Result := { trace with body := .trace (.site 1 ((head ++ conflict).map fun f =>
  { f with answers := f.answers.map fun a =>
    { a with witnesses := a.witnesses.map fun x => { x with assumes := x.assumes.reverse } } })) }

/-- `web` leans on `sdk`, which the graph does not list. -/
def unlistedProvider : Result := base .graph (.graph ⟨[0], [found], 0⟩ [edge]) [web, req, sdk]
def answerIn (ss : List Scope) (d : Dependencies) (ev : List Placed) : Result :=
  { base (.consumers none "x/sdk") (.dependencies d) ev with
    request := ⟨"sha256:5e1f", .consumers none "x/sdk", ss⟩ }
/-- A runtime reference in an answer about tests. -/
def outOfScope : Result := answerIn [.test] ⟨[4], [found], 0⟩ [req, sdk]
/-- `web` declares another key. -/
def otherKey : Result := answerIn allScopes ⟨[0, 4], [found], 0⟩ [web, req, sdk]
def droppedEdge : Result := base .graph (.graph ⟨[0, 4], [found], 0⟩ []) [web, req, sdk]
def edgeTo (e : RepoEdge) : Result := base .graph (.graph ⟨[0, 4], [found], 0⟩ [e]) [web, req, sdk]
/-- The text does not have the length of its span. -/
def misplaced : Result := { explain with evidence :=
  [{ req with obs := ⟨"go.require", [⟨"path", ⟨22, 5⟩, "x/other"⟩]⟩ }, sdk, fork] }
def wrongValue : Result :=
  withFinding { found with answers := [⟨.operation "x", [wit [1, 4] .confirmed]⟩] }
def silentNone : Result := withFinding { found with outcome := .unresolved, answers := [] }
def gapRange : Result := withFinding { ambiguous with gaps := [5] }
def otherSubject : Result := withFinding { ambiguous with subject := 4 }
def offSite : Result :=
  { overlap with request := ⟨"s", .trace "shop" "main.go" 500 none, [.runtime]⟩ }
def lonely : Result := traceOf none 92 (.choose [1]) [call]
def noRuleYet : Result := withFinding { ambiguous with reasons := [.noRule] }

def wrongKind : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .definitions then { f with answers := f.answers.map fun a =>
      { a with value := .operation "/s.S/Check" } } else f) ++ rest)) ev7
def otherValue : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production")
        [⟨.destination "staging" "north", (oneNorth "production" .confirmed).witnesses⟩] [],
      fnd .source (some "production") [oneSource "production" .confirmed] []])) ev7
/-- The reason is given, and the source is confirmed all the same. -/
def saidAndSure : Result := partly
  (fnd .source (some "production") [oneSource "production" .confirmed] [.restsOn .destination .one])
def aiSure : Result := { base (.explain "web" "sdk") (.dependencies ⟨[4], [{ found with answers :=
    [⟨.occurrence 4, [{ wit [1, 4] .confirmed with
      assumes := [.extractor "GoMod", .ai "m"] }]⟩] }], 0⟩)
  [req, { sdk with origin := .ai "m" }] with diagnostics := [] }
/-- No environment was named, and a source is given. -/
def sourceAnyway : Result := traceOf none 92 (.site 1 (head ++
    [fnd .destination none [] [.noEnvironment known],
      fnd .source none [oneSource "production" .inferred] [.restsOn .destination .unresolved]])) ev7
def elsewhereAsked : Result := { noEnv with
  request := { noEnv.request with query := .trace "shop" "main.go" 500 none } }
def otherConsumer : Result := { explain with
  request := { explain.request with query := .explain "api" "sdk" } }
/-- The answer lists `fork` as if it were `sdk`. -/
def otherProvider : Result := { explain with body := .dependencies ⟨[4, 9], [ambiguous], 0⟩ }
def halfListed : Result := base .providers (.dependencies ⟨[4], [ambiguous], 0⟩) [req, sdk, fork]

/-- A confirmed source with no definition behind it. -/
def noDefinition : Result := traceOf (some "production") 92 (.site 1 ((head.map fun f =>
    if f.topic = .definitions then
      fnd .definitions none [] [.stopped "trace.definition" [] [1, 3] ["go.handler"]] else f) ++
    [fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [oneSource "production" .confirmed] []])) ev7
/-- The source is at `south`, and the only target is `north`. -/
def substituted : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [{ oneSource "production" .confirmed with
        value := .source "south" "north.S.Check" }] []])) ev7
def forkUnlisted : Result := { consumers with body := .dependencies ⟨[4], [ambiguous], 0⟩ }
/-- A second module of `sdk` answers, and is not listed. -/
def twinUnlisted : Result := { explain with evidence := [req, sdk, { fork with repo := "sdk" }] }

/-- The source follows the binding to `west`, and the one target is `north`. -/
def otherBinding : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination (some "production") [oneNorth "production" .confirmed] [],
      fnd .source (some "production") [⟨.source "north" "north.S.Check",
        [prod "trace.source" [call, bindW, regN, han] .confirmed]⟩] []])) (ev7 ++ [bindW])

/-- The registration that is left is confirmed over the open item. -/
def openSure : Result :=
  openTrace ({ · with reasons := [loose] }) (weak · [.restsOn .registrations .one])
/-- Its handler is confirmed, although the open registration may have another. -/
def openBelow : Result := openTrace (weak · [loose]) id
/-- As `openBelow`, and the source keeps quiet about the open item too. -/
def openUnsaid : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .registrations then weak f [loose] else f) ++ rest)) (ev7 ++ [regX])
/-- The registration is not in its own support. -/
def strayRegistration : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .registrations then { f with answers := f.answers.map fun a =>
      { a with value := .registration 7 none } } else f) ++ rest)) ev7
/-- As `strayRegistration`, with no definition that would show it. -/
def strayAlone : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .registrations then { f with answers := f.answers.map fun a =>
      { a with value := .registration 7 none } }
    else if f.topic = .definitions then
      fnd .definitions none [] [.stopped "trace.definition" [] [1, 3] ["go.handler"]] else f) ++
    rest)) [call, wire, rpc, regN, bindN]
/-- One registration is given twice, once with its program and once without, or with another. -/
def twice (program : Option String) : Result := traceOf none 92 (.site 1 ((head.map fun f =>
    if f.topic = .registrations then { f with
      outcome := .alternatives
      answers := [⟨.registration 5 (some "north"),
          [w "trace.registration" [] [call, wire, regN] .inferred]⟩,
        ⟨.registration 5 program, [w "trace.registration" [] [call, wire, regN, han] .inferred]⟩] }
    else f) ++ rest)) ev7
/-- The open item does not start at the call. -/
def openElsewhere : Result :=
  openTrace (weak · [.unlinked [3, 11] ["go.import"]]) (weak · [.restsOn .registrations .one])

theorem wrong_refused : ∀ r ∈ [dangling, spare, repeated, hidden, sureConflict, lostAssumption,
    unsupported, reordered, backwards, gapIgnored, pathWins, chosen, danglingReason, silent,
    otherEnv, otherParam, overGap, unsaid, noContract, double, elsewhere, timid, lyingReason,
    knownAfterAll, swappedGaps, swappedReasons, swappedAssumes, through [],
    through ["deploy", "web"], tooLarge [], atForm [], inSubmodule [], noDefinition, substituted,
    otherBinding, forkUnlisted, twinUnlisted, openSure, openBelow, openElsewhere, openUnsaid,
    strayRegistration, strayAlone, twice none, twice (some "south"), named (.registration 3 none),
    named (.registration 5 (some "south")), unlistedProvider, outOfScope, otherKey, droppedEdge,
    edgeTo { edge with providingRepo := "web" }, edgeTo { edge with scope := .test }, misplaced,
    wrongValue, bothSure, wrongKind, otherValue, saidAndSure, aiSure, sourceAnyway,
    elsewhereAsked, otherConsumer, otherProvider, halfListed, silentNone, gapRange, otherSubject,
    offSite, lonely, noRuleYet],
    ¬ r.Ok := by
  decide +kernel

/-- The operation is confirmed, and only an AI says that anything declares it. -/
def aiSettles : Result := declared [rpcAI] []

/-! ### Order, repetition and the parts of a request -/

def withTrace (r : Result) (g : List Finding → List Finding) : Result :=
  match r.body with
  | .trace (.site i fs) => { r with body := .trace (.site i (g fs)) }
  | _ => r
def onTopic (t : Topic) (g : Finding → Finding) (f : Finding) : Finding :=
  if f.topic = t then g f else f
/-- The two supports of `north` stand in the other order. -/
def swappedWitnesses : Result := withTrace trace (·.map (onTopic .destination fun f =>
  { f with answers := f.answers.map fun a => { a with witnesses := a.witnesses.reverse } }))
/-- One target is given twice, with one support each. -/
def splitValue : Result := withTrace trace (·.map (onTopic .destination fun f =>
  { f with
    outcome := .conflict
    answers := [bindN, bindN'].map fun b =>
      ⟨.destination "production" "north", [prod "trace.destination" [call, b] .inferred]⟩ }))
/-- One support gives two targets. -/
def sharedKey : Result := withTrace trace (·.map (onTopic .destination fun f =>
  { f with answers := [toNorth .inferred, ⟨.destination "production" "west",
      [prod "trace.destination" [call, bindN'] .inferred,
        prod "trace.destination" [call, bindW] .inferred]⟩] }))
def missingQuestion : Result :=
  { withTrace noEnv (·.filter (·.topic ≠ .contract)) with
    evidence := [call, wire, regN, han, bindN] }
/-- Production is asked about, and the findings do not say so. -/
def lostEnv : Result := traceOf (some "production") 92 (.site 1 (head ++
    [fnd .destination none [] [.stopped "trace.destination" [] [1] []],
      fnd .source none [] [.restsOn .destination .unresolved]])) [call, wire, rpc, regN, han]
def twoSubjects : Result :=
  withTrace noEnv (·.map (onTopic .destination fun f => { f with subject := 3 }))
def twoGaps (gs : List Nat) : Result :=
  { withFinding { ambiguous with gaps := gs } with coverage := ⟨3, 0, [g "a", g "b"]⟩ }
def noFileAt : Result := traceOf none 9 (.noFile [] []) []
def nothingFor (q : Query) : Result := base q (.dependencies ⟨[], [], 0⟩) []
def swappedSites : Result := traceOf (some "production") 22 (.choose [2, 1]) [call, call']
def swappedProviders : Result :=
  { consumers with body := .dependencies ⟨[9, 4], [ambiguous], 0⟩ }
def alone (i : Nat) : Finding := ⟨.dependency, i, none, .unresolved, [], [.noRule], []⟩
def twoReads (fs : List Finding) (unlisted : Nat) : Result :=
  base .graph (.graph ⟨[], fs, unlisted⟩ []) [envRead, { envRead with id := 3 }]
def knowing (ks : List EnvName) : Result :=
  withTrace noEnv (·.map (onTopic .destination fun f => { f with reasons := [.noEnvironment ks] }))
def wanting (ws : List String) : Result :=
  withFinding { ambiguous with reasons := [.stopped "go.require" [] [1] ws] }
def asking (q : Request) : Result := { providers with request := q }
def tracing (q : Query) (ss : List Scope) : Result := { overlap with request := ⟨"s", q, ss⟩ }
def uncounted : Result := { consumers with body := .dependencies ⟨[4, 9], [ambiguous], 1⟩ }
def unasked : Result := { providers with body := .dependencies ⟨[0], [found], 0⟩ }
/-- `web` declares and needs nothing here, so it is no part of the answer. -/
def idle (b : Dependencies → Dependencies) : Result :=
  { providers with body := .dependencies (b ⟨[0, 4], [found], 0⟩) }
def wrongTopic : Result := withFinding (fnd .contract none [] [.noRule])
def farSite : Result :=
  { providers with evidence := [web, { req with site := ⟨0, 1⟩ }, sdk] }

/-! ### Unsupported forms and incomplete questions -/

/-- The observation `i` is an unsupported form after all. -/
def formAt (i : Nat) (r : Result) : Result :=
  { r with evidence := r.evidence.map fun p => if p.id = i then { p with gap := true } else p }
/-- As `formAt`, and the coverage says so. -/
def saidForm (i : Nat) (r : Result) : Result :=
  { formAt i r with coverage := ⟨3, 0, [.form i]⟩ }
/-- The gap is said to be a form, and it is a call. -/
def noForm : Result := { atForm [0] with evidence := [call] }
/-- `web` answers its own requirement. -/
def ownProvider : Result := base .providers
  (.dependencies ⟨[1], [{ found with
    answers := [⟨.occurrence 1, [wit [1] .confirmed]⟩] }], 0⟩) [req]
/-- Only a form that is not supported, or an example, names the environment. It is still known. -/
def namedByForm : Result := saidForm 7 noEnv
def namedByExample : Result := { noEnv with
  evidence := [call, wire, rpc, regN, han, { bindN with role := .example, scope := .dev }] }
/-- A question that cannot be asked is said to be incomplete, so it would count nowhere. -/
def noQuestion (r : Result) (t : Topic) (env : Option String) : Result :=
  { r with coverage := ⟨3, 0, [.question t env "the Lake file is a program"]⟩ }
def cut (t : Topic) : Gap :=
  .question t (if t.takesEnv then some "production" else none) "the Lake file is a program"
/-- The scan could not state the question `t` in full. -/
def halfAsked (t : Topic) (gs : List Nat) (st : Status) : Result :=
  { withFinding { found with gaps := gs, answers := [⟨.occurrence 4, [wit [1, 4] st]⟩] } with
    body := .dependencies ⟨[4], [{ found with
      gaps := gs, answers := [⟨.occurrence 4, [wit [1, 4] st]⟩] }], 0⟩
    evidence := [req, sdk], coverage := ⟨3, 0, [cut t]⟩ }

/-! ### Answers of a trace that do not fit together -/

def otherOperation : Result := withTrace noEnv (·.map (onTopic .contract fun f =>
  { f with answers := f.answers.map fun a => { a with value := .operation "/s.S/Watch" } }))
/-- The definition is confirmed, and no registration is found. -/
def noRegistration : Result := withTrace noEnv (·.map (onTopic .registrations fun _ =>
  fnd .registrations none [] [.stopped "trace.registration" [] [1, 3] ["go.registration"]]))
/-- The file was not read, and here is a form in it. -/
def readAfterAll : Result := { atForm [0] with body := .trace (.noFile [0] []) }
def ruleAndNone : Result := base .graph (.graph
  ⟨[], [{ alone 2 with reasons := [.noRule, .stopped "r" [] [2] []] }], 0⟩ []) [envRead]
/-- A registration in a test opens an item of production. -/
def openDouble : Result :=
  { openItem with evidence := ev7 ++ [{ regX with role := .test, scope := .test }] }

/-! ### Diagnostics -/

def imported : Diagnostic :=
  { origin := ⟨"lean-imports", "4.37.1", "sha256:77"⟩, relation := "lean.import", context := "core"
    subject := 0, start := none, found := .found, bound := none
    answers := [⟨"Mitos.Core", some 1, none, true, [⟨[0, 1], []⟩]⟩], reasons := [], gaps := []
    places := [⟨"mitos", some "A.lean", none, none⟩, ⟨"mitos", some "B.lean", none, none⟩] }
def diagnosed (d : Diagnostic) : Result := { providers with diagnostics := [d] }

theorem diagnosed_ok : noFileAt.Ok ∧ (halfAsked .dependency [0] .inferred).Ok ∧
    (halfAsked .source [] .confirmed).Ok ∧
    namedByForm.Ok ∧ namedByExample.Ok ∧ (nothingFor (.consumers none "k")).Ok ∧
    (nothingFor (.explain "c" "p")).Ok ∧ (diagnosed imported).Ok ∧ (twoGaps [0, 1]).Ok ∧
    (wanting ["a", "b"]).Ok ∧
    (twoReads [alone 2, alone 3] 0).Ok ∧ (knowing [⟨"a", [7]⟩, ⟨"b", [7]⟩]).Ok := by
  decide +kernel

/-- Each breaks one rule about order, repetition, the request, a gap or a diagnostic. -/
theorem disorder_refused : ∀ r ∈ [formAt 7 noEnv,
    noQuestion providers .dependency (some "production"),
    noQuestion (named (.registration 5 none)) .destination none, formAt 4 explain,
    saidForm 4 explain, saidForm 1 explain, noForm,
    ownProvider, halfAsked .dependency [0] .confirmed, halfAsked .dependency [] .confirmed,
    halfAsked .source [0] .inferred, otherOperation, noRegistration, readAfterAll,
    ruleAndNone, openDouble,
    aiSettles, swappedWitnesses, splitValue, sharedKey,
    missingQuestion, lostEnv, twoSubjects, twoGaps [1, 0], twoGaps [0, 0], swappedSites,
    swappedProviders, twoReads [alone 3, alone 2] 0, twoReads [alone 2, alone 3] 1,
    knowing [⟨"b", [7]⟩, ⟨"a", [7]⟩], knowing [⟨"a", []⟩, ⟨"b", [7]⟩], knowing [⟨"a", [7, 7]⟩],
    wanting ["b", "a"], uncounted, unasked, wrongTopic, farSite,
    { graph with request := providers.request },
    twoReads [alone 2, { alone 3 with env := some "production" }] 0,
    edgeTo { edge with requiringRepo := "sdk" }, edgeTo { edge with ident := ⟨"env", "x/sdk"⟩ },
    edgeTo { edge with key := ⟨"other", [], [1, 4]⟩ },
    idle fun d => { d with findings := d.findings ++ [alone 4] },
    asking ⟨"", .providers, allScopes⟩,
    { nothingFor .providers with request := ⟨"s", .providers, []⟩ },
    asking ⟨"s", .providers, allScopes.reverse⟩, asking ⟨"s", .graph, allScopes⟩,
    asking ⟨"s", .trace "web" "go.mod" 7 none, [.runtime]⟩,
    tracing (.trace "shop" "main.go" 22 (some "")) [.runtime],
    tracing (.trace "shop" "main.go" 22 none) allScopes,
    { noFileAt with request := ⟨"s", .trace "" "main.go" 9 none, [.runtime]⟩ },
    { noFileAt with request := ⟨"s", .trace "shop" "" 9 none, [.runtime]⟩ },
    { noFileAt with request := ⟨"s", .trace "shop" "main.go" (2 ^ 53) none, [.runtime]⟩ },
    nothingFor (.consumers (some "") "k"), nothingFor (.consumers none ""),
    nothingFor (.explain "" "p"), nothingFor (.explain "c" ""),
    diagnosed { imported with subject := 2 }, diagnosed { imported with start := some 2 },
    diagnosed { imported with answers := [⟨"M", some 2, none, true, []⟩] },
    diagnosed { imported with answers := [⟨"M", none, none, true, [⟨[2], []⟩]⟩] },
    diagnosed { imported with places := imported.places ++ imported.places },
    diagnosed { imported with found := .noneFound }],
    ¬ r.Ok := by
  decide +kernel

/-! ## A codec that loses a witness -/

/-- `trace` with the second support of `north` withdrawn. The answer stays the same. -/
def oneSupport : Result :=
  let first := fun (a : Answer) => { a with witnesses := a.witnesses.take 1 }
  { trace with
    body := .trace (.site 1 ((head ++ conflict).map fun f =>
      { f with answers := f.answers.map first }))
    evidence := [call, wire, rpc, regN, han, bindN, bindW] }

theorem oneSupport_ok : oneSupport.Ok ∧ oneSupport ≠ trace := by decide +kernel

/-- No decoder repairs an encoder that writes both the same. -/
theorem dropping_not_exact {J : Type} (encode : Response → J) (decode : J → Option Response)
    (h : encode (.result trace) = encode (.result oneSupport)) :
    ¬ SchemaExact encode decode := fun hx =>
  oneSupport_ok.2 (Response.result.inj
    (hx.injective (examples_ok _ (by simp)) oneSupport_ok.1 h)).symm

end Mitos.Query.Examples
