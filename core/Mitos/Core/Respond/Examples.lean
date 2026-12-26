module

public import Mitos.Core.Respond.Go
public import Mitos.Core.Respond.Theorems
public import Mitos.Core.Respond.TraceExample
public import Mitos.Core.Snapshot.Examples

@[expose] public section

/-!
# Right results and wrong ones

Each right result here is well formed and meets the statements about its coverage and its answers
(`Right`). Each wrong one is well formed, so `Query.Result.Ok` takes it, and a statement of
`Mitos.Core.Respond.Obligation` refuses it. The names and texts are invented for this file.
-/

namespace Mitos.Respond.Examples

open Query (Topic Gap Reason Finding Dependencies Request Result Answer Witness)
open Rules (Value Rule)
open Rules.Examples (trace opSteps sourceSteps rpcStep plain)
open Snapshot.Examples (field small)

/-! ## Dependencies -/

/-- `small`, with an extractor for each type that the rules read. -/
def whole : Snapshot :=
  { small with extractors := small.extractors ++ [⟨"Rest", "77ab",
      ["go.import", "go.env-read", "gha.uses"].map fun t =>
        ⟨t, .runtime, "at", [⟨["at"], none⟩], false⟩⟩] }

def result (s : Snapshot) (q : Query.Query) (b : Query.Body) (read : Nat) (gaps : List Gap) :
    Result :=
  let r : Result := ⟨⟨"sha256:00", q, q.defaultScopes⟩, .unverified, b, ⟨read, 0, gaps⟩, [], []⟩
  { r with evidence := s.placed.filter fun p => r.refs.contains p.id }

def requirement : Finding where
  topic := .dependency
  subject := 1
  env := none
  outcome := .one
  answers := [⟨.occurrence 2,
    [⟨⟨"go.require", [], [1, 2]⟩, [.extractor "GoMod"], .confirmed⟩]⟩]
  reasons := []
  gaps := []

def providers : Result :=
  result whole .providers (.dependencies ⟨[0, 2], [requirement], 0⟩) 2 []

/-- Without the extractors of the other references there is no answer at all. -/
theorem small_refused : ¬ Covered Go.view small := by decide

theorem whole_ok : whole.Ok ∧ Covered Go.view whole := by decide +kernel

theorem providers_right : Right Go.view whole providers.request providers := by decide +kernel

/-- Nothing reads the variable, and the scan looked. -/
def port : Result :=
  result whole (.consumers (some "env") "PORT") (.dependencies ⟨[], [], 0⟩) 2 []

theorem port_right : Right Go.view whole port.request port := by decide +kernel

/-- Wrong results for `providers`: a reference and a declaration that are left out, a count that hides
one, a file that nobody read, and an observation of another commit. -/
def wrongProviders : List Result :=
  [result whole .providers (.dependencies ⟨[0, 2], [], 0⟩) 2 [],
    result whole .providers (.dependencies ⟨[2], [requirement], 0⟩) 2 [],
    result whole .providers (.dependencies ⟨[0, 2], [requirement], 1⟩) 2 [],
    { providers with coverage := ⟨3, 0, []⟩ },
    { providers with evidence := providers.evidence.map ({ · with rev := "0ther" }) }]

theorem wrongProviders_refused : ∀ r ∈ wrongProviders,
    r.Ok ∧ ¬ Right Go.view whole providers.request r := by decide +kernel

/-! ## A trace -/

/-- The fields of one observation, twenty bytes apart. -/
def seenAt (id start : Nat) (type : String) (fields : List (String × String)) : Snapshot.Entry :=
  ⟨id, ⟨type, fields.zipIdx.map fun ((n, t), i) => field n (start + 20 * i) t⟩⟩

def type (name : String) (fields : List String) (gap : Bool := false) : ObsType :=
  ⟨name, .runtime, fields.headD "", [⟨fields, none⟩], gap⟩

/-- The types that the invented table reads. -/
def types : List ObsType :=
  [type "call" ["function", "receiver", "method"],
    type "client" ["function", "name", "qualifier", "service", "connection"],
    type "import" ["alias", "package"], type "connection" ["function", "name", "key"],
    type "wire" ["package", "service", "method", "operation"], type "rpc" ["operation"],
    type "registration" ["qualifier", "service", "handler"], type "handler" ["receiver", "method"],
    type "workload" ["environment", "workload", "program"],
    type "binding" ["environment", "workload", "key", "to"],
    type "binding.unsupported" ["environment"] true,
    type "registration.unsupported" ["service"] true]

/-- One call, its client and its connection, a server with one handler, and one deployment. -/
def shop : Snapshot where
  rules := 2
  repos := [⟨"shop", "https://example.com/shop", "c0ffee", "MIT", 0, [], []⟩]
  extractors := [⟨"X", "77ab", types⟩]
  builds := []
  files :=
    let file (path : String) (es : List Snapshot.Entry) : Snapshot.File :=
      ⟨some "X", "shop", path, .read .source "5e1f" es⟩
    [file "shop.go"
        [seenAt 0 0 "call" [("function", "f"), ("receiver", "c"), ("method", "Check")],
          seenAt 1 100 "client" [("function", "f"), ("name", "c"), ("qualifier", "pb"),
            ("service", "Status"), ("connection", "n")],
          seenAt 2 200 "import" [("alias", "pb"), ("package", "gen")],
          seenAt 3 300 "connection" [("function", "f"), ("name", "n"), ("key", "K")]],
      file "gen.go" [seenAt 4 0 "wire" [("package", "gen"), ("service", "Status"),
        ("method", "Check"), ("operation", "/S/Check")]],
      file "s.proto" [seenAt 5 0 "rpc" [("operation", "/S/Check")]],
      file "north.go"
        [seenAt 6 0 "registration" [("qualifier", "pb"), ("service", "Status"), ("handler", "H")],
          seenAt 7 100 "import" [("alias", "pb"), ("package", "gen")]],
      file "h.go" [seenAt 8 0 "handler" [("receiver", "H"), ("method", "Check")]],
      file "prod"
        [seenAt 9 0 "workload" [("environment", "prod"), ("workload", "shop"),
            ("program", "shop.go")],
          seenAt 10 100 "workload" [("environment", "prod"), ("workload", "north"),
            ("program", "north.go")],
          seenAt 11 200 "binding" [("environment", "prod"), ("workload", "shop"), ("key", "K"),
            ("to", "north")]]]

theorem shop_ok : shop.Ok ∧ shop.Fits := by decide +kernel

def one (t : Topic) (env : Option String) (rule : String) (v : Value) (support : List Nat) :
    Finding where
  topic := t
  subject := 0
  env := env
  outcome := .one
  answers := [⟨v, [⟨⟨rule, env.toList, support⟩, [.extractor "X"], .confirmed⟩]⟩]
  reasons := []
  gaps := []

def none_ (t : Topic) (reasons : List Reason) (env : Option String := none) (gaps : List Nat := []) :
    Finding :=
  ⟨t, 0, env, .unresolved, [], reasons, gaps⟩

def shared : List Finding :=
  [one .operation none "trace.operation" (.operation "/S/Check") [0, 1, 2, 4],
    one .contract none "trace.contract" (.operation "/S/Check") [0, 1, 2, 4, 5],
    one .registrations none "trace.registrations" (.registration 6 none) [0, 1, 2, 4, 6, 7],
    one .definitions none "trace.definitions" (.definition "H.Check") [0, 1, 2, 4, 6, 7, 8]]

def ask (env : Option String) : Query.Query := .trace "shop" "shop.go" 41 env

def inProd : Result :=
  result shop (ask (some "prod")) (.trace (.site 0 (shared ++
    [one .destination (some "prod") "trace.destination" (.destination "prod" "north") [0, 1, 3, 9, 11],
      one .source (some "prod") "trace.source" (.source "north.go" "H.Check")
        [0, 1, 3, 9, 11, 10, 2, 4, 6, 7, 8]]))) 6 []

/-- Every question has one confirmed answer. -/
theorem inProd_right : Right traceView shop inProd.request inProd := by decide +kernel

def anywhere (known : List Query.EnvName) (gaps : List Gap) (s : Snapshot) : Result :=
  result s (ask none) (.trace (.site 0 (shared ++
    [none_ .destination [.noEnvironment known],
      none_ .source [.noEnvironment known, .restsOn .destination .unresolved]]))) s.files.length gaps

/-- With no environment none is chosen, and the known one is named. -/
theorem anywhere_right : Right traceView shop (anywhere [] [] shop).request
    (anywhere [⟨"prod", [9, 10, 11]⟩] [] shop) := by decide +kernel

/-- What a scan of `shop` gives when nothing looks for `types`, which stand in the files `paths`. The
ids are counted anew. -/
def lacking (types paths : List String) : Snapshot :=
  let files := shop.files.filter fun f => !paths.contains f.path
  let ids := (files.flatMap (·.found)).map (·.id)
  { shop with
    extractors := shop.extractors.map fun x =>
      { x with types := x.types.filter fun t => !types.contains t.name }
    files := files.map fun f => match f.outcome with
      | .read role blob es =>
        { f with outcome := .read role blob (es.map fun e => { e with id := ids.idxOf e.id }) }
      | _ => f }

/-- A well-formed scan in which nothing looks for one of the types has no answer to a trace. The last
type is one that `shop` never found, so only the list of the extractor shows that it is missing. -/
theorem lacking_refused : ∀ x ∈ [(["rpc"], ["s.proto"]), (["handler"], ["h.go"]),
      (["workload", "binding"], ["prod"]), (["binding.unsupported"], [])],
    (lacking x.1 x.2).Ok ∧ ¬ Covered traceView (lacking x.1 x.2) := by decide +kernel

theorem shop_covered : Covered traceView shop := by decide +kernel

/-- A trace of a byte of `path` at which no call stands, with the clients `cs`. -/
def noCall (path : String) (cs : List (List Nat)) : Result :=
  result shop (.trace "shop" path 1000 none) (.trace (.noSite [] [] cs)) 6 []

/-- A file that imports a generated client says so, and names its method. One that does not has none. -/
theorem noCall_right : Right traceView shop (noCall "shop.go" []).request (noCall "shop.go" [[2, 4]]) ∧
    Right traceView shop (noCall "h.go" []).request (noCall "h.go" []) := by decide +kernel

/-- "No call" alone is well formed and wrong there. So is a warning in the file without the import, half a
support, and a client beside those that the file uses. -/
theorem noCall_wrong : ¬ Right traceView shop (noCall "shop.go" []).request (noCall "shop.go" []) ∧
    (noCall "shop.go" []).Ok ∧
    ∀ x ∈ [("h.go", [[2, 4]]), ("shop.go", [[2]]), ("shop.go", [[2, 4], [7, 4]]), ("north.go", [[2, 4]])],
      ¬ Right traceView shop (noCall x.1 []).request (noCall x.1 x.2) := by decide +kernel

/-- `shop`, and a file of the policy's choice that only `X` was kept from. -/
def withVendor : Snapshot :=
  { shop with files := shop.files ++ [⟨some "X", "shop", "vendor/v.go", .excluded .vendored⟩] }

def inVendor (xs : List Query.Excluded) : Result :=
  { result withVendor (.trace "shop" "vendor/v.go" 0 none) (.trace (.noFile [] xs)) 6 [] with
    coverage := ⟨6, 1, []⟩ }

/-- A trace into a file that the policy left out says so. -/
theorem inVendor_right : withVendor.Ok ∧
    Right traceView withVendor (inVendor []).request (inVendor [⟨"X", .vendored⟩]) := by
  decide +kernel

/-- "No such file" alone is well formed and wrong, and so is another reason. -/
theorem inVendor_wrong : ∀ xs ∈ [[], [⟨"X", .ignored⟩], [⟨"Y", .vendored⟩]], (inVendor xs).Ok ∧
    ¬ Right traceView withVendor (inVendor []).request (inVendor xs) := by decide +kernel

/-- `shop`, with a binding for `staging` in a form that no model supports. -/
def withStaging : Snapshot :=
  { shop with files := shop.files ++ [⟨some "X", "shop", "staging", .read .source "5e1f"
      [seenAt 12 0 "binding.unsupported" [("environment", "staging")]]⟩] }

/-- That form names the environment, so a trace for `staging` does not call it unknown. -/
theorem staging_known : withStaging.Ok ∧
    (known withStaging).map (·.name) = ["prod", "staging"] ∧
    reasonsAt (traceView.table withStaging) (known withStaging) withStaging.scan .destination
      (some "staging") 0 = [.stopped "trace.destination" ["staging"] [0, 1, 3] ["workload"]] := by
  decide +kernel

/-- Wrong results for `inProd`: a call that is hidden, a file that was read and is said not to be, a
source and a target that are left out, and a rule that the table does not have. -/
def wrongTraces : List Result :=
  let site (fs : List Finding) : Result :=
    result shop (ask (some "prod")) (.trace (.site 0 fs)) 6 []
  let target := one .destination (some "prod") "trace.destination" (.destination "prod" "north")
    [0, 1, 3, 9, 11]
  [result shop (ask (some "prod")) (.trace (.noSite [] [] [])) 6 [],
    result shop (ask (some "prod")) (.trace (.noFile [] [])) 6 [],
    site (shared ++ [target, none_ .source [.noRule] (some "prod")]),
    site (shared ++ [none_ .destination [.noRule] (some "prod"),
      none_ .source [.noRule, .restsOn .destination .unresolved] (some "prod")]),
    site (shared ++ [one .destination (some "prod") "guess" (.destination "prod" "north")
      [0, 1, 3, 9, 11], none_ .source [.noRule] (some "prod")])]

theorem wrongTraces_refused : ∀ r ∈ wrongTraces,
    r.Ok ∧ ¬ Right traceView shop inProd.request r := by decide +kernel

/-! ## Why a view must join its answers

Each table here breaks one of the last three conditions of `View.Ok`. The one result that repeats what
the table derives is then not well formed, so no program could be correct for that view. -/

/-- `trace` with other rules for the topic `t`. -/
def bent (q : Rules.Question) (rules : List Rule) : View :=
  { traceView with table := fun _ => { (traceView.table shop) with
      rules := fun x => if x = q then rules else trace.rules x } }

/-- `inProd` with another finding for the topic of `f`. -/
def inProdWith (f : Finding) : Result :=
  match inProd.body with
  | .trace (.site i fs) => { inProd with
      body := .trace (.site i (fs.map fun g => if g.topic = f.topic then f else g)) }
  | _ => inProd

/-- `r` is what the table of `v` derives, and is not well formed. -/
abbrev Stuck (v : View) (r : Result) : Prop :=
  CoverageExact shop r ∧ AnswersExact v shop inProd.request r ∧ ¬ r.Ok

/-- A contract for an operation that the trace does not give. -/
theorem contract_needed : Stuck
    (bent .contract [⟨"trace.contract", [], opSteps ++ [rpcStep], fun _ => .operation "/S/Other"⟩])
    (inProdWith (one .contract none "trace.contract" (.operation "/S/Other") [0, 1, 2, 4, 5])) := by
  decide +kernel

/-- A definition that no registration leads to. -/
theorem definition_needed : Stuck
    (bent .definitions [⟨"trace.definitions", [], opSteps ++ [plain { types := ["handler"] }],
      fun _ => .definition "H.Check"⟩])
    (inProdWith (one .definitions none "trace.definitions" (.definition "H.Check")
      [0, 1, 2, 4, 8])) := by decide +kernel

/-- A source with a definition that the trace does not give. -/
theorem source_needed : Stuck
    (bent (.source "prod") [⟨"trace.source", ["prod"], sourceSteps "prod",
      fun _ => .source "north.go" "H.Other"⟩])
    (inProdWith (one .source (some "prod") "trace.source" (.source "north.go" "H.Other")
      [0, 1, 3, 9, 11, 10, 2, 4, 6, 7, 8])) := by decide +kernel

/-! ## Wrong programs -/

/-- A program that gives a wrong result breaks one of the three statements about results. -/
theorem not_correct {R : Responder} {v : View} {s : Snapshot} {req : Request} {r : Result}
    (hs : s.Ok) (hv : v.Ok s) (h : R v s req = .result r) (hr : ¬ Right v s req r) :
    ¬ Correct ⟨R⟩ := fun c => hr
  ⟨c .respond_ok v s req hs hv r h, c .respond_coverage v s req hs hv r h,
    c .respond_answers v s req hs hv r h⟩

/-- A program that answers from a scan that did not look for unsupported bindings. -/
theorem blind_program {R : Responder} {req : Request} {r : Result}
    (h : R traceView (lacking ["binding.unsupported"] []) req = .result r) : ¬ Correct ⟨R⟩ :=
  fun c =>
  have ⟨hs, hc⟩ := lacking_refused (["binding.unsupported"], []) (by simp)
  hc ((c .respond_refuses traceView _ req hs (traceView_ok _)).2.2.2 ⟨r, h⟩).2

/-- A program that refuses a good request. -/
theorem refusing_program {R : Responder} {m : String}
    (h : R Go.view whole providers.request = .error ⟨.invalidRequest, m⟩) : ¬ Correct ⟨R⟩ :=
  fun c => (c .respond_refuses Go.view whole _ whole_ok.1 (Go.view_ok _)).1.2 ⟨m, h⟩
    ⟨providers_right.1.1.1, rfl⟩

/-- A program that answers a bad one. -/
theorem answering_program {R : Responder} {r : Result}
    (h : R Go.view whole ⟨"", .graph, Query.allScopes⟩ = .result r) : ¬ Correct ⟨R⟩ := fun c =>
  absurd ((c .respond_refuses Go.view whole _ whole_ok.1 (Go.view_ok _)).2.2.2
    ⟨r, h⟩).1 (by decide)

/-- One that finds nothing. A correct program answers `port` and `providers` alike in form, and only
the second has findings. -/
theorem empty_program {R : Responder}
    (h : R Go.view whole providers.request =
      .result (result whole .providers (.dependencies ⟨[0, 2], [], 0⟩) 2 [])) :
    ¬ Correct ⟨R⟩ :=
  not_correct whole_ok.1 (Go.view_ok _) h
    (wrongProviders_refused _ (by simp [wrongProviders])).2

end Mitos.Respond.Examples
