module

public import MitosTable
public import Mitos.Core.Spec.Rules.Source
public import Mitos.Impl.Respond
public import Mitos.Impl.Rules.Grpc
public import Plugins.DeployBinding
public import Plugins.GoGrpcClient
public import Plugins.GoGrpcConn
public import Plugins.GoGrpcServer
public import Plugins.GoGrpcStub
public import Plugins.GoImport
public import Plugins.GoMod
public import Plugins.ProtoRpc

public section

/-!
`trace-labels` asks the rules of a gRPC trace (`Mitos.Rules.Source.table`) every question of a fixture of
`eval/oracle/trace/`, and sets the answers against its hand labels (#1365).

Each case becomes a snapshot of its own. The shipped plugins read its files in the roles that their
models give, and `Impl.Respond.respond` answers from it, as it does for every query. The files, the cases,
the sites and the environments come from the fixture, and the other tables are only compared. This is
glue: what decides is in the rules, and each result is checked again with the spec's own definitions
(`Labels.ask`).

**How the two are made comparable.** The rules name a thing by its observation and the labels by an id.
`Occurrence.reads` pairs them by file, role, spans and texts. Five things differ in form:

* One `grpc.client-call` holds the `client` and the `call` of the labels, and a `grpc.handler` with its
  `grpc.registration` one `registration`.
* A `go.replace` in force stands for the requirement of the module that it replaces. The labels give the
  requirement.
* The labels put the `.proto` declaration in the support of every answer behind an operation. The rules
  give it to `contract`, on which those questions rest, so it is added from there.
* The labels name the program of a registration, and the rules the registration alone. The program is
  worked out here, so the module that it takes is added to the support.
* The labels leave out `go.main` and `grpc.stub-service`.

**What a scan does not say yet, and is given here:** that `../<repository>` in a `replace` is the
repository next to it, as in the fixture, and which release the pin of grpc is, as its README says.
-/

namespace TraceLabels

open Mitos MitosTable
open Mitos.Run (Placed)
open Mitos.Query (Topic Finding)

/-! ## The labels -/

def headerOf : String → String
  | "observations" => "# id\tlayer\trepository\tpath\trole\ttype\tfield\tbyte\tlength\ttext"
  | "cases" => "# case\tsites\tenvironments\tlayers\tremove\tskip\twithdraw"
  | "answers" => "# case\tsite\tenvironment\tquestion\tvalue\tsupport"
  | "outcomes" => "# case\tsite\tenvironment\tquestion\toutcome\tunique\treasons\tgaps"
  | "gaps" => "# id\tcase\tquestions\tkind\tsubject"
  | _ => ""

def rows (dir : System.FilePath) (name : String) : IO (List (List String)) := do
  let head := headerOf name
  match table head (splitStr '\t' head).length (← IO.FS.readFile (dir / s!"{name}.tsv")) with
  | .ok rs => return rs
  | .error e => throw <| .userError s!"{dir}/{name}.tsv: {e}"

def cells (s : String) : List String := if s == "-" then [] else splitStr ',' s

/-- One field of a labelled occurrence, with its bytes. -/
structure Mark where
  name  : String
  start : Nat
  len   : Nat
  text  : String

structure Occurrence where
  id    : String
  repo  : String
  path  : String
  role  : String
  type  : String
  marks : List Mark

structure Case where
  name     : String
  layers   : List String := []
  remove   : List String := []
  skip     : List String := []
  withdraw : List String := []

structure Labels where
  dir         : System.FilePath
  occurrences : List Occurrence
  cases       : List Case
  answers     : List (List String)
  outcomes    : List (List String)
  gaps        : List (List String)

def Labels.load (dir : System.FilePath) : IO Labels := do
  let fields ← rows dir "observations"
  let ids := (fields.map (·[0]!)).eraseDups
  let occurrences := ids.filterMap fun id =>
    let mine := fields.filter (·[0]! == id)
    mine.head?.map fun r =>
      { id, repo := r[2]!, path := r[3]!, role := r[4]!, type := r[5]!
        marks := mine.map fun r => ⟨r[6]!, r[7]!.toNat!, r[8]!.toNat!, r[9]!⟩ : Occurrence }
  let given ← rows dir "cases"
  let cases := given.map fun r =>
    { name := r[0]!, layers := cells r[3]!, remove := cells r[4]!, skip := cells r[5]!
      withdraw := cells r[6]! : Case }
  let answers ← rows dir "answers"
  let outcomes ← rows dir "outcomes"
  -- Each case asks each question once, so no row can go missing without a word.
  let asked := given.flatMap fun r => (cells r[1]!).flatMap fun site =>
    ["operation", "registrations", "definitions"].map ([r[0]!, site, "-", ·]) ++
      (splitStr ',' r[2]!).flatMap fun env => ["destination", "source"].map ([r[0]!, site, env, ·])
  unless (outcomes.map (·.take 4)).isPerm asked do
    throw <| .userError s!"{dir}/outcomes.tsv does not have one row for each question of cases.tsv"
  unless answers.all fun r => asked.contains (r.take 4) do
    throw <| .userError s!"{dir}/answers.tsv answers a question that no case asks"
  return { dir, occurrences, cases, answers, outcomes, gaps := ← rows dir "gaps" }

/-! ## A snapshot of a case -/

structure Plugin where
  name     : String
  classify : String → FileClass
  types    : List ObsType
  run      : String → List Observation

def plugins : List Plugin :=
  [⟨"DeployBinding", Models.DeployBinding.classify, Models.DeployBinding.types, DeployBinding.extractor.run⟩,
   ⟨"GoGrpcClient", Models.GoGrpcClient.classify, Models.GoGrpcClient.types, GoGrpcClient.extractor.run⟩,
   ⟨"GoGrpcConn", Models.GoGrpcConn.classify, Models.GoGrpcConn.types, GoGrpcConn.extractor.run⟩,
   ⟨"GoGrpcServer", Models.GoGrpcServer.classify, Models.GoGrpcServer.types, GoGrpcServer.extractor.run⟩,
   ⟨"GoGrpcStub", Models.GoGrpcStub.classify, Models.GoGrpcStub.types, GoGrpcStub.extractor.run⟩,
   ⟨"GoImport", Models.GoImport.classify, Models.GoImport.types, GoImport.extractor.run⟩,
   ⟨"GoMod", Models.GoMod.classify, Models.GoMod.types, GoMod.extractor.run⟩,
   ⟨"ProtoRpc", Models.ProtoRpc.classify, Models.ProtoRpc.types, ProtoRpc.extractor.run⟩]

structure Source where
  repo : String
  path : String
  text : String

def Source.name (f : Source) : String := s!"{f.repo}/{f.path}"

def under (root : System.FilePath) : IO (List Source) := do
  let mut out := []
  unless ← root.pathExists do return []
  for p in ← root.walkDir do
    if ← p.isDir then continue
    let parts := splitStr '/' (String.ofList (p.toString.toList.drop (root.toString.length + 1)))
    out := ⟨parts.headD "", "/".intercalate (parts.drop 1), ← IO.FS.readFile p⟩ :: out
  return out.mergeSort (·.name ≤ ·.name)

def Labels.files (l : Labels) (layers : List String) : IO (List Source) := do
  let base ← under (l.dir / "repos")
  let more ← layers.mapM fun n => under (l.dir / "layers" / n)
  return base ++ more.flatten

/-- What a scan of these files records. `skip` names the files that it could not read. -/
def scan (files : List Source) (skip : List String) : Snapshot := Id.run do
  let mut out := #[]
  let mut next := 0
  for p in plugins do
    for f in files do
      match p.classify f.path with
      | .read role =>
        if skip.contains f.name then
          out := out.push ⟨some p.name, f.repo, f.path, .skipped .tooLarge (some role)⟩
        else
          let obs := p.run f.text
          let found := obs.zipIdx.map fun (o, i) => (⟨next + i, o⟩ : Snapshot.Entry)
          out := out.push ⟨some p.name, f.repo, f.path, .read role "" found⟩
          next := next + obs.length
      | .excluded why => out := out.push ⟨some p.name, f.repo, f.path, .excluded why⟩
      | .other => pure ()
  return { rules := Rules.version, builds := [], files := out.toList
           repos := (files.map (·.repo)).eraseDups.map fun r => ⟨r, "", "", "", 0, [], []⟩
           extractors := plugins.map fun p => ⟨p.name, "", p.types⟩ }

/-! ## The rules -/

/-- What the rules read. No scan ships them yet, so no view of the product lists these. -/
def needs : List String :=
  ["grpc.client-call", "grpc.raw-call", "go.import", "go.module", "go.requirement", "go.replace",
    "grpc.stub-method", "grpc.stub-gap", "grpc.registration", "grpc.registration-gap", "grpc.stub-service",
    "grpc.handler", "grpc.handler-gap", "go.method", "proto.rpc", "proto.rpc-gap", "grpc.connection",
    "grpc.connection-gap", "go.main", "deploy.workload", "deploy.binding", "deploy.binding-gap"]

/-- The release that a pinned repository of a fixture is. -/
def releases : List (String × String) := [("grpc", "v1.82.1")]

def inputs (s : Snapshot) : Rules.Grpc.Inputs :=
  let mods : List Rules.Grpc.ModFile :=
    (s.files.filter (·.extractor == some "GoMod")).map fun f => ⟨f.repo, f.path⟩
  Impl.Rules.Grpc.withLines
    { mods
      release := fun m => if m.path == "go.mod" then releases.lookup m.repo else none
      outside := fun m target => mods.find? fun x =>
        m.path == "go.mod" && x.path == "go.mod" && target == s!"../{x.repo}" } s.placed

def view : Respond.View where
  table s := Rules.Source.table (inputs s)
  needs   := needs

/-! ## Observations and labels -/

/-- An observation type, the type of the label that it reads, and the fields of the two that agree. -/
structure Pair where
  type  : String
  label : String
  marks : List (String × String)

def pairs : List Pair :=
  let same (ns : List String) := ns.map fun n => (n, n)
  [⟨"grpc.client-call", "call", same ["receiver", "method"]⟩,
    ⟨"grpc.client-call", "client", [("name", "client"), ("constructor", "constructor")]⟩,
    ⟨"grpc.raw-call", "invoke", same ["receiver"]⟩,
    ⟨"grpc.connection", "connection", [("name", "conn"), ("dial", "dial"), ("key", "key")]⟩,
    ⟨"go.import", "import", same ["package"]⟩,
    ⟨"go.module", "module", same ["module"]⟩,
    ⟨"go.requirement", "requirement", same ["module", "version"]⟩,
    ⟨"grpc.stub-method", "wire", same ["operation"]⟩,
    ⟨"proto.rpc", "rpc", same ["package", "service", "method"]⟩,
    ⟨"grpc.registration", "registration", same ["register"]⟩,
    ⟨"grpc.handler", "registration", [("register", "register"), ("handler", "type")]⟩,
    ⟨"go.method", "handler", [("receiver", "type"), ("method", "method")]⟩,
    ⟨"deploy.workload", "workload", same ["environment", "workload", "program"]⟩,
    ⟨"deploy.binding", "binding", same ["environment", "workload", "key", "service"]⟩,
    ⟨"deploy.binding-gap", "unsupported-binding", same ["environment", "workload"]⟩]

/-- The two end at one byte and say the same. The label writes a name with its qualifier. -/
def Mark.agrees (m : Mark) (f : Field) : Bool :=
  m.start + m.len == f.span.start + f.span.len && (m.text == f.text || m.text.endsWith s!".{f.text}")

def roleCell : Role → String
  | .test => "test"
  | .generated => "generated"
  | _ => "production"

def Occurrence.reads (o : Occurrence) (p : Placed) : Bool :=
  let mark (n : String) := o.marks.find? (·.name == n)
  o.repo == p.repo && o.path == p.path && o.role == roleCell p.role &&
    ((pairs.any fun r => r.type == p.obs.type && r.label == o.type && r.marks.all fun (n, m) =>
      (mark n).any fun x => (p.obs.field? m).any x.agrees) ||
    (p.obs.type == "go.replace" && o.type == "requirement" &&
      (mark "module").any fun x => (p.obs.field? "module").any (·.text == x.text)))

/-- What the labels leave out of a support. -/
def unlabelled : List String := ["go.main", "grpc.stub-service"]

/-- The label ids of an observation. One with none is written out, so that it matches no label. -/
def Labels.idsOf (l : Labels) (p : Placed) : List String :=
  match (l.occurrences.filter (·.reads p)).map (·.id) with
  | [] => if unlabelled.contains p.obs.type then [] else [s!"{p.obs.type}@{p.repo}/{p.path}:{p.site.start}"]
  | is => is

def inOrder (xs : List String) : List String := xs.mergeSort (· ≤ ·)

/-- Each once, in order. -/
def sorted (xs : List String) : List String := (inOrder xs).eraseDups

def orDash (xs : List String) : String := if xs.isEmpty then "-" else ",".intercalate xs

/-! ## Asking the rules -/

/-- The case, with `more` files that the fixture does not have. A withdrawn observation leaves the others
their ids. -/
def Labels.snapshot (l : Labels) (c : Case) (more : List Source) : IO Snapshot := do
  let s := scan (((← l.files c.layers) ++ more).filter fun f => !c.remove.contains f.name) c.skip
  let gone := (s.placed.filter fun p => (l.idsOf p).any c.withdraw.contains).map (·.id)
  return { s with files := s.files.map fun f => match f.outcome with
    | .read r b es => { f with outcome := .read r b (es.filter fun e => !gone.contains e.id) }
    | _ => f }

def _root_.Mitos.Query.Finding.confirmed (f : Finding) : Bool :=
  f.answers.any fun a => a.witnesses.any (·.status == .confirmed)

/-- The findings for one site, and the gaps that they name by position. No proof says that `view` is
`View.Ok`, so each result is checked with the definitions that `respond` owes. The response takes from
`Topic.restsOn` which questions an answer rests on, and the resolver from the table. So the two are also
compared on `source`, which rests on all that comes before it. -/
def Labels.ask (l : Labels) (s : Snapshot) (site env : String) : IO (List Finding × List Query.Gap) := do
  let some o := l.occurrences.find? (·.id == site) | throw <| .userError s!"no occurrence {site}"
  let some m := o.marks.find? (·.name == "receiver") | throw <| .userError s!"{site} has no receiver"
  let req : Query.Request :=
    { snapshot := "labels", query := .trace o.repo o.path m.start (if env == "-" then none else env)
      scopes := [.runtime] }
  match Impl.Respond.respond view s req with
  | .error e => throw <| .userError s!"{site}: {e.message}"
  | .result r =>
    unless decide (r.Ok ∧ Respond.CoverageExact s r ∧ Respond.AnswersExact view s req r) do
      throw <| .userError s!"{site}, {env}: the result is not what the rules say"
    match r.body with
    | .trace (.site i fs) =>
      let cut := Respond.cut req.scopes s.scan
      for f in fs do
        if f.topic == .source then if let some e := f.env then
          let said := (Impl.Rules.resolve (view.table s) cut (.source e)).filter (·.subject == i)
          unless said.any (·.answers.any (·.status == .confirmed)) == f.confirmed do
            throw <| .userError s!"{site}, {env}: the resolver and the response differ on what is confirmed"
      return (fs, r.coverage.gaps)
    | _ => throw <| .userError s!"{site}: the rules find no single call there"

/-! ## The answers in the form of the labels -/

def topics : List (String × Topic) :=
  [("operation", .operation), ("registrations", .registrations), ("definitions", .definitions),
    ("destination", .destination), ("source", .source)]

def topicCell (t : Topic) : String := ((topics.find? (·.2 == t)).map (·.1)).getD "contract"

/-- The `go.mod` at the root of a repository, which is the only one that a fixture has. -/
def rootModule (ps : List Placed) (repo : String) : Option Placed :=
  ps.find? fun p => p.obs.type == "go.module" && p.repo == repo && p.path == "go.mod"

/-- A path in a repository as an import path. -/
def importPath (ps : List Placed) (repo : String) (rest : List String) : String :=
  let name := ((rootModule ps repo).bind (·.obs.field? "module")).map (·.text)
  "/".intercalate (name.getD s!"no module in {repo}" :: rest)

def definitionCell (ps : List Placed) (name : String) : String :=
  let parts := splitStr '/' name
  importPath ps (parts.headD "") (parts.drop 1)

/-- A value as the labels write it, and the observations that this takes beside its support. -/
def valueCell (ps : List Placed) : Rules.Value → String × List Placed
  | .operation n => (n, [])
  | .registration i _ => match ps.find? (·.id == i) with
    | some p => (importPath ps p.repo (splitStr '/' p.path).dropLast, (rootModule ps p.repo).toList)
    | none => ("?", [])
  | .definition n => (definitionCell ps n, [])
  | .destination e s => (s!"{e}/{s}", [])
  | .source g n => (s!"{g} -> {definitionCell ps n}", [])
  | v => (reprStr v, [])

def outcomeCell : Query.Outcome → String
  | .one => "one"
  | .alternatives => "alternatives"
  | .conflict => "conflict"
  | .unresolved => "unresolved"

def supports (f : Finding) : List (List Nat) := f.answers.flatMap fun a => a.witnesses.map (·.key.support)

/-- The `answers` rows of a finding, each a value and its support. Two supports that the labels cannot tell
apart give two rows. -/
def Labels.answersOf (l : Labels) (ps : List Placed) (fs : List Finding) (f : Finding) : List String :=
  let contract := if f.topic.restsOn.contains .contract then
      (fs.filter (·.topic == .contract)).flatMap fun c => (supports c).flatten
    else []
  inOrder <| f.answers.flatMap fun a =>
    let (value, more) := valueCell ps a.value
    a.witnesses.map fun w =>
      let support := ps.filter fun p => (w.key.support ++ contract).contains p.id
      s!"{value}\t{orDash (sorted ((support ++ more).flatMap l.idsOf))}"

/-- The words of the labels that a reason of the rules gives. -/
def wordsOf (ps : List Placed) (f : Finding) : Query.Reason → List String
  | .noEnvironment _ => ["no-environment-selected"]
  | .unknownEnvironment _ => ["unknown-environment"]
  | .restsOn .operation .unresolved => ["unknown-operation"]
  | .restsOn .destination .unresolved => ["no-destination"]
  | .restsOn .destination .conflict => ["destination-conflict"]
  | .noRule => if f.topic == .operation then ["method-not-literal"] else []
  -- A chain that stopped beside an answer explains nothing.
  | .stopped _ _ support wants =>
    if !f.answers.isEmpty then []
    else if f.topic == .destination && wants == ["deploy.binding"] then ["no-binding"]
    else if f.topic == .operation && wants == ["go.module"] && support.length == 3 then ["no-client-source"]
    else if (f.topic == .registrations || f.topic == .definitions) && wants == ["grpc.registration"] then
      ["no-registration"]
    else []
  -- An open item behind the target, whose service the binding at position 5 names.
  | .unlinked support _ =>
    if f.topic == .source then
      ((support[5]?.bind fun i => ps.find? (·.id == i)).bind (·.obs.field? "service")).toList.map
        (s!"no-registration:{·.text}")
    else []
  | _ => []

/-- The file of a gap. -/
def gapFile (ps : List Placed) : Query.Gap → List String
  | .file repo path .. => [s!"{repo}/{path}"]
  | .form i => ((ps.find? (·.id == i)).map fun p => s!"{p.repo}/{p.path}").toList
  | g => [reprStr g]

/-- The labels' gaps that lie outside every pinned file. No snapshot can show one (#1371, decision 8). -/
def outside : List String :=
  ["proto-not-pinned", "servers-outside-pins", "client-not-pinned", "runtime-target"]

/-! ## The comparison -/

inductive Kind where
  /-- A confirmed answer that the labels do not call unique. Nothing excuses one. -/
  | falseUnique
  | notConfirmed | answers | outcome | reasons | gaps | withdrawal | reading
  deriving DecidableEq

def Kind.show : Kind → String
  | .falseUnique => "false unique"
  | .notConfirmed => "not confirmed"
  | .answers => "answers"
  | .outcome => "outcome"
  | .reasons => "reasons"
  | .gaps => "gaps"
  | .withdrawal => "withdrawal"
  | .reading => "reading"

structure Difference where
  kind   : Kind
  /-- The case, the site, the environment and the question, or the id of an occurrence. -/
  where_ : String
  deriving DecidableEq

structure Row where
  question  : String
  labelled  : Bool
  confirmed : Bool
  answers   : Nat
  found     : List (Difference × String)

/-- One row of `outcomes.tsv`, with its rows of `answers.tsv`. Each reason of the labels must be among those
of the rules. The rules give more, one for each chain that stopped. -/
def Labels.compareRow (l : Labels) (ps : List Placed) (fs : List Finding) (gaps : List Query.Gap)
    (r : List String) : IO Row := do
  let [c, site, env, question, outcome, unique, reasons, gapIds] := r
    | throw <| .userError "a bad outcomes row"
  let some f := (topics.lookup question).bind fun t => fs.find? (·.topic == t)
    | throw <| .userError s!"no finding for {question}"
  let at_ := " ".intercalate [c, site, env, question]
  let want := inOrder <| (l.answers.filter (·.take 4 == r.take 4)).map fun a =>
    s!"{a[4]!}\t{orDash (sorted (cells a[5]!))}"
  let got := l.answersOf ps fs f
  let words := sorted (f.reasons.flatMap (wordsOf ps f))
  let missing := (cells reasons).filter (!words.contains ·)
  let wantGaps := sorted <| (cells gapIds).filterMap fun g =>
    (l.gaps.find? (·[0]! == g)).bind fun x => if outside.contains x[3]! then none else some x[4]!
  let gotGaps := sorted <| f.gaps.flatMap fun n => (gaps[n]?.map (gapFile ps)).getD []
  let open_ := f.reasons.filterMap fun
    | .unlinked support wants => some s!"{",".intercalate ((support.getLast?.bind fun i =>
        ps.find? (·.id == i)).toList.flatMap l.idsOf)} wants {"/".intercalate wants}"
    | .restsOn t o => some s!"rests on {topicCell t}, which is not settled (outcome {outcomeCell o})"
    | _ => none
  let mut found := []
  if f.confirmed && unique != "yes" then
    found := (⟨.falseUnique, at_⟩, s!"labelled {outcome}, {reasons}, {gapIds}") :: found
  if !f.confirmed && unique == "yes" then
    found := (⟨.notConfirmed, at_⟩, "; ".intercalate (sorted open_)) :: found
  if want != got then found := (⟨.answers, at_⟩, s!"labels {want}, rules {got}") :: found
  if outcomeCell f.outcome != outcome then
    found := (⟨.outcome, at_⟩, s!"labels {outcome}, rules {outcomeCell f.outcome}") :: found
  unless missing.isEmpty do
    found := (⟨.reasons, at_⟩, s!"labels {orDash missing}, rules {orDash words}") :: found
  if wantGaps != gotGaps then found := (⟨.gaps, at_⟩, s!"labels {wantGaps}, rules {gotGaps}") :: found
  return { question, labelled := unique == "yes", confirmed := f.confirmed, answers := want.length
           found := found.reverse }

/-- Without the withdrawn observations, the keys are those of the whole case that hold none of them. -/
def keysKept (gone : List Nat) (whole rest : List Finding) : Bool :=
  let keys (fs : List Finding) := fs.flatMap fun f => f.answers.flatMap fun a => a.witnesses.map (·.key)
  keys rest == (keys whole).filter fun k => !k.support.any gone.contains

def Labels.compareCase (l : Labels) (more : List Source) (c : Case) : IO (List Row) := do
  let s ← l.snapshot c more
  let whole ← l.snapshot { c with withdraw := [] } more
  let ps := s.placed
  let gone := (whole.placed.map (·.id)).filter fun i => !ps.any (·.id == i)
  let asked := l.outcomes.filter (·[0]! == c.name)
  let traces := (asked.map fun r => (r[1]!, r[2]!)).eraseDups
  return (← traces.mapM fun (site, env) => do
    let (fs, gaps) ← l.ask s site env
    let rows ← (asked.filter fun r => r[1]! == site && r[2]! == env).mapM (l.compareRow ps fs gaps)
    let (before, _) ← l.ask whole site env
    let kept := if keysKept gone before fs then [] else
      [{ question := "source", labelled := false, confirmed := false, answers := 0
         found := [(⟨.withdrawal, s!"{c.name} {site} {env}"⟩, "a key changed, or a support came or went")] }]
    return rows ++ kept).flatten

/-- The types whose observations the labels hold in full: those of calls, connections, servers and
deployment files. -/
def complete : List String :=
  ["grpc.client-call", "grpc.client-gap", "grpc.raw-call", "grpc.connection", "grpc.connection-gap",
    "grpc.registration", "grpc.registration-gap", "grpc.handler", "grpc.handler-gap", "grpc.stub-method",
    "grpc.stub-gap", "proto.rpc", "proto.rpc-gap", "go.module", "deploy.workload", "deploy.binding",
    "deploy.binding-gap"]

/-- What the plugins read in the files of every case, against `observations.tsv`. The labels also name
some places that support no answer, and no plugin has to read those: generated code but for the wire name, and
a method that only shares a name with an operation. -/
def Labels.compareReading (l : Labels) : IO (List (Difference × String)) := do
  let ps := (scan (← l.files (l.cases.flatMap (·.layers)).eraseDups) []).placed
  let ids := l.occurrences.map (·.id)
  let missed := l.occurrences.filter fun o =>
    o.type != "unrelated" && (o.role != "generated" || o.type == "wire") && !ps.any o.reads
  let extra := (ps.filter fun p => complete.contains p.obs.type).flatMap fun p =>
    (l.idsOf p).filter (!ids.contains ·)
  return missed.map (fun o => (⟨.reading, o.id⟩, s!"no plugin reads this {o.type} of {o.repo}/{o.path}")) ++
    extra.map fun e => (⟨.reading, e⟩, "no label")

end TraceLabels
