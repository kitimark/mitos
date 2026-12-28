module

public import Mitos.Core.Query.SchemaExamples
public import RunTest.Suite.Readers

/-!
The answers of `mitos providers`, `consumers`, `explain`, `graph` and `trace`, from the bytes of a snapshot to the text
and the JSON, and the arguments of every offline command. Expected names and lines are written by hand.
`RunTest.Suite.Impact` has the answers about Lean imports.
-/

public section

namespace RunTest.Suite.Answer

open MitosRun Mitos Mitos.Query
open RunTest.Suite.Readers (cannedGathered webRepo sdkRepo webText webMarks sdkText sdkMarks goModule keyed plugP item left
  srcOf)

/-! ## A scan that looked for everything the rules read -/

def simple (name kind : String) (scope : Scope := .runtime) : ObsType :=
  { name, scope, site := "key", shapes := [keyed kind "key" ["key"]] }

def types : List ObsType :=
  goModule ++ [simple "go.import" "go-package", simple "go.env-read" "env", simple "gha.uses" "gha-uses" .build,
    { name := "go.replace", scope := .runtime, site := "key", shapes := [{ fields := ["key"] }] },
    { name := "bad", scope := .runtime, site := "key", shapes := [{ fields := ["key"] }], gap := true }]

def scan (is : List Item) : Gathered := { cannedGathered with plugins := [{ plugP with types }], items := is }

/-- A file whose whole text is one key, with one mark over it for each type. -/
def named (repo : Repo) (path key : String) (ts : List String) : Item :=
  item (srcOf repo path key (repo.name ++ path)) (.read (ts.map fun t => ⟨t, [("key", ⟨0, key.utf8ByteSize⟩)]⟩))

def web : Item := item (srcOf webRepo "go.mod" webText "w0") (.read webMarks)
def sdk : Item := item (srcOf sdkRepo "go.mod" sdkText "w1") (.read sdkMarks)
def also : Repo := { sdkRepo with name := "also", url := "https://example.com/also" }

def base : Gathered := scan [web, sdk]

/-- `web` requires and imports the key of `sdk`, and `also` declares the same key. -/
def rival : Gathered :=
  let g := scan [web, sdk, named webRepo "a.go" "example.com/sdk" ["go.import"],
    named webRepo "b.go" "PORT" ["go.env-read"], item { srcOf sdkRepo "go.mod" sdkText "w2" with repo := also } (.read sdkMarks)]
  { g with repos := g.repos ++ [⟨also.name, also.url, also.commit, also.licence, 0, [], []⟩] }

def respond (g : Gathered) (q : Query) (scopes : List Scope := allScopes) : Response :=
  MitosRun.Answer.answer ((encode g.snapshot).getD .empty) q scopes

def text (r : Response) : String :=
  match r with
  | .result r => "\n".intercalate (MitosRun.Answer.lines r)
  | .error e => s!"error {e.code.code}: {e.message}"

def spoken (g : Gathered) (q : Query) (scopes : List Scope := allScopes) : String := text (respond g q scopes)

def code (r : Response) : Option (String × Nat) :=
  match r with
  | .result _ => none
  | .error e => some (e.code.code, r.exit)

def sdkKey : Query := .consumers none "example.com/sdk"

def answers : List (String × Bool) :=
  let all := spoken rival sdkKey
  let why := spoken rival (.explain "web" "sdk")
  let count (s sub : String) : Nat := (s.splitOn sub).length - 1
  [("consumers: the edge has both sides, their positions, the status, the scope and the assumptions",
      let s := spoken base sdkKey
      ["Consumers (1): web", "web -> sdk | direct, confirmed, scope runtime, rule go.require",
        s!"  requires P [go-module] example.com/sdk at web@{webRepo.commit}:go.mod bytes 31+15",
        s!"  provides P [go-module] example.com/sdk at sdk@{sdkRepo.commit}:go.mod bytes 7+15", "  assumptions P",
        "not verified", "A replace line in go.mod is not applied"].all (fun x => s.contains x) && !s.contains "Incomplete" &&
        !s.contains "Conflict"),
    ("consumers: two declarations of one key conflict, both show and neither is confirmed",
      count all "Conflict: 2 declarations fit" == 2 && count all "web -> also | direct, inferred" == 2 &&
        count all "web -> sdk | direct, inferred" == 2 && all.contains "Consumers (1): web"),
    ("consumers: a kind limits the key to that kind",
      let s := spoken rival (.consumers (some "go-package") "example.com/sdk")
      s.contains "No declaration in this snapshot." && !s.contains "web ->" &&
        !(spoken rival (.consumers (some "go-module") "example.com/sdk")).contains "No declaration"),
    ("consumers: a key is literal, and one that nothing has is an answer without a consumer",
      let s := spoken base (.consumers none "example.com/s")
      s.contains "No declaration in this snapshot." && s.contains "No consumer in this snapshot." &&
        (code (respond base (.consumers none "example.com/s"))).isNone),
    ("consumers: a declaration that nothing refers to is no missing declaration",
      let s := spoken base (.consumers none "example.com/web")
      s.contains "  declares P [go-module] example.com/web" && s.contains "No consumer in this snapshot."),
    ("consumers: without sdk, its requirement is unresolved and says what was missing",
      (spoken (scan [web]) sdkKey).contains
        s!"Unresolved P [go-module] example.com/sdk at web@{webRepo.commit}:go.mod bytes 31+15 | go.require found no go.module"),
    ("explain: only the pair that was asked, and what the consumer has without a provider is counted",
      why.contains "web -> sdk" && !why.contains "sdk -> web" &&
        why.contains "References of web without a provider, not listed: 1. mitos graph lists them." &&
        !(spoken rival (.explain "sdk" "web")).contains " | direct"),
    ("a scope limits the references and not the declarations",
      let s := spoken base sdkKey [.build]
      s.contains "Scopes build" && s.contains "  declares " && s.contains "No consumer"),
    ("providers: each repository with a declaration, used or not",
      let s := spoken base .providers
      s.contains "Provider sdk | consumers (1): web" && s.contains "Provider web | consumers (0): " &&
        s.contains "web -> sdk"),
    ("graph: every reference, answered or not",
      let s := spoken rival .graph
      count s "web -> sdk" == 2 && s.contains "Unresolved P [env] PORT"),
    ("an unread file, a refused one and a path that is no text each show as incomplete coverage",
      [scan [web, sdk, left none "a\tb" (.skipped .unaskable none)], scan [web, sdk, item (srcOf sdkRepo "x" "x" "w3") (.failed "timeout")],
        scan [web, sdk, named sdkRepo "x" "x" ["bad"]], { base with repos := base.repos.map ({ · with unnamed := 1 }) }].all fun g =>
          (spoken g (.consumers none "k")).contains "Incomplete coverage. --json lists each gap."),
    ("a file that the policy leaves out is counted and is no gap",
      let s := spoken (scan [web, sdk, left (some "P") "vendor/go.mod" (.excluded .vendored)]) .graph
      s.contains "excluded by policy 1" && !s.contains "Incomplete"),
    ("what no rule reads is counted by type for a scan and a verification",
      (view (scan [web, sdk, named sdkRepo "x" "x" ["go.replace"]]).snapshot).outside == some "Outside the rules: go.replace 1" &&
        (view base.snapshot).outside.isNone)]

/-! ## The JSON -/

def queries : List Query := [.providers, .graph, sdkKey, .consumers (some "env") "PORT", .explain "web" "sdk", .consumers none ""]

def documents : List (String × Bool) :=
  [("each answer and each error has one document, on one line, that reads back as the same response",
      ([base, rival, scan [web]].flatMap fun g => queries.map (respond g)).all fun r =>
        match Impl.Query.print r with
        | some b => Impl.Query.parse b == some r && b.toList.count 10 == 1 && b.toList.getLast? == some 10
        | none => false),
    ("the document names the snapshot by the digest of its bytes",
      match encode base.snapshot, respond base .graph with
      | some b, .result r => r.request.snapshot == "sha256:" ++ Sha256.hex b
      | _, _ => false),
    ("the text of each example of the schema shows its repositories, conflicts and gaps",
      Query.Examples.files.all fun (name, r) =>
        let s := text r
        match name with
        | "consumers" => s.contains "Conflict: 2 declarations fit"
        | "consumers-gaps" => s.contains "Incomplete coverage"
        | "graph-through" => s.contains " | bound, " && s.contains "  via "
        | "impact" => s.contains "app: 2 modules to inspect, 1 confirmed" && s.contains "1 import that is not settled"
        | "trace" => ["Operation: confirmed", "Configured target: conflict, 2 compete", "  north, configured for production",
            "  west, configured for production", "    not confirmed by trace.destination (production) from #1 #9, assuming",
            "Source of the configured target: one found, not confirmed",
            "  Open: it rests on \"Configured target\", which is not settled."].all (fun x => s.contains x)
        | "trace-two-registrations" => s.contains "Servers that register it: 2 found, and each can serve it"
        | "trace-gap" | "trace-skipped-file" => s.contains "Incomplete coverage" && s.contains "of the scan can hide"
        | "trace-open-item" => s.contains "another answer can be missing, since no "
        | "trace-no-environment" => s.contains "no environment was given with --env. The scan names production"
        | "trace-unknown-environment" => s.contains "the scan does not name this environment. It names production"
        | "trace-no-call" => s.contains "covers this byte, and it finds no generated gRPC client among the imports of this file." &&
            s.contains "1 gap of the scan can hide a call there." && !s.contains "may be"
        | "trace-unread-call" => s.contains "covers this byte, but there may be one that it can't read." &&
            s.contains "\n    s.S: Check, Watch"
        | "trace-excluded-file" => s.contains "The scan read no such file." && s.contains "vendored code"
        | "trace-overlap" => s.contains "2 calls cover this byte."
        | "path-too-many" => s.contains "more than 1000 routes of at most 9 steps"
        | _ => true)]

/-! ## Errors -/

def errors : List (String × Bool) :=
  let of (b : String) := code (MitosRun.Answer.answer b.toUTF8 .graph allScopes)
  [("an empty key and a request without a scope are invalid",
      [respond base (.consumers none ""), respond base (.explain "web" ""), respond base .graph []].all
        (code · == some ("invalid_request", 2))),
    ("a file that is no snapshot is malformed, and one of another version says so",
      ["", "{}", "null\n"].all (of · == some ("malformed_snapshot", 2)) &&
        ["{\"facts\":[],\"version\":4}\n", "{\"version\":7,\"rules\":2}\n", "{\"version\":6,\"rules\":1,}"].all
          (of · == some ("unsupported_snapshot_version", 2))),
    ("a scan that did not look for a type that the rules read is refused, with the type",
      Respond.Go.view.needs.all fun t =>
        let g := { base with plugins := [{ plugP with types := types.filter (·.name != t) }], items := [] }
        text (respond g .graph) == s!"error incomplete_scan: No extractor of the scan looks for {t}." &&
          code (respond g .graph) == some ("incomplete_scan", 2))]

/-! ## A trace -/

/-- A file whose text is the fields of its marks, one after the other. -/
def marked (repo : Repo) (path : String) (role : Role) (ms : List (String × List (String × String))) : Item :=
  let (text, marks) := ms.foldl (init := ("", ([] : List Run.Mark))) fun (text, marks) (type, fields) =>
    let (text, spans) := fields.foldl (init := (text, [])) fun (text, spans) (n, v) =>
      (text ++ v ++ "\n", spans ++ [(n, ⟨text.utf8ByteSize, v.utf8ByteSize⟩)])
    (text, marks ++ [⟨type, spans⟩])
  item { srcOf repo path text (repo.name ++ path) with role } (.read marks)

/-- The marks of a call in `web` to a method that the generated code of `sdk` holds. -/
def client := [("go.import", [("package", "example.com/sdk/pb")]),
  ("grpc.client-call", [("package", "pb"), ("constructor", "NewStatusClient"), ("method", "Check")])]
def required := [("go.module", [("module", "example.com/web")]),
  ("go.requirement", [("module", "example.com/sdk"), ("version", "v1.2.0")])]
def provided := [("go.module", [("module", "example.com/sdk")])]
def generated := [("grpc.stub-method", [("package", "pb"), ("constructor", "NewStatusClient"),
  ("client", "statusClient"), ("method", "Check"), ("operation", "/s.v1.Status/Check")])]

/-- A scan that looks for `lacking` types less than a trace needs, with what was read of `sdk`. -/
def traced (releases : List Snapshot.Release) (lacking : List String := []) : Gathered :=
  let shapes := client ++ required ++ generated
  let types := (Respond.Trace.view.needs.filter (!lacking.contains ·)).map fun name =>
    (goModule.find? (·.name == name)).getD <|
    let fields := ((shapes.lookup name).getD [("x", "")]).map (·.1)
    ({ name, scope := .runtime, site := fields.headD "", shapes := [{ fields }] } : ObsType)
  { repos := [⟨webRepo.name, webRepo.url, webRepo.commit, webRepo.licence, 0, [], []⟩,
      ⟨sdkRepo.name, sdkRepo.url, sdkRepo.commit, sdkRepo.licence, 0, releases, []⟩]
    plugins := [{ plugP with types }]
    items := if lacking.isEmpty then
        [marked webRepo "go.mod" .source required, marked webRepo "main.go" .source client,
          marked sdkRepo "go.mod" .source provided, marked sdkRepo "pb/s.pb.go" .generated generated]
      else [] }

/-- The operation of the call and its outcome. The call starts behind the import. -/
def operation (g : Gathered) : Option (List Rules.Value × Query.Outcome) :=
  match respond g (.trace webRepo.name "main.go" "example.com/sdk/pb\n".utf8ByteSize none) [.runtime] with
  | .result { body := .trace (.site _ fs), .. } =>
    (fs.find? (·.topic == .operation)).map fun f => (f.answers.map (·.value), f.outcome)
  | _ => none

/-- The trace of the call as text. -/
def told (g : Gathered) (all : Bool := false) : String :=
  match respond g (.trace webRepo.name "main.go" "example.com/sdk/pb\n".utf8ByteSize none) [.runtime] with
  | .result r => "\n".intercalate (MitosRun.Answer.lines r all)
  | .error e => e.message

/-- The last lines of a trace of byte 0 of `path`, and its clients. The extractors read an import and no call in the
three files that get their client from another function, a field and a parameter. -/
def unread (path : String) : Option (String × List (List Nat)) :=
  let g := traced [⟨"go.mod", "v1.2.0"⟩]
  let uses (path pkg : String) := marked webRepo path .source [("go.import", [("package", pkg)])]
  let g := { g with items := g.items ++ [uses "another.go" "example.com/sdk/pb", uses "field.go" "example.com/sdk/pb",
    uses "parameter.go" "example.com/sdk/pb", uses "plain.go" "context", uses "alone/main.go" "example.com/sdk/pb",
    marked webRepo "alone/go.mod" .source [("go.module", [("module", "example.com/alone")])]] }
  match respond g (.trace webRepo.name path 0 none) [.runtime] with
  | .result r => match r.body with
    | .trace (.noSite _ _ cs) =>
      some ("\n".intercalate ((MitosRun.Answer.lines r false).dropWhile (!·.startsWith "No gRPC call")), cs)
    | _ => none
  | .error _ => none

def traces : List (String × Bool) :=
  [("the text of a trace gives the answer, each observation of its support and the commits",
      let s := told (traced [⟨"go.mod", "v1.2.0"⟩])
      ["This is the call of Check on a client of pb.NewStatusClient at web/main.go bytes ", "Operation: ",
        "  /s.v1.Status/Check", " by trace.operation from #", " import of example.com/sdk/pb at web/main.go bytes 0+18",
        " requirement of example.com/sdk v1.2.0 at web/go.mod bytes ", " module example.com/sdk at sdk/go.mod bytes 0+15",
        " generated client method for /s.v1.Status/Check at sdk/pb/s.pb.go bytes ",
        s!"Commits | sdk {sdkRepo.commit}, web {webRepo.commit}"].all fun x => s.contains x),
    ("without a reviewed release, the text names the requirement that needs one",
      (told (traced [])).contains
        "no repository of the scan is known to be the release in the requirement of example.com/sdk v1.2.0 at web/go.mod bytes "),
    ("the short text counts the places that --all shows",
      let g := traced []
      let many := { g with items := g.items ++ [marked webRepo "a/main.go" .source
        ((List.range 5).map (fun i => ("go.import", [("package", s!"example.org/p{i}")])) ++ client)] }
      let ask (all : Bool) := match respond many (.trace webRepo.name "a/main.go" 95 none) [.runtime] with
        | .result r => "\n".intercalate (MitosRun.Answer.lines r all)
        | .error e => e.message
      (ask false).contains " more, with --all" && !(ask true).contains "with --all" && (ask true).contains "example.org/p4"),
    ("a trace goes from a call to the generated code of the release that its module requires",
      operation (traced [⟨"go.mod", "v1.2.0"⟩]) == some ([.operation "/s.v1.Status/Check"], .one)),
    ("a trace stops at the border of the repository with no release, another one, or one of another go.mod",
      [[], [⟨"go.mod", "v1.3.0"⟩], [⟨"v2/go.mod", "v1.2.0"⟩]].all fun rs =>
        operation (traced rs) == some ([], .unresolved)),
    ("where no call is read, a file that imports a generated client says that one may stand there, and names its methods",
      ["another.go", "field.go", "parameter.go"].all fun path => (unread path).any fun (s, clients) =>
        clients.length == 1 && s.contains "covers this byte, but there may be one that it can't read." &&
          s.contains "\n    s.v1.Status: Check"),
    ("a file that imports no generated client, and one whose go.mod has no line for it, have the plain answer",
      ["plain.go", "alone/main.go"].all fun path => unread path ==
        some ("No gRPC call that Mitos reads covers this byte, and it finds no generated gRPC client among the imports of this file.", [])),
    ("a scan that lacks a type of the trace is refused for a trace, with the type",
      Respond.Trace.view.needs.all fun t =>
        text (respond (traced [] [t]) (.trace "web" "main.go" 0 none) [.runtime]) ==
          s!"error incomplete_scan: No extractor of the scan looks for {t}."),
    ("what a trace reads is not counted as outside the rules, but for a replace, which dependencies ignore",
      let replaced := marked sdkRepo "x/go.mod" .source [("go.replace", [("x", "example.com/web")])]
      let g := traced []
      (view g.snapshot).outside.isNone &&
        (view { g with items := g.items ++ [replaced] }.snapshot).outside == some "Outside the rules: go.replace 1"),
    ("a scan that lacks the types of a trace still answers about dependencies",
      code (respond base (.trace "web" "main.go" 0 none) [.runtime]) == some ("incomplete_scan", 2) &&
        code (respond base .graph) == none)]

/-! ## Arguments -/

def shows (args : List String) (json : Bool) (q : Arguments.Question) : Bool :=
  match Arguments.plan args with
  | .show f j a => f == "f" && j == json && a == q
  | _ => false

/-- Refused, with `why` in the message, and as JSON when that was asked. -/
def refuses (args : List String) (why : String) : Bool :=
  [false, true].all fun json => match Arguments.plan (if json then args ++ ["--json"] else args) with
    | .refuse j w => j == json && w.contains why
    | _ => false

def arguments : List (String × Bool) :=
  let f := ["--snapshot", "f"]
  [("each query is the one that was typed",
      shows (["providers"] ++ f) false (.query .providers allScopes false) && shows (["graph", "--json"] ++ f) true (.query .graph allScopes false) &&
        shows (["consumers", "k"] ++ f) false (.query (.consumers none "k") allScopes false) &&
        shows (["consumers", "--kind", "env", "--json"] ++ f ++ ["k"]) true (.query (.consumers (some "env") "k") allScopes false) &&
        shows (["explain", "a", "b"] ++ f) false (.query (.explain "a" "b") allScopes false) &&
        shows ["graph", "--snapshot=f"] false (.query .graph allScopes false) && shows (["imports"] ++ f) false .imports),
    ("--scope takes scopes in any order and gives them in one",
      shows (["graph", "--scope", "build,runtime"] ++ f) false (.query .graph [.runtime, .build] false) &&
        ["", "prod", "runtime,", "Runtime"].all fun s => refuses (["graph", s!"--scope={s}"] ++ f) "--scope takes"),
    ("the old forms and unknown commands are refused, and the message has the new form",
      ["providers", "imports", "graph"].all (refuses [·, "f"] "--snapshot <file>") &&
        refuses ["consumers", "k", "--report", "f"] "--snapshot <file>" && refuses ["nope"] "There is no command nope. See mitos --help." &&
        refuses [] "mitos --help"),
    ("a missing, empty or repeated file, a flag without a value and a wrong number of arguments are refused",
      [["graph"], ["graph", "--snapshot="], ["graph"] ++ f ++ f, ["graph", "--snapshot", "--scope"], ["consumers"] ++ f,
        ["consumers", "a", "b"] ++ f, ["explain", "a"] ++ f, ["graph", "--kind", "env"] ++ f].all (refuses · "mitos ")),
    ("imports has no JSON yet, and says so in JSON",
      match Arguments.plan (["imports"] ++ f ++ ["--json"]) with
      | .refuse true w => w.contains "--json"
      | _ => false),
    ("impact and path are the queries that were typed, and their scopes are every scope",
      shows (["impact", "a/b/c", "--json"] ++ f) true (.query (.impact (.file ⟨"a", "b/c"⟩) none) allScopes false) &&
        shows (["impact", "a", "--context", "x", "--all"] ++ f) false (.query (.impact (.repository "a") (some "x")) allScopes true) &&
        shows (["path", "a/b", "c/d", "--json"] ++ f) true (.query (.path ⟨"a", "b"⟩ ⟨"c", "d"⟩ none none) allScopes false)),
    ("trace is the call that was typed, in the scope of production, and every part of its place is needed",
      let at' := ["trace", "--repo", "a", "--path", "b/c.go", "--byte", "42"]
      shows (at' ++ f) false (.query (.trace "a" "b/c.go" 42 none) [.runtime] false) &&
        shows (at' ++ ["--env", "production", "--all", "--json"] ++ f) true
          (.query (.trace "a" "b/c.go" 42 (some "production")) [.runtime] true) &&
        [["--byte", "x"], ["--byte=-1"], ["--scope", "test"], ["d"]].all (fun more =>
          refuses (["trace", "--repo", "a", "--path", "b/c.go"] ++ more ++ f) "mitos trace --help") &&
        [at'.eraseIdx 1 |>.eraseIdx 1, at'.take 5, ["trace"]].all (refuses · "mitos trace --help") &&
        refuses (["trace"] ++ f) "--repo, --path and --byte"),
    ("--help prints the arguments of a command",
      match Arguments.plan ["consumers", "--help"], Arguments.plan ["--help"] with
      | .help a, .help b => a.contains "--kind" && b.contains "scan" && b.contains "verify"
      | _, _ => false)]

def checks : IO (List (String × Bool)) := return answers ++ documents ++ errors ++ traces ++ arguments

end RunTest.Suite.Answer
