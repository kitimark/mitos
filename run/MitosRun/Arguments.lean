module

public import Cli.Basic
public import MitosRun.AnswerText
public import MitosRun.ImpactText

@[expose] public section

/-!
The arguments of the offline commands. The pinned Cli package splits them by the table `mitos` below and prints
the help. `ask` turns what it split into a question, and every error, code and exit status stays here and
in `Mitos.Query`.
-/

namespace MitosRun.Arguments

open Mitos Mitos.Query

/-! ## The commands -/

def nothing (_ : Cli.Parsed) : IO UInt32 := pure 0

open Cli in
def providersCmd : Cli.Cmd := `[Cli|
  providers VIA nothing;
  "Each declaration with its consumers, those without one included."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    scope : String; "The scopes of the references that count, such as runtime,build. All of them without it."
    json; "One JSON document on standard output."
]

open Cli in
def consumersCmd : Cli.Cmd := `[Cli|
  consumers VIA nothing;
  "The repositories that refer to a key, such as google.golang.org/grpc."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    kind : String; "The kind of the key, such as go-module. Every kind without it."
    scope : String; "The scopes of the references that count, such as runtime,build. All of them without it."
    json; "One JSON document on standard output."

  ARGS:
    key : String; "The exact key."
]

open Cli in
def explainCmd : Cli.Cmd := `[Cli|
  explain VIA nothing;
  "Why one repository depends on another."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    scope : String; "The scopes of the references that count, such as runtime,build. All of them without it."
    json; "One JSON document on standard output."

  ARGS:
    consumer : String; "The name of the repository that depends."
    provider : String; "The name of the repository that it depends on."
]

open Cli in
def graphCmd : Cli.Cmd := `[Cli|
  graph VIA nothing;
  "The whole dependency view: every reference, answered or not, and every edge."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    scope : String; "The scopes of the references that count, such as runtime,build. All of them without it."
    json; "One JSON document on standard output."
]

open Cli in
def traceCmd : Cli.Cmd := `[Cli|
  trace VIA nothing;
  "Where a Go gRPC call goes: its operation, the servers that register it, and the target that one environment configures."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    repo : String; "The name of the repository that holds the call."
    path : String; "The file of the call, from the root of its repository."
    byte : Nat; "A byte of the call, counted from 0. grep -bo prints it."
    env : String; "The environment, such as production. Without it, the target stays open."
    all; "Show each place that the short text counts."
    json; "One JSON document on standard output, which always holds all of them."
]

open Cli in
def importsCmd : Cli.Cmd := `[Cli|
  imports VIA nothing;
  "Each Lean import, as the build contexts of the scan answer it."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
]

open Cli in
def impactCmd : Cli.Cmd := `[Cli|
  impact VIA nothing;
  "The Lean files, or repositories, that a change can reach."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    context : String; "One build context. Without it, each that holds the file answers."
    all; "Show each import, gap and file that the short text counts."
    json; "One JSON document on standard output, which always holds all of them."

  ARGS:
    subject : String; "A file as repository/path, or a repository."
]

open Cli in
def pathCmd : Cli.Cmd := `[Cli|
  path VIA nothing;
  "The routes of Lean imports from one file to another."

  FLAGS:
    snapshot : String; "The file that mitos scan wrote."
    context : String; "One build context. Without it, each that holds both files answers."
    steps : Nat; "Every route of at most so many imports. Without it, the shortest."
    all; "Show each import, gap and file that the short text counts."
    json; "One JSON document on standard output, which always holds all of them."

  ARGS:
    start : String; "The file that imports, as repository/path."
    finish : String; "The file that it reaches, as repository/path."
]

open Cli in
def scanCmd : Cli.Cmd := `[Cli|
  scan VIA nothing;
  "Scan pinned repositories and save what the plugins find: mitos scan --repos <tsv> --out <dir>. run/README.md has every flag."
]

open Cli in
def verifyCmd : Cli.Cmd := `[Cli|
  verify VIA nothing;
  "Check a snapshot against Git and the plugins: mitos verify <snapshot.jsonl> --repos <tsv>. run/README.md has every flag."
]

open Cli in
def mitos : Cli.Cmd := `[Cli|
  mitos VIA nothing;
  "Who depends on this repository?"

  SUBCOMMANDS:
    scanCmd;
    verifyCmd;
    providersCmd;
    consumersCmd;
    explainCmd;
    graphCmd;
    traceCmd;
    importsCmd;
    impactCmd;
    pathCmd
]

/-! ## The question -/

/-- What was typed: the command, its arguments in order and its flags, each once. -/
structure Typed where
  command : String
  args    : List String
  flags   : List (String × String)
  deriving Repr

def Typed.of (c : Cli.Cmd) (p : Cli.Parsed) : Typed :=
  ⟨c.meta.name, p.positionalArgs.toList.map (·.value), p.flags.toList.map fun f => (f.flag.longName, f.value)⟩

inductive Question where
  /-- A query with one answer for text and JSON. `all` is for the text. -/
  | query (q : Query) (scopes : List Scope) (all : Bool)
  | imports
  deriving DecidableEq

/-- The scopes in the order that a request has them, or `none` when a name is no scope. -/
def scopes (s : String) : Option (List Scope) :=
  let names := s.splitOn ","
  if names.all fun n => allScopes.any (Answer.scopeText · == n) then
    some (allScopes.filter fun x => names.contains (Answer.scopeText x))
  else none

/-- **The scopes are those named**, in the one order that a request allows. -/
theorem scopes_eq_some {s : String} {l : List Scope} (h : scopes s = some l) :
    l.Sublist allScopes ∧ (∀ x, x ∈ l ↔ Answer.scopeText x ∈ s.splitOn ",") ∧
      ∀ n ∈ s.splitOn ",", ∃ x ∈ l, Answer.scopeText x = n := by
  have all (x : Scope) : x ∈ allScopes := by cases x <;> simp [allScopes]
  simp only [scopes, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  split at h
  next hn =>
    cases h
    refine ⟨List.filter_sublist, fun x => by simp [all], fun n hm => ?_⟩
    obtain ⟨x, -, rfl⟩ := hn n hm
    exact ⟨x, by simp [all, hm], rfl⟩
  · cases h

/-- The scopes that count: every scope unless `--scope` names some, and for a trace what production runs. -/
def Typed.scopes (t : Typed) : Option (List Scope) :=
  match t.flags.lookup "scope" with
  | none => some (if t.command == "trace" then [.runtime] else allScopes)
  | some s => Arguments.scopes s

/-- The question for the scopes `ss`, without the file. -/
def Typed.question (t : Typed) (ss : List Scope) : Except String Question :=
  let all := (t.flags.lookup "all").isSome
  let context := t.flags.lookup "context"
  match t.command, t.args with
  | "providers", [] => .ok (.query .providers ss false)
  | "graph", [] => .ok (.query .graph ss false)
  | "consumers", [key] => .ok (.query (.consumers (t.flags.lookup "kind") key) ss false)
  | "explain", [consumer, provider] => .ok (.query (.explain consumer provider) ss false)
  | "trace", [] => match t.flags.lookup "repo", t.flags.lookup "path", (t.flags.lookup "byte").bind (·.toNat?) with
    | some r, some p, some b => .ok (.query (.trace r p b (t.flags.lookup "env")) ss all)
    | _, _, _ => .error "trace takes the place of a call as --repo, --path and --byte."
  | "imports", [] => .ok .imports
  | "impact", [x] => match Impact.subject x with
    | some x => .ok (.query (.impact x context) ss all)
    | none => .error s!"{x} is neither repository/path nor a repository."
  | "path", [a, b] => match Impact.fileArg a, Impact.fileArg b with
    | some x, some y => .ok (.query (.path x y ((t.flags.lookup "steps").bind (·.toNat?)) context) ss all)
    | _, _ => .error "path takes two files, each as repository/path."
  | _, _ => .error "There is no such command."

def ask (t : Typed) : Except String Question :=
  match t.scopes with
  | some ss => t.question ss
  | none => .error "--scope takes runtime, dev, test and build, with commas between."

/-- **A query is the one that was typed**: the command gives its kind, and nothing typed is dropped. -/
theorem ask_query {t : Typed} {q : Query} {ss : List Scope} {all : Bool}
    (h : ask t = .ok (.query q ss all)) :
    t.scopes = some ss ∧
    match q with
    | .providers => t.command = "providers" ∧ t.args = []
    | .graph => t.command = "graph" ∧ t.args = []
    | .consumers kind key => t.command = "consumers" ∧ t.args = [key] ∧ t.flags.lookup "kind" = kind
    | .explain c p => t.command = "explain" ∧ t.args = [c, p]
    | .impact x c => t.command = "impact" ∧ t.args.map Impact.subject = [some x] ∧
        t.flags.lookup "context" = c ∧ all = (t.flags.lookup "all").isSome
    | .path a b n c => t.command = "path" ∧ t.args.map Impact.fileArg = [some a, some b] ∧
        (t.flags.lookup "steps").bind (·.toNat?) = n ∧ t.flags.lookup "context" = c ∧
        all = (t.flags.lookup "all").isSome
    | .trace r p b env => t.command = "trace" ∧ t.args = [] ∧ t.flags.lookup "repo" = some r ∧
        t.flags.lookup "path" = some p ∧ (t.flags.lookup "byte").bind (·.toNat?) = some b ∧
        t.flags.lookup "env" = env ∧ all = (t.flags.lookup "all").isSome := by
  unfold ask at h
  split at h
  next ss' hs =>
    unfold Typed.question at h
    dsimp only at h
    split at h
    all_goals try split at h
    all_goals cases h
    all_goals exact ⟨hs, by simp [*]⟩
  · cases h

/-! ## The whole command line -/

/-- What to do. `json` asks for one JSON document, also for an error. -/
inductive Plan where
  | help (text : String)
  | show (file : String) (json : Bool) (q : Question)
  | refuse (json : Bool) (why : String)

def hint (command : String) : String :=
  s!" Every query takes its file as --snapshot <file>. See mitos {command} --help."

def plan (args : List String) : Plan :=
  let json := args.contains "--json"
  match mitos.process args with
  | .error (c, why) =>
    if c.meta.name == "mitos" then
      let why := match args.head? with
        | some x => if x.startsWith "-" then why else s!"There is no command {x}."
        | none => why
      .refuse json s!"{why} See mitos --help."
    else .refuse json (why ++ hint c.meta.name)
  | .ok (c, p) =>
    let t := Typed.of c p
    let refuse (why : String) := Plan.refuse json (why ++ hint t.command)
    if p.hasFlag "help" then .help c.help
    else if t.command == "mitos" then .refuse json "No command was given. See mitos --help."
    else if t.flags.any fun f => f.2.startsWith "--" then refuse "A flag has no value."
    else match t.flags.lookup "snapshot", ask t with
      | none, _ | some "", _ => refuse "No snapshot was given."
      | _, .error why => refuse why
      | some file, .ok q => .show file (p.hasFlag "json") q

end MitosRun.Arguments
