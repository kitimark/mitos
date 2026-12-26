module

public import MitosRun.ImpactText
public import MitosRun.Saved

@[expose] public section

/-!
The words of `mitos trace`. Like the other texts they read the result alone, so they decide no answer and no
status. The answers of a trace share most of their evidence, so a support is the list of its observations, `#` with the
id that the JSON has too, and each observation has one line below the answers. A question can stop at hundreds of places, one
for each import that was tried. The short text shows a few of a kind and counts the rest, and `--all` shows them.
-/

namespace MitosRun.Trace

open Mitos Mitos.Query
open MitosRun.Impact (ById count)

/-- What an observation says, from its own fields. A type without words of its own shows its texts. -/
def said (p : Run.Placed) : String :=
  let f (n : String) : String := ((p.obs.field? n).map (·.text)).getD "?"
  let of (n : String) : String := match p.obs.field? n with | some x => x.text ++ "." | none => ""
  match p.obs.type with
  | "grpc.client-call" => s!"call of {f "method"} on a client of {of "package"}{f "constructor"}"
  | "grpc.raw-call" => s!"call by {f "call"}, which names its method in a string"
  | "grpc.connection" => s!"connection by {f "dial"} to the address in {f "key"}"
  | "grpc.stub-method" => s!"generated client method for {f "operation"}"
  | "grpc.stub-service" => s!"generated service {f "service"}"
  | "grpc.registration" => s!"registration by {of "package"}{f "register"}"
  | "grpc.handler" => s!"handler {of "package"}{f "type"} given to {f "register"}"
  | "go.import" => s!"import of {f "package"}"
  | "go.module" => s!"module {f "module"}"
  | "go.requirement" => s!"requirement of {f "module"} {f "version"}"
  | "go.replace" => s!"replacement of {f "module"} by {f "target"}"
  | "go.main" => "main package"
  | "go.method" => s!"method {f "type"}.{f "method"}"
  | "proto.rpc" => s!"declaration of {of "package"}{f "service"}/{f "method"}"
  | "deploy.workload" => s!"workload {f "workload"} of {f "environment"}, which runs {f "program"}"
  | "deploy.binding" => s!"setting {f "key"} to {f "service"} for {f "workload"} in {f "environment"}"
  | t => s!"{t} {", ".intercalate (p.obs.fields.map (·.text))}"

def shown (e : ById) (i : Nat) : String :=
  match e[i]? with
  | some p => s!"{said p} at {p.repo}/{p.path} bytes {p.site.start}+{p.site.len}"
  | none => s!"observation {i}"

/-- What the rules looked for, by its type. -/
def sought : String → String
  | "grpc.client-call" => "call"
  | "grpc.connection" => "connection to an address from an environment variable"
  | "grpc.stub-method" => "generated client method"
  | "grpc.stub-service" => "generated service"
  | "grpc.registration" => "registration"
  | "grpc.handler" => "handler"
  | "go.import" => "import"
  | "go.module" => "module"
  | "go.requirement" => "requirement"
  | "go.replace" => "replacement"
  | "go.main" => "main package"
  | "go.method" => "method"
  | "proto.rpc" => "declaration"
  | "deploy.workload" => "workload"
  | "deploy.binding" => "setting in a deployment file"
  | t => t

def wanted (ts : List String) : String :=
  match ts.reverse with
  | [] => "observation"
  | [t] => sought t
  | t :: more => s!"{", ".intercalate (more.reverse.map sought)} or {sought t}"

/-- What each question asks. A deployment file configures a target. It does not show that a call was made. -/
def topicText : Topic → String
  | .dependency => "Dependency"
  | .operation => "Operation"
  | .contract => "Declared in a .proto file"
  | .registrations => "Servers that register it"
  | .definitions => "Methods that handle it"
  | .destination => "Configured target"
  | .source => "Source of the configured target"

def valueText (e : ById) : Rules.Value → String
  | .occurrence i => shown e i
  | .operation n => n
  | .registration i g => shown e i ++ (g.map (s!", in the program {·}")).getD ""
  | .definition n => n
  | .destination env s => s!"{s}, configured for {env}"
  | .source g d => s!"{d}, in the program {g}"
  | .file r p => s!"{r}/{p}"

/-! ## Answers -/

def statusText : Status → String
  | .confirmed => "confirmed"
  | .inferred => "not confirmed"

def assumeText : Assumption → String
  | .extractor n => n
  | .humanDeclaredOutsideSource i => s!"declared by a person ({i})"
  | .ai i => s!"reported by an AI ({i})"

/-- One support of an answer: its status, its rule, its observations from the call on, and the assumptions. -/
def supportLine (w : Witness) : String :=
  s!"    {statusText w.status} by {w.key.rule}\
    {if w.key.param.isEmpty then "" else s!" ({", ".intercalate w.key.param})"} from \
    {" ".intercalate (w.key.support.map (s!"#{·}"))}, assuming {", ".intercalate (w.assumes.map assumeText)}"

/-- One answer with all of its supports. -/
def answerLines (e : ById) (a : Answer) : List String :=
  s!"  {valueText e a.value}" :: a.witnesses.map supportLine

/-- The observations behind the answers, each once, by their ids. -/
def behind (fs : List Finding) : List Nat :=
  (fs.flatMap fun f => f.answers.flatMap fun a => a.witnesses.flatMap (·.key.support)).dedup.mergeSort

def evidenceLine (e : ById) (i : Nat) : String := s!"  #{i} {shown e i}"

/-- The commit of each repository in the evidence. -/
def commitLine (e : ById) (is : List Nat) : String :=
  s!"Commits | {", ".intercalate (((is.filterMap (e[·]?)).map fun p => s!"{p.repo} {p.rev}").dedup.mergeSort)}"

/-! ## What is open -/

def names (ks : List EnvName) : String := if ks.isEmpty then "none" else ", ".intercalate (ks.map (·.name))

/-- A reason in words: what kind it is, and where it holds when several of a kind can. -/
def reasonText (e : ById) : Reason → String × Option String
  | .noRule => ("no rule takes this call", none)
  | .noEnvironment ks => (s!"no environment was given with --env. The scan names {names ks}", none)
  | .unknownEnvironment ks => (s!"the scan does not name this environment. It names {names ks}", none)
  | .restsOn t o => (s!"it rests on \"{topicText t}\", which is {match o with
      | .unresolved => "not found" | .conflict => "not settled" | _ => "not confirmed"}", none)
  | .unlinked s ts =>
    (s!"another answer can be missing, since no {wanted ts} is linked to", s.getLast?.map (shown e))
  | .stopped _ _ s ts =>
    let last := s.getLast?.bind (e[·]?)
    -- Only a reviewed row says which release a pinned commit is.
    if ts == ["go.module"] && (last.any (·.obs.type == "go.requirement")) then
      ("no repository of the scan is known to be the release in", s.getLast?.map (shown e))
    else (s!"no {wanted ts} found from", s.getLast?.map (shown e))

/-- How many of a kind the short text shows. -/
def few : Nat := 3

/-- The reasons, those of one kind together. Different ways of the rules can stop at one place, which is shown
once. -/
def grouped (e : ById) (all : Bool) (rs : List Reason) : List String :=
  let said := rs.map (reasonText e)
  (said.map (·.1)).dedup.flatMap fun kind =>
    let places := ((said.filter (·.1 == kind)).filterMap (·.2)).dedup
    match places with
    | [] => [s!"  Open: {kind}."]
    | [p] => [s!"  Open: {kind} the {p}"]
    | _ =>
      let some' := if all then places else places.take few
      s!"  Open: {kind} {places.length} places:" :: some'.map (s!"    {·}") ++
        if some'.length < places.length then [s!"    and {places.length - some'.length} more, with --all"] else []

/-- How far a way of the rules came before it stopped. -/
def reach : Reason → Nat
  | .stopped _ _ s _ => s.length
  | _ => 0

/-- A way that stopped says little beside an answer, or when an earlier question has no answer and gives the same places.
Then the short text only counts it. -/
def brief (f : Finding) : Bool :=
  !f.answers.isEmpty || (f.topic != .operation && f.reasons.any (· matches .restsOn _ .unresolved))

/-- The reasons of a question. Of the ways that stopped, those that came furthest are first. -/
def reasonLines (e : ById) (all : Bool) (f : Finding) : List String :=
  let (stops, others) := f.reasons.partition (· matches .stopped ..)
  let stops := stops.mergeSort (reach · ≥ reach ·)
  grouped e all others ++
    if brief f && !all then
      let n := ((stops.map (reasonText e)).dedup).length
      if n == 0 then [] else [s!"  {count n "way" "ways"} of the rules stopped without an answer, listed with --all."]
    else grouped e all stops

def headText (f : Finding) : String :=
  let n := f.answers.length
  match f.outcome with
  | .unresolved => "not found"
  | .one => if f.answers.any (·.witnesses.any (·.status == .confirmed)) then "confirmed" else "one found, not confirmed"
  | .alternatives => s!"{n} found, and each can serve it"
  | .conflict => s!"conflict, {n} compete"

/-- The answers to one question, and what is open about it. -/
def findingLines (e : ById) (all : Bool) (f : Finding) : List String :=
  s!"{topicText f.topic}: {headText f}" :: f.answers.flatMap (answerLines e) ++
    reasonLines e all f ++
    if f.gaps.isEmpty then [] else [s!"  Open: {count f.gaps.length "gap" "gaps"} of the scan can hide an answer."]

/-! ## The whole text -/

def exclusionText : Exclusion → String
  | .vendored => "vendored code"
  | .testdata => "test data"
  | .ignored => "a folder that Go skips"

/-- Why nothing was found at the place. -/
def hiddenLines (gaps : List Nat) (excluded : List Excluded) : List String :=
  (if gaps.isEmpty then [] else [s!"  {count gaps.length "gap" "gaps"} of the scan can hide a call there. --json gives each."]) ++
    excluded.map fun x => s!"  The policy kept {x.extractor} from the file: {exclusionText x.why}"

/-- The service of a generated client method, from its operation `/service/method`, or else the constructor. -/
def serviceOf (p : Run.Placed) : String :=
  let f (n : String) : String := ((p.obs.field? n).map (·.text)).getD "?"
  match (f "operation").splitOn "/" with
  | [_, s, _] => s
  | _ => f "constructor"

def methodOf (p : Run.Placed) : String := ((p.obs.field? "method").map (·.text)).getD "?"

/-- The methods that the clients of a file end at. -/
def clientMethods (e : ById) (cs : List (List Nat)) : List Run.Placed := cs.filterMap fun c => c.getLast?.bind (e[·]?)

def methodsIn (ps : List Run.Placed) (service : String) : List String :=
  ((ps.filter (serviceOf · == service)).map methodOf).dedup.mergeSort

/-- One line for each service, with the names of its methods. -/
def clientLines (ps : List Run.Placed) : List String :=
  (ps.map serviceOf).dedup.mergeSort.map fun s => s!"    {s}: {", ".intercalate (methodsIn ps s)}"

/-- A file that imports a generated client can call it in a form that no extractor reads. Nothing here says that it
does. In the file of another one, no such import was found, which is all that can be said. -/
def unreadLines (e : ById) (gaps : List Nat) (excluded : List Excluded) (clients : List (List Nat)) : List String :=
  if clients.isEmpty then
    "No gRPC call that Mitos reads covers this byte, and it finds no generated gRPC client among the imports of this file." ::
      hiddenLines gaps excluded
  else
    "No gRPC call that Mitos reads covers this byte, but there may be one that it can't read." :: hiddenLines gaps excluded ++
      "  Mitos reads a call only where its client is made and used in one block of a function. It does not follow a client \
        from a parameter, a field or another function." ::
      "  This file imports generated gRPC clients. If the name at this byte is one of their methods, it may be such a call:" ::
      clientLines (clientMethods e clients)

/-- The text of what stands at the position. `e` is the evidence of the result. -/
def lines (e : ById) (all : Bool) : Query.Trace → List String
  | .noFile gaps excluded => "The scan read no such file." :: hiddenLines gaps excluded
  | .noSite gaps excluded clients => unreadLines e gaps excluded clients
  | .choose is => s!"{is.length} calls cover this byte. Ask again with a byte that one of them has alone:" ::
      is.map fun i => s!"  {shown e i}"
  | .site i fs =>
    let is := behind fs
    s!"This is the {shown e i}" :: fs.flatMap (findingLines e all) ++
      if is.isEmpty then [commitLine e [i]] else commitLine e (i :: is) :: "Evidence:" :: is.map (evidenceLine e)

/-! ## No answer and no support is left out -/

theorem infix_flatMap {α β : Type} {a : α} {as : List α} (h : a ∈ as) (f : α → List β) : f a <:+: as.flatMap f :=
  List.infix_of_mem_flatten (List.mem_map_of_mem h)

/-- The method that each client ends at is named, in the line of its service. -/
theorem client_shown {e : ById} {all : Bool} {gaps : List Nat} {excluded : List Excluded} {cs : List (List Nat)}
    {c : List Nat} (hc : c ∈ cs) {i : Nat} (hi : c.getLast? = some i) {p : Run.Placed} (hp : e[i]? = some p) :
    ∃ ms, methodOf p ∈ ms ∧
      s!"    {serviceOf p}: {", ".intercalate ms}" ∈ lines e all (.noSite gaps excluded cs) := by
  have hm : p ∈ clientMethods e cs := List.mem_filterMap.2 ⟨c, hc, by simp [hi, hp]⟩
  have hne : cs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hc
  refine ⟨methodsIn (clientMethods e cs) (serviceOf p), ?_, ?_⟩
  · simp only [methodsIn, List.mem_mergeSort, List.mem_dedup, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨p, ⟨hm, rfl⟩, rfl⟩
  · simp only [lines, unreadLines, hne]
    refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
    exact List.mem_map.2 ⟨serviceOf p, by simpa using ⟨p, hm, rfl⟩, rfl⟩

/-- Each answer of each question has its lines, with every support. -/
theorem answer_shown {e : ById} {all : Bool} {i : Nat} {fs : List Finding} {f : Finding} (hf : f ∈ fs)
    {a : Answer} (ha : a ∈ f.answers) : answerLines e a <:+: lines e all (.site i fs) := by
  have h1 : answerLines e a <:+: f.answers.flatMap (answerLines e) := infix_flatMap ha _
  have h2 : f.answers.flatMap (answerLines e) <:+: findingLines e all f := by
    unfold findingLines
    simp only [List.cons_append, List.append_assoc]
    exact ((List.prefix_append _ _).isInfix).trans (List.suffix_cons _ _).isInfix
  have h3 := (h1.trans h2).trans (infix_flatMap hf (findingLines e all))
  simp only [lines, List.cons_append]
  exact (h3.trans (List.prefix_append _ _).isInfix).trans (List.suffix_cons _ _).isInfix

/-- Each observation of each support has its line. -/
theorem evidence_shown {e : ById} {all : Bool} {i : Nat} {fs : List Finding} {f : Finding} (hf : f ∈ fs)
    {a : Answer} (ha : a ∈ f.answers) {w : Witness} (hw : w ∈ a.witnesses) {n : Nat} (hn : n ∈ w.key.support) :
    evidenceLine e n ∈ lines e all (.site i fs) := by
  have h : n ∈ behind fs := by
    simp only [behind, List.mem_mergeSort, List.mem_dedup, List.mem_flatMap]
    exact ⟨f, hf, a, ha, w, hw, hn⟩
  have hne : (behind fs).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem h
  simp only [lines, hne, List.mem_append]
  exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)))

end MitosRun.Trace
