module

public import Mitos.Core.Spec.Rules.LeanImport

@[expose] public section

/-!
# From a Go gRPC call to its handlers

A client call names a Go package, a constructor and a method. The rules follow the package to the
generated code that sends the wire name (`operation`), to the `.proto` file that declares it
(`contract`), to the servers that register the service (`registrations`) and to the methods of their
handlers (`definitions`). They say what the files state. They do not say that a server runs, or that
this client reaches it.

A name with a qualifier is followed through an import and a line of the `go.mod` above it to a module,
and from there to the folder of the package (`Inputs.link`). An import without an alias is tried whatever
its path, because the name it gives is the package clause of its target.

Nothing in a chain can say that something is missing. So a generated method without a declaration, a
registration that no way links, and a handler whose method is not found are open items (`contractDebt`,
`regDebt`, `defDebt`).

What no observation can say is given beside them, once for a scan (`Inputs`).

**Assumed.** Two modules of one repository are used together whatever version the requirement names,
as `go.work` lets them. That includes a copy that keeps the name of a module from elsewhere. Apart
from that, each `go.mod` is read alone, as that of the module that is built. A `go.work` can have a
`replace` of its own, or use another module with one or with a later version, and no rule sees that. The
Go files of a folder are of one package, so the clause of a file is looked at only for an import without
an alias. Generated code names the two halves of a service `S` as `NewSClient` and `RegisterSServer`.
-/

namespace Mitos.Rules.Grpc

open Run (Placed)
open LeanImport (segments)

/-! ## Files and modules -/

/-- The folders of a path or the parts of an import path, from the root. -/
abbrev Folder := List (List Char)

def folder (path : String) : Folder := (segments path.toList).dropLast

/-- A `go.mod`. -/
structure ModFile where
  repo : String
  path : String
  deriving DecidableEq, Repr

/-- What the rules are given beside the observations. -/
structure Inputs where
  /-- Every `go.mod` of the scan, read or not. -/
  mods     : List ModFile
  /-- The modules that a `go.mod` replaces. Its requirement of one leads nowhere, whatever version
  the `replace` is for. -/
  replaces : ModFile → List String := fun _ => []
  /-- Those whose `replace` is in force for every version. Another `replace` for one version would win over
  it, and one of a module that nothing requires does nothing. A chain cannot see either, so this says
  it (`applied`). -/
  applies  : ModFile → List String := fun _ => []
  /-- The version that the pinned commit stands for as a release of the module. Without one, no other
  repository gets to the module by a requirement. -/
  release  : ModFile → Option String := fun _ => none
  /-- The `go.mod` for a replacement folder outside the repository. -/
  outside  : ModFile → String → Option ModFile := fun _ _ => none

/-- `m` is the `go.mod` nearest above the file. -/
def Inputs.governs (I : Inputs) (m : ModFile) (repo path : String) : Bool :=
  m.repo == repo && (folder m.path).isPrefixOf (folder path) &&
    I.mods.all fun x => x.repo != repo || !(folder x.path).isPrefixOf (folder path) ||
      decide ((folder x.path).length ≤ (folder m.path).length)

/-- What is left of the package path `pkg` after the module path `name`. -/
def inside (name pkg : String) : Option Folder :=
  let ns := segments name.toList
  let ps := segments pkg.toList
  if ns.isPrefixOf ps then some (ps.drop ns.length) else none

/-- The file is in the folder of the package `pkg`, for the module `name` with its `go.mod` at `m`. A
folder with a `go.mod` of its own is in another module. -/
def Inputs.holds (I : Inputs) (m : ModFile) (name pkg repo path : String) : Bool :=
  m.repo == repo && ((inside name pkg).any fun rest => folder path == folder m.path ++ rest) &&
    I.governs m repo path

/-- The folder that a relative path leads to, or `none` when it leaves the repository. -/
def climb : Folder → Folder → Option Folder
  | base, [] => some base
  | base, s :: rest =>
    if s = [] ∨ s = ['.'] then climb base rest
    else if s = ['.', '.'] then if base = [] then none else climb base.dropLast rest
    else climb (base ++ [s]) rest

/-- The `replace` in `m` puts the module of `x` in the place of another. A target that is a module path
gives nothing, because its version is not known. -/
def Inputs.follows (I : Inputs) (m : ModFile) (target : String) (x : ModFile) : Bool :=
  let ss := segments target.toList
  if ss.head? = some ['.'] ∨ ss.head? = some ['.', '.'] then
    match climb (folder m.path) ss with
    | some d => x.repo == m.repo && folder x.path == d
    | none => I.outside m target == some x
  else ss.head? == some [] && I.outside m target == some x

/-! ## Fields -/

def text (p : Placed) (n : String) : Option String := (p.obs.field? n).map (·.text)

def field (c : List Placed) (i : Nat) (n : String) : Option String := c[i]?.bind (text · n)

def spanOf (p : Placed) (n : String) : Option Span := (p.obs.field? n).map (·.span)

/-- The field `n` of `p` says what the field `m` of the observation `i` says. -/
def agrees (c : List Placed) (i : Nat) (m : String) (p : Placed) (n : String) : Bool :=
  (field c i m).isSome && text p n == field c i m

def sameFile (i : Nat) (c : List Placed) (repo path : String) : Bool :=
  c[i]?.any fun p => p.repo == repo && p.path == path

def sameFolder (i : Nat) (c : List Placed) (repo path : String) : Bool :=
  c[i]?.any fun p => p.repo == repo && folder p.path == folder path

/-- The file of `p`, for one in a `go.mod`. -/
def modOf (p : Placed) : ModFile := ⟨p.repo, p.path⟩

/-! ## The `replace` lines of a scan -/

/-- The line of a `replace` states no version of the module that it replaces: the target follows
` => `. No field says whether there is one. -/
def everyVersion (p : Placed) : Bool :=
  (spanOf p "module").any fun m => (spanOf p "target").any fun t =>
    decide (t.start ≤ m.start + m.len + 4)

/-- The modules that the lines of one type name in `m`. -/
def named (type : String) (ps : List Placed) (m : ModFile) : List String :=
  (ps.filter fun p => p.obs.type == type && modOf p == m).filterMap (text · "module")

def replaced (ps : List Placed) (m : ModFile) : List String := named "go.replace" ps m

/-- The module is required, and no line replaces one version of it. -/
def applied (ps : List Placed) (m : ModFile) : List String :=
  (replaced ps m).filter fun name => (named "go.requirement" ps m).contains name &&
    ps.all fun p => p.obs.type != "go.replace" || modOf p != m || text p "module" != some name ||
      everyVersion p

/-- What the lines of the scan say about replaced modules. A table for a scan needs this, with the lines
of the scan as it was made. It stays the same when an observation is withdrawn, or a line that is gone
could give a new answer.

The word of an AI does not count here. A chain does not hold the requirement that puts a `replace` in
force, nor a line that keeps another one from its place. So nothing would say that an AI gave an answer,
or took away another one, an open item or a gap. A `replace` that only an AI reports does nothing. -/
def Inputs.withLines (I : Inputs) (ps : List Placed) : Inputs :=
  let known := ps.filter (!·.origin.isAI)
  { I with replaces := replaced known, applies := applied known }

/-! ## Gaps -/

/-- Those of every model behind a trace. The last two are about where a client points
(`Mitos.Core.Spec.Rules.Binding`), and hide nothing that the steps here take. -/
def gapTypes : List String :=
  ["grpc.client-gap", "grpc.stub-gap", "grpc.registration-gap", "grpc.handler-gap", "proto.rpc-gap",
    "grpc.connection-gap", "deploy.binding-gap"]

/-- A step that the gap types `gaps` can stand for, where the step looks. No other gap type of the trace
hides what the step takes. That holds for a client that is used in a way not followed, too: it hides no
step of the calls that are read. -/
def step (types : List String) (near : List Placed → String → String → Bool)
    (ok : List Placed → Placed → Bool) (gaps : List String := [])
    (gapOk : List Placed → Placed → Bool := fun _ _ => false)
    (join : Option (List Placed → Option Identity) := none) (roles : Option (List Role) := none) : Step :=
  { types, near, ok, gaps, gapOk, gapNear := near, join, roles, waived := gapTypes.filter (!gaps.contains ·) }

/-! ## Links -/

/-- An import in the file of the observation `u` that can give its qualifier: one with that alias, or
one with no alias. -/
def importStep (u : Nat) : Step :=
  step ["go.import"] (sameFile u) fun c p =>
    (field c u "package").isSome && (text p "alias").all (some · == field c u "package")

/-- The line of the `go.mod` above the import `n` that says where its package is: the file's own module,
a requirement, or a `replace` in force. A requirement of a replaced module does not say it. -/
def Inputs.lineStep (I : Inputs) (n : Nat) : Step :=
  step ["go.module", "go.requirement", "go.replace"]
    (fun c repo path => c[n]?.any fun p => I.governs ⟨repo, path⟩ p.repo p.path)
    fun c p => (text p "module").any fun m =>
      ((field c n "package").any fun pkg => (inside m pkg).isSome) &&
        (p.obs.type != "go.requirement" || !(I.replaces (modOf p)).contains m) &&
        (p.obs.type != "go.replace" || (I.applies (modOf p)).contains m)

/-- The `go.mod` at `x` can be that of the module that the line `l` names. -/
def Inputs.leads (I : Inputs) (l : Placed) (x : ModFile) : Bool :=
  if l.obs.type = "go.module" then modOf l == x
  else if l.obs.type = "go.requirement" then
    l.repo == x.repo || (I.release x).any fun v => text l "version" == some v
  else (text l "target").any fun t => I.follows (modOf l) t x

/-- The module that the line `l` names. The file's own module stands here a second time. A replacement
can have another name, and then the packages keep the name that the `replace` gives. -/
def Inputs.moduleStep (I : Inputs) (l : Nat) : Step :=
  step ["go.module"] (fun c repo path => c[l]?.any fun p => I.leads p ⟨repo, path⟩)
    fun c p => c[l]?.any fun q => q.obs.type == "go.replace" || (q.ident.isSome && p.ident == q.ident)

/-- How a name gets from the file that uses it to the package that declares it. -/
inductive Way where
  /-- It has no qualifier, so it is of the file's package. A name from a dot import has none either, and
  no way leads to it. -/
  | unqualified
  /-- An import gives the qualifier. -/
  | qualified
  deriving DecidableEq, Repr

def Way.name : Way → String
  | .unqualified => "unqualified" | .qualified => "qualified"

def ways : List Way := [.unqualified, .qualified]

/-- How many observations stand between the name and its declaration. -/
def Way.size : Way → Nat
  | .unqualified => 0 | .qualified => 3

/-- The observations between: the import, which stands at `n`, a line of its `go.mod`, and the module. -/
def Inputs.between (I : Inputs) (u n : Nat) : Way → List Step
  | .unqualified => []
  | .qualified => [importStep u, I.lineStep n, I.moduleStep (n + 1)]

/-- The file is in the package that the way leads to. -/
def Inputs.reaches (I : Inputs) (u n : Nat) (w : Way) (c : List Placed) (repo path : String) : Bool :=
  match w with
  | .unqualified => sameFolder u c repo path
  | .qualified => c[n + 2]?.any fun m => (field c (n + 1) "module").any fun name =>
      (field c n "package").any fun pkg => I.holds (modOf m) name pkg repo path

/-- The package clause of `p` gives the qualifier, when the import has no alias. -/
def clause (u n : Nat) (w : Way) (c : List Placed) (p : Placed) : Bool :=
  match w with
  | .unqualified => (field c u "package").isNone
  | .qualified => (field c n "alias").isSome || agrees c u "package" p "package"

/-- What a link ends at. -/
structure Target where
  type  : String
  ok    : List Placed → Placed → Bool
  gaps  : List String := []
  gapOk : List Placed → Placed → Bool := fun _ _ => false
  roles : Option (List Role) := none

/-- The step of a link that takes its target. -/
def Inputs.arrive (I : Inputs) (w : Way) (u n : Nat) (t : Target) : Step :=
  step [t.type] (I.reaches u n w) (fun c p => clause u n w c p && t.ok c p) t.gaps
    (fun c p => clause u n w c p && t.gapOk c p) (roles := t.roles)

/-- From the name in observation `u` to its declaration. The next observation stands at `n`. -/
def Inputs.link (I : Inputs) (w : Way) (u n : Nat) (t : Target) : List Step :=
  I.between u n w ++ [I.arrive w u n t]

/-! ## The parts of a trace

The call stands at 0. Each part is given the positions that it reads, so a rule can put steps of its own
between them. -/

def callStep : Step := step ["grpc.client-call"] (fun _ _ _ => true) fun _ _ => true

/-- The generated client method with the call's constructor and name. -/
def stubMethod : Target :=
  let ok (c : List Placed) (p : Placed) : Bool :=
    agrees c 0 "constructor" p "constructor" && agrees c 0 "method" p "method"
  { type := "grpc.stub-method", ok := fun c p => ok c p && (text p "operation").isSome
    gaps := ["grpc.stub-gap"], gapOk := ok }

/-- From the call to the generated method, which stands at `n + 3`. -/
def Inputs.operation (I : Inputs) (n : Nat) : List Step := I.link .qualified 0 n stubMethod

/-- The service `S` in a name such as `NewSClient`. -/
def stem (pre post name : String) : Option (List Char) :=
  let cs := name.toList
  if pre.toList.isPrefixOf cs && post.toList.isSuffixOf cs &&
      decide (pre.toList.length + post.toList.length ≤ cs.length) then
    some ((cs.drop pre.toList.length).take (cs.length - pre.toList.length - post.toList.length))
  else none

/-- `register` is the function that belongs to the constructor of the call. -/
def pairs (c : List Placed) (register : String) : Bool :=
  (field c 0 "constructor").any fun k =>
    (stem "New" "Client" k).isSome &&
      stem "Register" "Server" register == stem "New" "Client" k

/-- A registration in production code that can be for the called service. A `RegisterService` can
register any service. -/
def regStep : Step :=
  step ["grpc.registration"] (fun _ _ _ => true)
    (fun c p => p.role == .source && (text p "register").any (pairs c))
    ["grpc.registration-gap"]
    (fun c p => p.role == .source && (text p "register").any fun r => pairs c r || r == "RegisterService")
    (roles := some [.source])

/-- The wire name `operation` is of a method of `service`. -/
def serves (service operation : String) : Bool :=
  ('/' :: service.toList ++ ['/']).isPrefixOf operation.toList

/-- The generated function that the registration `r` calls, for the service of the generated method `s`,
or for another service. -/
def stubService (s r : Nat) (called : Bool) : Target where
  type := "grpc.stub-service"
  ok c p := agrees c r "register" p "register" &&
    ((text p "service").any fun x => (field c s "operation").any (serves x)) == called

/-- The generated code at `g` has the called operation too. -/
def sameOperation (s g : Nat) : Step :=
  step ["grpc.stub-method"] (sameFile g) (fun _ _ => true) ["grpc.stub-gap"]
    (fun _ _ => true) (join := some fun c => c[s]?.bind (·.ident))

/-- From the registration at `s + 1`, just after the generated method `s`, to a service. -/
def Inputs.serviceOf (I : Inputs) (s : Nat) (w : Way) (called : Bool) : List Step :=
  I.link w (s + 1) (s + 2) (stubService s (s + 1) called)

/-- From the generated method `s` to a registration of its service, which stands at `s + 1`. The last
observation stands at `s + 3 + w.size`. -/
def Inputs.registration (I : Inputs) (s : Nat) (w : Way) : List Step :=
  regStep :: I.serviceOf s w true ++ [sameOperation s (s + 2 + w.size)]

/-- The handler that the registration `r` is given. -/
def handlerStep (r : Nat) : Step :=
  let ok (c : List Placed) (p : Placed) : Bool :=
    (c[r]?.bind (spanOf · "register")).isSome &&
      spanOf p "register" == c[r]?.bind (spanOf · "register")
  step ["grpc.handler"] (sameFile r) ok ["grpc.handler-gap"] ok

/-- The method of the handler `h` with the name of the call, outside tests. -/
def method (h : Nat) : Target where
  type := "go.method"
  roles := some [.source, .generated]
  ok c p := (p.role == .source || p.role == .generated) && agrees c h "type" p "type" &&
    agrees c 0 "method" p "method"

/-- From the registration `r` to the method that it serves the call with. The last observation so far
stands at `e`. -/
def Inputs.definition (I : Inputs) (r e : Nat) (w : Way) : List Step :=
  handlerStep r :: I.link w (e + 1) (e + 2) (method (e + 1))

/-- The declaration of the operation of the generated method `s`, in the repository of that code. -/
def rpcStep (s : Nat) : Step :=
  step ["proto.rpc"] (fun c repo _ => c[s]?.any (·.repo == repo)) (fun _ _ => true) ["proto.rpc-gap"]
    (fun c p => (text p "method").any fun m =>
      (c[s]?.bind (·.ident)).any fun i => ('/' :: m.toList).isSuffixOf i.key.toList)
    (join := some fun c => c[s]?.bind (·.ident))

/-! ## The clients of a file -/

/-- From an import, which stands at 0, to each method of a generated client in the package that it names.
They are the steps of `operation` without the call. This is no rule and answers nothing: a file can import
the package and call no method. -/
def Inputs.toClient (I : Inputs) : List Step :=
  [step ["go.import"] (fun _ _ _ => true) (fun _ _ => true), I.lineStep 0, I.moduleStep 1,
    step ["grpc.stub-method"] (I.reaches 0 0 .qualified) fun _ _ => true]

/-! ## The rules -/

/-- Where the generated method stands when it follows the call at once. -/
def stubAt : Nat := 4

def operationOf (c : List Placed) (s : Nat) : Value := .operation ((field c s "operation").getD "")

/-- The method in full: its repository, its folder, its type and its name. -/
def definitionOf (p : Placed) : String :=
  String.ofList <| List.intercalate ['/'] (p.repo.toList :: folder p.path) ++
    '.' :: ((text p "type").getD "").toList ++ '.' :: ((text p "method").getD "").toList

def Inputs.toOperation (I : Inputs) : List Step := callStep :: I.operation 1

def Inputs.toRegistration (I : Inputs) (v : Way) : List Step := I.toOperation ++ I.registration stubAt v

def Inputs.toDefinition (I : Inputs) (v x : Way) : List Step :=
  I.toRegistration v ++ I.definition (stubAt + 1) (stubAt + 3 + v.size) x

def Inputs.operationRule (I : Inputs) : Rule :=
  ⟨"trace.operation", [], I.toOperation, (operationOf · stubAt)⟩

def Inputs.contractRule (I : Inputs) : Rule :=
  ⟨"trace.contract", [], I.toOperation ++ [rpcStep stubAt], (operationOf · stubAt)⟩

/-- `v` is how the server names the generated function. -/
def Inputs.registrationRule (I : Inputs) (v : Way) : Rule :=
  ⟨"trace.registrations", [v.name], I.toRegistration v,
    fun c => .registration ((c[stubAt + 1]?.map (·.id)).getD 0) none⟩

/-- `x` is how it names the type of the handler. -/
def Inputs.definitionRule (I : Inputs) (v x : Way) : Rule :=
  ⟨"trace.definitions", [v.name, x.name], I.toDefinition v x,
    fun c => .definition ((c.getLast?.map definitionOf).getD "")⟩

/-! ## Open items -/

/-- Each generated method that the call can be leads to a declaration of its operation. A repository can hold two
copies of a module, and then `contract` names the operation of one alone. This keeps it open while another one
stands (`contract_settles`). -/
def Inputs.contractDebt (I : Inputs) : Debt := ⟨I.toOperation, [[rpcStep stubAt]]⟩

/-- A registration that can be for the called service leads to generated code: to that service with
the operation, or to another service. -/
def Inputs.regDebt (I : Inputs) : Debt where
  upto := I.toOperation ++ [regStep]
  ways := ways.flatMap fun v =>
    [I.serviceOf stubAt v true ++ [sameOperation stubAt (stubAt + 2 + v.size)],
      I.serviceOf stubAt v false]

/-- A registration of the operation leads to a method of its handler. A method that the handler has from
an embedded type is not found, and this says so. -/
def Inputs.defDebt (I : Inputs) (v : Way) : Debt where
  upto := I.toRegistration v
  ways := ways.map (I.definition (stubAt + 1) (stubAt + 3 + v.size))

/-! ## The table -/

/-- The types that a question of a trace can be about. No rule takes a raw call, so nothing says which
operation it names. -/
def callTypes : List String := ["grpc.client-call", "grpc.raw-call"]

def table (I : Inputs) : Table where
  rules
    | .operation => [I.operationRule]
    | .contract => [I.contractRule]
    | .registrations => ways.map I.registrationRule
    | .definitions => ways.flatMap fun v => ways.map (I.definitionRule v)
    | _ => []
  asks
    | .operation, p | .contract, p | .registrations, p | .definitions, p =>
      !p.gap && callTypes.contains p.obs.type
    | _, _ => false
  restsOn
    | .operation => [.contract]
    | .registrations | .definitions => [.operation, .contract]
    | _ => []
  debts
    | .contract => [I.contractDebt]
    | .registrations => [I.regDebt]
    | .definitions => I.regDebt :: ways.map I.defDebt
    | _ => []
  gapTypes := gapTypes

end Mitos.Rules.Grpc
