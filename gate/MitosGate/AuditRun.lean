module

public import Lean.Compiler.ExportAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.InitAttr
public import Lean.Meta.Basic
public import MitosGate.AuditView
public import MitosGate.Imports
meta import Lean.Expr

/-!
How the gate's audits are found and run. An audit is a definition of the gate one of whose argument
types, unfolded, names `MitosGate.AuditView.PrivateView`. The suite `Audits` of `lake test` reads
`Main`, and `MitosGateTest.Main` with the suites its driver loads, imported in its own process
without extensions, so no gate code runs (`entries`); the audits it finds there must be exactly
`table`, and no gate module may hold an initializer. Then it runs each audit in a probe, a scratch
file with no module header (`probeLines`), and passes it only on exit 0 with the marker line alone
on standard output (`judge`).

The suite also compares what the modules of this repository add to a program beside their own code
(`linksOf`) with a closed list (`links`).
-/

namespace MitosGate.AuditRun

open Lean

/-- Every audit of the gate, a closed list. The names are spelled with single backticks, so this
module imports no audit. -/
public def table : List Name :=
  [`MitosGate.SuitesAudit.audit, `MitosGate.Yaml.audit, `MitosGate.Sandbox.audit,
    `MitosGate.CheatsRun.audit, `MitosGate.CheatsFixture.audit, `MitosGate.Worker.audit]

/-- The line a probe prints after its audit returned. -/
@[expose] public def marker (fn : Name) : String := s!"audit passed: {fn}"

/-- The text of the probe that runs `fn`: the imports, then one `#eval` that makes the view, runs
the audit and prints the marker. -/
@[expose] public def probeLines (imports : List Name) (fn : Name) : List String :=
  imports.map (s!"import {·}") ++
    ["", "#eval show Lean.CoreM Unit from do",
      s!"  discard <| {fn} (← MitosGate.AuditView.PrivateView.current)",
      s!"  IO.println {repr (marker fn)}"]

public theorem probeLines_eq (imports : List Name) (fn : Name) :
    probeLines imports fn =
      imports.map (s!"import {·}") ++
        ["", "#eval show Lean.CoreM Unit from do",
          s!"  discard <| {fn} (← MitosGate.AuditView.PrivateView.current)",
          s!"  IO.println {repr (marker fn)}"] := rfl

/-- A probe of `fn` passed: `lean` exited 0 and printed the marker line and nothing else. -/
@[expose] public def judge (fn : Name) (exitCode : UInt32) (stdout : String) : Bool :=
  decide (exitCode = 0 ∧ stdout = marker fn ++ "\n")

public theorem judge_eq_true_iff {fn : Name} {c : UInt32} {out : String} :
    judge fn c out = true ↔ c = 0 ∧ out = marker fn ++ "\n" :=
  decide_eq_true_iff

/-- The constant `c` occurs in the expression. -/
@[expose] public def mentions (c : Name) : Expr → Bool
  | .const n _ => n == c
  | .app f a => mentions c f || mentions c a
  | .lam _ t b _ => mentions c t || mentions c b
  | .forallE _ t b _ => mentions c t || mentions c b
  | .letE _ t v b _ => mentions c t || mentions c v || mentions c b
  | .mdata _ e => mentions c e
  | .proj _ _ e => mentions c e
  | _ => false

public theorem mentions_const {c n : Name} {us : List Level} :
    mentions c (.const n us) = (n == c) := rfl

public theorem mentions_app {c : Name} {f a : Expr} :
    mentions c (.app f a) = (mentions c f || mentions c a) := rfl

public theorem mentions_forallE {c x : Name} {t b : Expr} {bi : BinderInfo} :
    mentions c (.forallE x t b bi) = (mentions c t || mentions c b) := rfl

/-- Some argument type names `PrivateView`. -/
@[expose] public def takesView (domains : List Expr) : Bool :=
  domains.any (mentions ``MitosGate.AuditView.PrivateView)

public theorem takesView_iff {ds : List Expr} :
    takesView ds = true ↔ ∃ d ∈ ds, mentions ``MitosGate.AuditView.PrivateView d = true :=
  List.any_eq_true

/-- Every argument type of `type`, with the type unfolded to expose its arguments and each argument
type in weak head normal form. -/
public def domainsOf (type : Expr) : MetaM (List Expr) :=
  Meta.forallTelescopeReducing type fun xs _ => xs.toList.mapM fun x => do
    instantiateMVars (← Meta.whnf (← Meta.inferType x))

/-- The roots of the gate's modules: `gate/Main.lean`, `gate/MitosGate/` and
`gate-test/MitosGateTest/` plus engineering tool modules loaded by the test driver. -/
public def gateRoots : List Name := [`Main, `MitosGate, `MitosGateTest,
  `BenchTest, `PRTest, `TestSupport, `Bench, `PR]

@[expose] public def inRoots (roots : List Name) (m : Name) : Bool := roots.contains m.getRoot

public theorem inRoots_iff {roots : List Name} {m : Name} :
    inRoots roots m = true ↔ m.getRoot ∈ roots :=
  List.contains_iff_mem

/-- One constant of a module under the roots, with what discovery decides on. -/
public structure Entry where
  module : Name
  name : Name
  isTheorem : Bool
  domains : List Expr
  runsAtImport : Bool

@[expose] public def entriesOf (roots : List Name) (mods : List (Name × Array ConstantInfo))
    (doms : Name → List Expr) (runs : Name → Bool) : List Entry :=
  (mods.filter (inRoots roots ·.1)).flatMap fun (m, cs) =>
    cs.toList.map fun c =>
      { module := m, name := c.name, isTheorem := c.isTheorem, domains := doms c.name,
        runsAtImport := runs c.name }

public theorem mem_entriesOf {roots : List Name} {mods : List (Name × Array ConstantInfo)}
    {doms : Name → List Expr} {runs : Name → Bool} {e : Entry} :
    e ∈ entriesOf roots mods doms runs ↔
      ∃ m cs, (m, cs) ∈ mods ∧ m.getRoot ∈ roots ∧ ∃ c ∈ cs,
        { module := m, name := c.name, isTheorem := c.isTheorem, domains := doms c.name,
          runsAtImport := runs c.name } = e := by
  simp [entriesOf, inRoots_iff, and_assoc]

/-- `n` runs when a file imports its module: an `init` or `builtin_init` function, or an
`initialize` of either kind. -/
public def runsAtImport (env : Environment) (n : Name) : Bool :=
  (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n ||
    (getBuiltinInitFnNameFor? env n).isSome || isIOUnitBuiltinInitFn env n

/-- The entries of every module of `env` under `roots`, each non-theorem with its argument types. -/
public def entries (roots : List Name) (env : Environment) : IO (List Entry) := do
  let mods := (env.header.moduleNames.zip (env.header.moduleData.map (·.constants))).toList
  let mut doms : NameMap (List Expr) := {}
  for (m, cs) in mods do
    unless inRoots roots m do continue
    for c in cs do
      unless c.isTheorem do
        let (ds, _) ← ((domainsOf c.type).run').toIO
          { fileName := "<discovery>", fileMap := default, maxHeartbeats := 0 } { env := env }
        doms := doms.insert c.name ds
  return entriesOf roots mods (fun n => (doms.get? n).getD []) (runsAtImport env)

/-- The module that defines the view, whose own definitions over views are not audits. -/
public def viewModule : Name := `MitosGate.AuditView

@[expose] public def isAudit (e : Entry) : Bool :=
  !e.isTheorem && e.module != viewModule && takesView e.domains

/-- Each audit's name and module. -/
@[expose] public def auditsOf (es : List Entry) : List (Name × Name) :=
  (es.filter isAudit).map fun e => (e.name, e.module)

public theorem isAudit_iff {e : Entry} :
    isAudit e = true ↔ e.isTheorem = false ∧ e.module ≠ viewModule ∧ takesView e.domains = true := by
  simp [isAudit, and_assoc]

public theorem mem_auditsOf {es : List Entry} {n m : Name} :
    (n, m) ∈ auditsOf es ↔ ∃ e ∈ es, isAudit e = true ∧ e.name = n ∧ e.module = m := by
  simp [auditsOf, and_assoc]

/-- The constants that run when a file imports their module. -/
@[expose] public def initializersOf (es : List Entry) : List Name :=
  (es.filter (·.runsAtImport)).map (·.name)

public theorem mem_initializersOf {es : List Entry} {n : Name} :
    n ∈ initializersOf es ↔ ∃ e ∈ es, e.runsAtImport = true ∧ e.name = n := by
  simp [initializersOf, and_assoc]

/-! ## What a module adds to a program beside its own code

The cache of CI verdicts (`plan/ci-cache.md`, Why a command's modules are enough) takes a gate command
to depend only on the modules it imports, although one binary holds the modules of every command. A
module can break that by exporting a symbol that another module calls, by calling a symbol that it does
not import, or by running code when the program starts. An initializer runs then, and so does every
compiled constant that takes no argument. Such a constant can act on the program through unsafe code, or
through an axiom that makes a cast wrong, so both are on the list too. Without them it can still write to
standard error (a panic, `dbgTrace`), take time or memory, or fail to end. Nothing here finds that. -/

public inductive LinkKind where
  /-- `@[export]`: the symbol is defined here. -/
  | «export»
  /-- `@[extern]`: the symbol is called from here. -/
  | «extern»
  /-- An initializer: it runs when any program that holds the module starts. -/
  | init
  /-- Unsafe code, `@[implemented_by]` with code of a library, or an axiom that is not standard, such as
  the one of `sorry`. -/
  | «unsafe»
  deriving DecidableEq, Repr

public structure Link where
  kind : LinkKind
  module : Name
  /-- The declaration, without the prefix of a private one. An initializer that sets none is anonymous. -/
  decl : Name
  /-- The symbols, one per backend, or the unsafe constants and axioms of a library that it uses. Empty for
  an initializer: the list does not say which function it runs. -/
  symbols : List String
  deriving DecidableEq, Repr

/-- A name of the vendored YAML library. -/
@[expose] public def vendored (n : Name) : Name := .mkSimple Imports.vendorName ++ n

/-- The links of the gate binary, a closed list. The symbol is of Lean's own runtime. The initializers
register an attribute and an environment extension, and `Vendor.Startup` holds the first line of each. The
unsafe code lets Lean run the initializers of the modules that the lint imports. -/
@[expose] public def links : List Link :=
  [ ⟨.extern, `MitosGate.WorkflowCli, `MitosGate.WorkflowCli.setExitOnPanic,
      ["all lean_internal_set_exit_on_panic"]⟩,
    ⟨.init, vendored `CapstoneAttr, vendored `capstoneAttr, []⟩,
    ⟨.init, vendored `Spec.YamlSpec, vendored `yamlSpecExt, []⟩,
    ⟨.init, vendored `Spec.YamlSpec, .anonymous, []⟩,
    ⟨.unsafe, `MitosGate.Lint, `MitosGate.Lint.Context.new, ["Lean.enableInitializersExecution"]⟩,
    ⟨.unsafe, `MitosGate.Lint, `MitosGate.Lint.Context.freshEnv, ["Lean.enableInitializersExecution"]⟩ ]

/-- The links of the test driver: those of the gate, the initializer of `@[mitos_suite]`, and the
unsafe code that loads the suites. -/
@[expose] public def testLinks : List Link :=
  ⟨.init, `MitosGateTest.Suite, `MitosGateTest.suiteTag, []⟩ ::
  ⟨.unsafe, `MitosGateTest.Discover, `MitosGateTest.Discover.findUnsafe,
    ["Lean.Environment.evalConstCheck"]⟩ :: links

/-- The links found are those of the list, each as often as the list has it. -/
@[expose] public def linksOk (allowed found : List Link) : Bool := found.isPerm allowed

public theorem linksOk_iff {allowed found : List Link} :
    linksOk allowed found = true ↔ found.Perm allowed :=
  List.isPerm_iff

/-- **No module of this repository may export a symbol**, in the gate or in the test driver. -/
public theorem export_refused {found : List Link} {l : Link} (hl : l ∈ found)
    (hk : l.kind = .export) : linksOk links found = false ∧ linksOk testLinks found = false := by
  have no : ∀ x ∈ testLinks, x.kind ≠ .export := by decide
  constructor <;> refine Bool.eq_false_iff.2 fun h => ?_
  · exact no l (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ ((linksOk_iff.1 h).mem_iff.1 hl)) hk
  · exact no l ((linksOk_iff.1 h).mem_iff.1 hl) hk

/-- An `@[extern]` that the list does not have, or that names other symbols, is refused. So are an
initializer, unsafe code and an axiom. -/
public theorem unlisted_refused {allowed found : List Link} {l : Link} (hl : l ∈ found)
    (hn : l ∉ allowed) : linksOk allowed found = false :=
  Bool.eq_false_iff.2 fun h => hn ((linksOk_iff.1 h).mem_iff.1 hl)

/-- A definition that Lean writes itself: the compiled form of a recursive definition, or of the number
of a constructor. What such a name uses of a library is still read,
and an axiom of such a name still counts. -/
def generated (n : Name) : Bool :=
  match n with
  | .str _ "_unsafe_rec" | .str (.str _ "ctorIdx") "_impl" => true
  | _ => false

/-- The definition that a part `f.unsafe_3` comes from, which Lean makes for an `unsafe` term in `f`. -/
def unsafeOwner (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "unsafe_" then p else n
  | _ => n

/-- The axioms that every proof here may use. They have no compiled code and make no cast wrong. -/
def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The unsafe code of `c`, a constant of a module of this repository, or the axiom that it is or uses.
`foreign` holds of a library's constant. Reading the number of a constructor, which Lean's own code does,
is harmless. -/
def unsafeLink? (env : Environment) (foreign : Name → Bool) (m : Name) (c : ConstantInfo) :
    Option Link := do
  let trusted (d : ConstantInfo) : Bool := d.isUnsafe || d.isAxiom && !standardAxioms.contains d.name
  let used := ((c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).filter fun u =>
    foreign u && u != ``getObjTagNat && (env.find? u).any trusted
  guard (!used.isEmpty || c.isAxiom && trusted c || c.isUnsafe && !generated c.name)
  return ⟨.unsafe, m, unsafeOwner (privateToUserName c.name), (used.map (·.toString)).toList⟩

#guard generated `f._unsafe_rec && generated `T.ctorIdx._impl && !generated `f._impl && !generated `f
#guard unsafeOwner `f.unsafe_3 == `f && unsafeOwner `f.g == `f.g

/-- The links of each module of `env` that `ours` names. It reads what each module wrote for the
attributes, so it does not matter how the source spells them. This is glue: the planted
modules of `Suite.Audits` test it and `unsafeLink?`. -/
public def linksOf (ours : Name → IO Bool) (env : Environment) : IO (List Link) := do
  let mut found := #[]
  let own ← env.header.moduleNames.mapM ours
  let foreign (n : Name) : Bool := (env.getModuleIdxFor? n).all fun i => !own[i]!
  for m in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    unless own[i]! do continue
    for c in env.header.moduleData[i]!.constants do
      if let some l := unsafeLink? env foreign m c then found := found.push l
    for (n, f) in Compiler.implementedByAttr.ext.getModuleEntries env i (level := .private) do
      if foreign f then found := found.push ⟨.unsafe, m, privateToUserName n, [f.toString]⟩
    for (n, s) in exportAttr.ext.getModuleEntries env i (level := .private) do
      found := found.push ⟨.export, m, privateToUserName n, [s.toString]⟩
    for (n, d) in externAttr.ext.getModuleEntries env i (level := .private) do
      found := found.push ⟨.extern, m, privateToUserName n, d.entries.map fun
        | .standard b f => s!"{b} {f}"
        | .inline b f => s!"{b} inline {f}"
        | .adhoc b => s!"{b} adhoc"
        | .opaque => "opaque"⟩
    for attr in [regularInitAttr, builtinInitAttr] do
      for (n, f) in attr.ext.getModuleEntries env i (level := .private) do
        found := found.push ⟨.init, m, if f.isAnonymous then f else privateToUserName n, []⟩
  return found.toList

namespace Fixture

theorem aNonZeroExitFails (fn : Name) (out : String) : judge fn 1 out = false := by
  simp [judge]

theorem aSecondLineFails (fn : Name) :
    judge fn 0 (marker fn ++ "\n" ++ marker fn ++ "\n") = false := by
  simp [judge]

#guard !inRoots gateRoots `Lean.Elab.Command && !inRoots gateRoots `PlantedK1
#guard inRoots gateRoots `BenchTest.Suite.Compare
#guard inRoots gateRoots `PRTest.Suite.Land && inRoots gateRoots `TestSupport.Offline
#guard inRoots gateRoots `MitosGateTest.Main && inRoots gateRoots `Main &&
  inRoots gateRoots `MitosGate.SuitesAudit
#guard judge `MitosGate.Yaml.audit 0 "audit passed: MitosGate.Yaml.audit\n"
#guard !judge `MitosGate.Yaml.audit 0 "audit passed: MitosGate.Yaml.audit"
#guard takesView [mkConst ``Nat, mkConst ``MitosGate.AuditView.PrivateView]
#guard takesView [mkApp (mkConst ``Option [.zero]) (mkConst ``MitosGate.AuditView.PrivateView)]
#guard !takesView [mkConst ``Nat, mkApp (mkConst ``Lean.CoreM) (mkConst ``Unit)]

end Fixture

end MitosGate.AuditRun
