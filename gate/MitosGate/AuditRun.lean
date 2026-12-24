module

public import Lean.Compiler.InitAttr
public import Lean.Meta.Basic
public import MitosGate.AuditView
meta import Lean.Expr

/-!
How the gate's audits are found and run. An audit is a definition of the gate one of whose argument
types, unfolded, names `MitosGate.AuditView.PrivateView`. The suite `Audits` of `lake test` reads
`Main`, and `MitosGateTest.Main` with the suites its driver loads, imported in its own process
without extensions, so no gate code runs (`entries`); the audits it finds there must be exactly
`table`, and no gate module may hold an initializer. Then it runs each audit in a probe, a scratch
file with no module header (`probeLines`), and passes it only on exit 0 with the marker line alone
on standard output (`judge`).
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
