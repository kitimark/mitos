module

public import MitosGate.AuditRun
public import MitosGate.AuditView
public import MitosGate.Manifests
public import MitosGate.Workflow.UnitCache.Read
public import MitosGate.Workflow.Units
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The gate's audits (`MitosGate.AuditRun`). Discovery reads `Main` and `MitosGateTest.Main` with
every suite the driver loaded, imported in the driver's own process without extensions, so no gate
code runs: the audits it finds there must be exactly `MitosGate.AuditRun.table`, and no gate module
may hold an initializer. Only the test driver's closure contains the suite tag registration. The
suite imports `Main`, and reads the test driver's closure in the environment
the driver loaded its suites from (`Context.program`). Then each audit runs in a probe, a scratch
file with no module header, which the toolchain's `lean` elaborates with every private declaration,
proof and body of its imports; and the guards of the YAML audit run from
`gate-test/probes/YamlGuards.lean`.

The planted cases compile small modules into a scratch folder with `lean -o` and run a probe with
that folder first on `LEAN_PATH`. Each planted module is named outside `MitosGate`, since a planted
`MitosGate/` folder would hide the gate's modules or be hidden by them, and declares in the
namespace that its audit scans. Each shows a part of an import that a module does not see (a private
declaration, a hidden body, a proof, an `init` entry), or a seam of the machinery: a module or an
environment without extensions refused, an audit missing from `table` or in another form, an
initializer, an audit that throws.

The same two environments give the exported symbols, the `@[extern]` declarations, the initializers,
the unsafe code and the axioms of every module of this repository, vendored ones too, which must be exactly `MitosGate.AuditRun.links`.
-/

namespace MitosGateTest.Suite.Audits

open Lean MitosGate.AuditRun
open System (FilePath)

/-- How long one elaboration may take. -/
def leanTimeoutMs : Nat := 600000

/-- Elaborate `file` with `lean` in `root`, as `lake env lean` did. -/
def elaborate (root file : FilePath) : IO IO.Process.Output :=
  Workspace.runProc "lean" #[file.toString] (some root) (timeoutMs := some leanTimeoutMs)

/-- The rest of `s` after the first occurrence of `p`. -/
def dropThrough (p : List Char) : List Char → Option (List Char)
  | [] => if p.isEmpty then some [] else none
  | c :: cs => if p.isPrefixOf (c :: cs) then some ((c :: cs).drop p.length) else dropThrough p cs

/-- `line` matches the extended regular expression `: error: p₀.*p₁…`, with a `$` when `stop`, as
`grep -E` read it: the parts hold no other regular expression syntax. -/
def errorMatches (parts : List String) (stop : Bool) (line : String) : Bool :=
  match ((": error: " ++ parts.headD "") :: parts.drop 1) with
  | [] => true
  | first :: more =>
    match dropThrough first.toList line.toList with
    | none => false
    | some rest =>
      let inOrder (qs : List String) (r : List Char) : Bool :=
        (qs.foldlM (fun r q => dropThrough q.toList r) r).isSome
      if !stop then inOrder more rest
      else match more.getLast? with
        | none => rest.isEmpty
        | some last =>
          rest.length ≥ last.length && last.toList.isSuffixOf rest &&
            inOrder more.dropLast (rest.take (rest.length - last.length))

/-- The output fails, with exactly one `: error: ` line, and that line matches the pattern. -/
def failsWithOne (out : IO.Process.Output) (parts : List String) (stop : Bool) : Bool :=
  let errors := (out.stdout.splitOn "\n").filter (fun l => (l.splitOn ": error: ").length > 1)
  out.exitCode != 0 && errors.length == 1 && errors.any (errorMatches parts stop)

/-- The programs whose closures discovery reads. Both declare `main`, so each is imported alone.
The test driver's closure includes the suites it loads (`MitosGateTest.Discover`). -/
def discoveryRoots : List Name := [`Main, `MitosGateTest.Main]

/-- The audits that each program's closure holds, with their modules. An import change that moves
an audit updates this list. -/
def expectedAudits : List (Name × List (Name × Name)) :=
  [(`Main,
      [(`MitosGate.SuitesAudit.audit, `MitosGate.SuitesAudit), (`MitosGate.Yaml.audit, `MitosGate.Yaml),
        (`MitosGate.Sandbox.audit, `MitosGate.Sandbox), (`MitosGate.CheatsRun.audit, `MitosGate.CheatsRun),
        (`MitosGate.CheatsFixture.audit, `MitosGate.CheatsFixture),
        (`MitosGate.Worker.audit, `MitosGate.Worker)]),
    (`MitosGateTest.Main,
      [(`MitosGate.SuitesAudit.audit, `MitosGate.SuitesAudit), (`MitosGate.Yaml.audit, `MitosGate.Yaml),
        (`MitosGate.Sandbox.audit, `MitosGate.Sandbox), (`MitosGate.CheatsRun.audit, `MitosGate.CheatsRun),
        (`MitosGate.CheatsFixture.audit, `MitosGate.CheatsFixture),
        (`MitosGate.Worker.audit, `MitosGate.Worker)])]

/-- The same elements, each once, in any order. -/
def sameSet [BEq α] (xs ys : List α) : Bool :=
  xs.all ys.contains && ys.all xs.contains && xs.eraseDups.length == ys.eraseDups.length

/-- The prefix of every planted module's text. -/
def plantedHeader (imports : List Name) : String :=
  "module\n\n" ++ String.join (imports.map (s!"public import {·}\n")) ++ "\n"

/-- A planted module: its name and its text. -/
structure Planted where
  module : Name
  text : String

/-- Seven modules, each holding what a module's view of its imports lacks, under
`MitosGate.DecideList`, one of the roots that the suites audit (`MitosGate.SuitesAudit`) scans. -/
def k1 : Planted := ⟨`PlantedK1, plantedHeader [`Init] ++ "private def k1Impl (_ : Nat) : Nat := 0
@[implemented_by k1Impl] private def k1Helper (n : Nat) : Nat := n
public def MitosGate.DecideList.plantedK1 (n : Nat) : Nat := k1Helper n
"⟩

def k2 : Planted := ⟨`PlantedK2, plantedHeader [`Init] ++
  "private theorem MitosGate.DecideList.plantedK2 : (2 : Nat) = 2 := sorry\n"⟩

def k3 : Planted := ⟨`PlantedK3, plantedHeader [`Init] ++ "@[extern \"mitos_k3\"] public def k3Ext (n : Nat) : Nat := n
public def MitosGate.DecideList.plantedK3 (n : Nat) : Nat := k3Ext n
"⟩

def k4 : Planted := ⟨`PlantedK4, plantedHeader [`Init] ++ "public def MitosGate.DecideList.plantedK4Init : IO Nat := pure 1
@[init MitosGate.DecideList.plantedK4Init] public opaque MitosGate.DecideList.plantedK4 : Nat
"⟩

def k5 : Planted := ⟨`PlantedK5, plantedHeader [`Init] ++
  "public theorem MitosGate.DecideList.plantedK5 : (5 : Nat) = 5 := sorry\n"⟩

def k6 : Planted := ⟨`PlantedK6, plantedHeader [`Init] ++ "private def k6Impl (_ : Nat) : Nat := 0
@[implemented_by k6Impl] private def k6Inner (n : Nat) : Nat := n
public def k6Fast (n : Nat) : Nat := k6Inner n
public def MitosGate.DecideList.plantedK6 (n : Nat) : Nat := n
@[csimp] public theorem k6Swap : @MitosGate.DecideList.plantedK6 = @k6Fast := by
  funext n
  rfl
"⟩

def k7 : Planted := ⟨`PlantedK7, plantedHeader [`Init] ++
  "private partial def MitosGate.DecideList.plantedK7 (n : Nat) : Nat := MitosGate.DecideList.plantedK7 n
public def MitosGate.DecideList.useK7 (n : Nat) : Nat := MitosGate.DecideList.plantedK7 n
"⟩

/-- `k1` under `MitosGate.CodeAudit`, the search that the audits share. -/
def k8 : Planted := ⟨`PlantedK8, plantedHeader [`Init] ++ "private def k8Impl (_ : Nat) : Nat := 0
@[implemented_by k8Impl] private def k8Helper (n : Nat) : Nat := n
public def MitosGate.CodeAudit.plantedK8 (n : Nat) : Nat := k8Helper n
"⟩

/-- `k2` under `MitosGate.CheatsRun`, a root whose theorems the audit of `CheatsRun` scans. -/
def k9 : Planted := ⟨`PlantedK9, plantedHeader [`Init] ++
  "private theorem MitosGate.CheatsRun.plantedK9 : (9 : Nat) = 9 := sorry\n"⟩

/-- `k2` under `MitosGate.Sandbox`, whose theorems the audit of `Sandbox` scans. -/
def k10 : Planted := ⟨`PlantedK10, plantedHeader [`Init] ++
  "private theorem MitosGate.Sandbox.plantedK10 : (10 : Nat) = 10 := sorry\n"⟩

/-- `k2` under `MitosGate.Worker`, one of the roots whose theorems the audit of `Worker` scans. -/
def k11 : Planted := ⟨`PlantedK11, plantedHeader [`Init] ++
  "private theorem MitosGate.Worker.plantedK11 : (11 : Nat) = 11 := sorry\n"⟩

/-- An audit that `table` does not list. -/
def extra : Planted := ⟨`PlantedExtra, plantedHeader [`MitosGate.AuditView] ++
  "public def MitosGate.Planted.Extra.audit (_ : MitosGate.AuditView.PrivateView) : Lean.CoreM Unit :=
  pure ()
"⟩

/-- Audits in other forms, and two definitions that are not audits. -/
def forms : Planted := ⟨`PlantedForms, plantedHeader [`MitosGate.AuditView] ++ "namespace MitosGate.Planted
open MitosGate.AuditView Lean
public abbrev AuditFn := PrivateView → CoreM Unit
public def aliasAudit : AuditFn := fun _ => pure ()
@[expose] public def View := PrivateView
public def viewAliasAudit (_ : View) : CoreM Unit := pure ()
public def punitAudit (_ : PrivateView) : CoreM PUnit := pure ()
public def defaultedBefore (_n : Nat := 0) (_ : PrivateView) : CoreM Unit := pure ()
public structure Holder where
  view : PrivateView
public def notAnAudit (_n : Nat) : CoreM Unit := pure ()
end MitosGate.Planted
"⟩

/-- An initializer, which `lean` would run before a probe's `#eval`. -/
def initializer : Planted := ⟨`PlantedInit, plantedHeader [`Init] ++
  "namespace MitosGate.Planted
public initialize plantedRef : IO.Ref Nat ← IO.mkRef 0
end MitosGate.Planted
"⟩

/-- Modules of each kind of `MitosGate.AuditRun.Link`, with the link each must give. The second calls
the compiled code of a module that it does not import. The attributes are written in other ways than
`@[..]` before a public definition. `PlantedConstant` has none: Lean runs it when the program starts. -/
def linked : List (Planted × MitosGate.AuditRun.Link) :=
  [ (⟨`PlantedExport, plantedHeader [`Init] ++ "private def swapped (n : Nat) : Nat := n
attribute [export lean_nat_gcd] swapped
"⟩, ⟨.export, `PlantedExport, `swapped, ["lean_nat_gcd"]⟩),
    (⟨`PlantedExtern, plantedHeader [`Init] ++ "@[inline,
  extern \"lp_mitos_MitosGate_Accept_f\"] private opaque reached (n : Nat) : Nat
"⟩, ⟨.extern, `PlantedExtern, `reached, ["all lp_mitos_MitosGate_Accept_f"]⟩),
    (⟨`PlantedStart, plantedHeader [`Init] ++ "initialize IO.println \"planted\"\n"⟩,
      ⟨.init, `PlantedStart, .anonymous, []⟩),
    (⟨`PlantedBuiltin, plantedHeader [`Init] ++ "builtin_initialize IO.println \"planted\"\n"⟩,
      ⟨.init, `PlantedBuiltin, .anonymous, []⟩),
    (⟨`PlantedConstant, plantedHeader [`Init] ++ "public def planted : Unit :=
  unsafe (unsafeBaseIO (discard (IO.println \"planted\").toBaseIO))
"⟩, ⟨.unsafe, `PlantedConstant, `planted, ["unsafeBaseIO"]⟩),
    (⟨`PlantedBorrowed, plantedHeader [`Init] ++
        "@[implemented_by ptrAddrUnsafe] private opaque act {α : Type u} (a : @& α) : USize\n"⟩,
      ⟨.unsafe, `PlantedBorrowed, `act, ["ptrAddrUnsafe"]⟩),
    (⟨`PlantedUnsafe, plantedHeader [`Init] ++ "unsafe def own (n : Nat) : Nat := n\n"⟩,
      ⟨.unsafe, `PlantedUnsafe, `own, []⟩),
    (⟨`PlantedGenerated, plantedHeader [`Init] ++ "unsafe def f._unsafe_rec : Unit :=
  unsafeBaseIO (discard (IO.println \"planted\").toBaseIO)
"⟩, ⟨.unsafe, `PlantedGenerated, `f._unsafe_rec, ["unsafeBaseIO"]⟩),
    (⟨`PlantedAxiom, plantedHeader [`Init] ++ "private axiom bad._unsafe_rec : Unit = ST.Internal.Void IO.RealWorld
def act (s : ST.Internal.Void IO.RealWorld) : Nat :=
  match (do IO.println \"planted\"; return 0 : IO Nat) s with | .ok n _ => n | .error .. => 1
public def planted : Nat := act (cast bad._unsafe_rec ())
"⟩, ⟨.unsafe, `PlantedAxiom, `bad._unsafe_rec, []⟩),
    (⟨`PlantedSorry, plantedHeader [`Init] ++ "set_option warn.sorry false
theorem bad : Unit = ST.Internal.Void IO.RealWorld := sorry
"⟩, ⟨.unsafe, `PlantedSorry, `bad, ["sorryAx"]⟩) ]

/-- The text of a child that prints the links of a planted module. -/
def linkProbe (planted : Name) : String :=
  "import MitosGate.AuditRun\nimport MitosGate.Manifests\n\n#eval show IO Unit from do\n" ++
    s!"  let env := (← MitosGate.Manifests.importRoot `{planted}).env\n" ++
    s!"  for l in ← MitosGate.AuditRun.linksOf (fun m => pure (m == `{planted})) env do\n" ++
    "    IO.println ((repr l).pretty 1000)\n"

/-- `m` is a module of this repository: none of the toolchain or a pinned package has its name, or a
source folder holds its file. A folder here may be called `Mathlib`. -/
def ours (root : FilePath) (m : Name) : IO Bool := do
  if !MitosGate.Workflow.UnitCache.pinned m then return true
  MitosGate.Workflow.Units.sources.anyM fun d => (Lean.modToFilePath (root / d) m "lean").pathExists

/-- An audit that throws. -/
def throws : Planted := ⟨`PlantedThrows, plantedHeader [`MitosGate.AuditView] ++
  "public def MitosGate.Planted.Throws.audit (_ : MitosGate.AuditView.PrivateView) : Lean.CoreM Unit :=
  throwError \"planted\"
"⟩

def plantedModules : List Planted :=
  [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, extra, forms, initializer, throws] ++ linked.map (·.1)

/-- A planted case of an audit: the case's name, the planted module, the audit and its module, and
the one error line it must give (`errorMatches`, with its `$`). -/
structure Case where
  name : String
  planted : Name
  audit : Name
  auditModule : Name
  parts : List String

def suites : Name := `MitosGate.SuitesAudit.audit

def mayRun (who what : String) : List String :=
  [s!"SuitesAudit: {who} may run other code than its definition: [{what}]"]

def cases : List Case :=
  [ ⟨"privateImplementedBy", `PlantedK1, suites, `MitosGate.SuitesAudit,
      mayRun "_private.PlantedK1.0.k1Helper" "implemented_by _private.PlantedK1.0.k1Impl"⟩,
    ⟨"privateSorryTheorem", `PlantedK2, suites, `MitosGate.SuitesAudit,
      ["SuitesAudit: _private.PlantedK2.0.MitosGate.DecideList.plantedK2 depends on non-standard axiom sorryAx"]⟩,
    ⟨"externBehindAHiddenBody", `PlantedK3, suites, `MitosGate.SuitesAudit, mayRun "k3Ext" "extern"⟩,
    ⟨"anInitOnAPublicOpaque", `PlantedK4, suites, `MitosGate.SuitesAudit,
      mayRun "MitosGate.DecideList.plantedK4" "init"⟩,
    ⟨"anImportedSorryTheoremUnderAKindScan", `PlantedK5, `MitosGate.CheatsFixture.audit,
      `MitosGate.CheatsFixture, ["MitosGate.DecideList.plantedK5 depends on the axiom sorryAx"]⟩,
    ⟨"privateSorryTheoremUnderCheatsFixture", `PlantedK2, `MitosGate.CheatsFixture.audit,
      `MitosGate.CheatsFixture,
      ["_private.PlantedK2.0.MitosGate.DecideList.plantedK2 depends on the axiom sorryAx"]⟩,
    ⟨"privateSorryTheoremUnderCheatsRun", `PlantedK9, `MitosGate.CheatsRun.audit,
      `MitosGate.CheatsRun,
      ["_private.PlantedK9.0.MitosGate.CheatsRun.plantedK9 depends on the axiom sorryAx"]⟩,
    ⟨"privateSorryTheoremUnderSandbox", `PlantedK10, `MitosGate.Sandbox.audit, `MitosGate.Sandbox,
      ["_private.PlantedK10.0.MitosGate.Sandbox.plantedK10 depends on the axiom sorryAx"]⟩,
    ⟨"privateSorryTheoremUnderWorker", `PlantedK11, `MitosGate.Worker.audit, `MitosGate.Worker,
      ["_private.PlantedK11.0.MitosGate.Worker.plantedK11 depends on the axiom sorryAx"]⟩,
    ⟨"csimpTargetWithAPrivateCallee", `PlantedK6, suites, `MitosGate.SuitesAudit,
      mayRun "_private.PlantedK6.0.k6Inner" "implemented_by _private.PlantedK6.0.k6Impl"⟩,
    ⟨"privatePartialCallee", `PlantedK7, suites, `MitosGate.SuitesAudit,
      mayRun "_private.PlantedK7.0.MitosGate.DecideList.plantedK7._unsafe_rec"
        "the body of a partial definition"⟩,
    ⟨"theSharedSearchIsAudited", `PlantedK8, suites, `MitosGate.SuitesAudit,
      mayRun "_private.PlantedK8.0.k8Helper" "implemented_by _private.PlantedK8.0.k8Impl"⟩ ]

/-- The text of a child that runs discovery on a planted module, as the suite runs it on the gate,
and prints each audit that `table` does not list and each initializer. -/
def discoveryProbe (planted : Name) : String :=
  "import MitosGate.AuditRun\nimport MitosGate.Manifests\n\n#eval show IO Unit from do\n" ++
    s!"  let es ← MitosGate.AuditRun.entries (MitosGate.AuditRun.gateRoots ++ [`{planted}])\n" ++
    s!"    (← MitosGate.Manifests.importRoot `{planted}).env\n" ++
    "  for n in ((MitosGate.AuditRun.auditsOf es).map (·.1)).removeAll MitosGate.AuditRun.table do\n" ++
    "    IO.println s!\"audit {n}\"\n" ++
    "  for n in MitosGate.AuditRun.initializersOf es do IO.println s!\"init {n}\"\n"

/-- The lines of a discovery child that start with `tag` and a space, without that prefix. -/
def tagged (tag : String) (stdout : String) : List String :=
  (stdout.splitOn "\n").filterMap fun l =>
    if l.startsWith (tag ++ " ") then some (l.drop (tag.length + 1)).toString else none

def outText (out : IO.Process.Output) : String := s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

/-- The environment of one program, imported at the private level without extensions. The test
driver's is the one it imported to load its suites (`Context.program`), since Lean keeps every
import in memory until the process ends; `Main` is imported here. -/
def programEnv (ctx : Context) (root : Name) : IO Environment :=
  if root == `MitosGateTest.Main then
    match ctx.program with
    | some env => pure env
    | none => throw <| IO.userError "the driver gave no environment of MitosGateTest.Main"
  else return (← ctx.importing (MitosGate.Manifests.importRoot root)).env

/-- The modules that `env` holds of `mods`. -/
def holds (env : Environment) (mods : List Name) : List Name :=
  mods.filter env.header.moduleNames.contains

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let envs ← try
      pure (some (← discoveryRoots.mapM fun r => do
        let env ← programEnv ctx r
        return (r, env, ← entries gateRoots env)))
    catch e => do
      expect "discovery imports Main and MitosGateTest.Main" false (toString e)
      pure none
  let some envs := envs | return
  let want := `MitosGateTest.Main :: ctx.discovered
  let held := envs.find? (·.1 == `MitosGateTest.Main) |>.map fun (_, env, _) => holds env want
  expect "the test driver's environment holds MitosGateTest.Main and every suite it loaded"
    (!ctx.discovered.isEmpty && held == some want) s!"holds {held} of {want}"
  let discovered := envs.map fun (r, _, es) => (r, es)
  let perRoot := discovered.map fun (r, es) => (r, auditsOf es)
  let found := (perRoot.flatMap (·.2)).eraseDups
  let names := found.map (·.1)
  let rootsMatch := expectedAudits.length == perRoot.length &&
    (expectedAudits.zip perRoot).all fun ((r, want), (r', got)) => r == r' && sameSet want got
  expect "discoveryFindsExactlyTheTable"
    ((names.removeAll table).isEmpty && (table.removeAll names).isEmpty && rootsMatch)
    s!"not in table: {names.removeAll table}; in table, not found: {table.removeAll names}; per program: {perRoot}"
  let inits := discovered.map fun (r, es) =>
    (r, (es.filter (·.runsAtImport)).map fun e => (e.module, e.name))
  let expected : List (Name × List (Name × Name)) :=
    [(`Main, []), (`MitosGateTest.Main, [(`MitosGateTest.Suite, ``MitosGateTest.suiteTag)])]
  expect "noGateInitializer" (inits == expected) s!"got {inits}; expected {expected}"
  for (r, env, _) in envs do
    let want := if r == `Main then links else testLinks
    let got ← linksOf (ours root) env
    let show_ (ls : List Link) := ls.map fun l => (repr l).pretty 1000
    expect s!"{r} has only the listed links" (linksOk want got)
      s!"not in the list: {show_ (got.diff want)}; in the list, not found: {show_ (want.diff got)}"
  expect "aMissingAuditFails"
    ((table ++ [`MitosGate.Planted.Gone.audit]).removeAll names == [`MitosGate.Planted.Gone.audit])
    s!"{(table ++ [`MitosGate.Planted.Gone.audit]).removeAll names}"
  IO.FS.withTempDir fun tmp => do
    Workspace.writeFile tmp "gate/Mathlib/Planted.lean" ""
    expectEq "a file here named as one of a pinned package is of this repository"
      (← [`Mathlib.Planted, `Mathlib.Other, `MitosTable].mapM fun m => ours tmp m) [true, false, true]
    let file := tmp / "Probe.lean"
    for fn in table do
      match found.lookup fn with
      | none => expect s!"everyTableAuditPassesOnTheGate: {fn}" false "discovery did not find it"
      | some m =>
        IO.FS.writeFile file ("\n".intercalate (probeLines [m] fn) ++ "\n")
        let out ← elaborate root file
        expect s!"everyTableAuditPassesOnTheGate: {fn}" (judge fn out.exitCode out.stdout) (outText out)
    let out ← elaborate root (root / "gate-test" / "probes" / "YamlGuards.lean")
    expect "yamlGuardsPass" (out.exitCode == 0 && out.stdout == "yaml guards passed\n") (outText out)
    IO.FS.writeFile file ("\n".intercalate (["module", "", s!"meta import MitosGate.SuitesAudit"] ++
      probeLines [] suites) ++ "\n")
    let out ← elaborate root file
    expect "aModuleTriggerIsRefused"
      (failsWithOne out [MitosGate.AuditView.Refusal.render .moduleHeader] true) (outText out)
    IO.FS.writeFile file ("import MitosGate.SuitesAudit\n\n#eval show Lean.CoreM Unit from do\n" ++
      "  Lean.setEnv (← Lean.importModules #[{ module := `MitosGate.SuitesAudit }] {})\n" ++
      s!"  discard <| {suites} (← MitosGate.AuditView.PrivateView.current)\n")
    let out ← elaborate root file
    expect "anEnvironmentWithoutExtensionsIsRefused"
      (failsWithOne out [MitosGate.AuditView.Refusal.render .noExtensions] true) (outText out)
    let dir := tmp / "planted"
    IO.FS.createDirAll dir
    for p in plantedModules do
      IO.FS.writeFile (dir / s!"{p.module}.lean") p.text
      let out ← Workspace.runProc "lean"
        #["-R", dir.toString, "-o", (dir / s!"{p.module}.olean").toString, (dir / s!"{p.module}.lean").toString]
        (some root) (timeoutMs := some leanTimeoutMs)
      expect s!"the planted module {p.module} compiles" (out.exitCode == 0) (outText out)
    let leanPath := s!"{dir}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    let withPlanted (text : String) : IO IO.Process.Output := do
      IO.FS.writeFile file text
      Workspace.runProc "lean" #[file.toString] (some root) (env := #[("LEAN_PATH", some leanPath)])
        (timeoutMs := some leanTimeoutMs)
    for c in cases do
      let out ← withPlanted ("\n".intercalate (probeLines [c.auditModule, c.planted] c.audit) ++ "\n")
      expect c.name (failsWithOne out c.parts true) (outText out)
    let out ← withPlanted (discoveryProbe `PlantedExtra)
    expect "anUnlistedAuditFails"
      (out.exitCode == 0 && tagged "audit" out.stdout == ["MitosGate.Planted.Extra.audit"]) (outText out)
    let out ← withPlanted (discoveryProbe `PlantedForms)
    let unlisted := tagged "audit" out.stdout
    expect "anAuditInAnotherFormIsFound"
      (out.exitCode == 0 &&
        ["aliasAudit", "viewAliasAudit", "punitAudit", "defaultedBefore", "Holder.mk"].all
          (fun n => unlisted.contains s!"MitosGate.Planted.{n}") &&
        !unlisted.contains "MitosGate.Planted.notAnAudit")
      (outText out)
    let out ← withPlanted (discoveryProbe `PlantedInit)
    expect "aGateInitializerFails"
      (out.exitCode == 0 && (tagged "init" out.stdout).contains "MitosGate.Planted.plantedRef")
      (outText out)
    for (p, l) in linked do
      let out ← withPlanted (linkProbe p.module)
      expect s!"the link of {p.module} is found"
        (out.exitCode == 0 && out.stdout == (repr l).pretty 1000 ++ "\n") (outText out)
      expect s!"the link of {p.module} is in no list" (!testLinks.contains l)
    let fn := `MitosGate.Planted.Throws.audit
    let out ← withPlanted ("\n".intercalate (probeLines [`PlantedThrows] fn) ++ "\n")
    expect "anAuditThatThrowsFails" (!judge fn out.exitCode out.stdout && failsWithOne out ["planted"] true)
      (outText out)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Audits
