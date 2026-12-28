module

public import MitosGate.CheatsRun
public import MitosGate.CoreContract
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Solutions that `mitos-gate core` must refuse, each judged by the sandboxed `lake comparator` in a copy
of core's spec. The copy has the generated files and arguments of the command, and in place of the
implementation and the proofs one module, `Mitos.Proofs.Rules`, whose programs are stubs. The
comparator compares only their types. The `sorry` case is the control: its statement and its programs
match the Challenge, so the comparator gets as far as its axioms. CI's core lane judges the real proofs.

The same copy shows that the command reports an `Obligation` of the spec that no component answers.

Like the other suites that build, it needs `bwrap`, `lake` and core's built packages.
-/

namespace MitosGateTest.Suite.CoreContract

open MitosGate MitosGate.CoreContract
open Accept (Outcome)
open System (FilePath)

def solution (imports before statement proof : String) : String :=
  s!"module\n\n{imports}\n@[expose] public section\n\n{before}
def Mitos.Impl.Rules.resolve : Mitos.Rules.Resolver := fun _ _ _ => []
def Mitos.Impl.Rules.edges : Mitos.Rules.Table → Mitos.Rules.Scan → List Mitos.Rules.Edge := fun _ _ => []
def Mitos.Impl.Rules.impact : Mitos.Rules.Impact := fun _ _ _ _ => []

theorem Mitos.Proofs.rules_correct : {statement} := {proof}\n"

def specImport : String := "public import Mitos.Core.Spec.Rules.Obligation\n"

def approved : String := 
  "Mitos.Rules.Correct ⟨Mitos.Impl.Rules.resolve, Mitos.Impl.Rules.edges, Mitos.Impl.Rules.impact⟩"

structure Case where
  name     : String
  solution : String
  expect   : Outcome
  contract : Contract := rules
  /-- The comparator's error, so that a case cannot pass on another failure. -/
  error    : String

def unproved : String := solution specImport "" approved "sorry"

def statementDiffers : String :=
  "Challenge and solution theorem statement do not match: 'Mitos.Proofs.rules_correct'"

def cases : List Case :=
  [ { name := "the approved statement, proved with sorry"
      solution := unproved, expect := .failed .illegalAxiom
      error := "Illegal axiom detected: 'sorryAx'" },
    { name := "a weaker theorem under the approved name"
      solution := solution specImport "" "True" "trivial", expect := .failed .statement
      error := statementDiffers },
    { name := "Mitos.Rules.Correct redefined as True"
      solution := solution "public import Mitos.Core.Spec.Rules\n"
        "structure Mitos.Rules.Programs where
  resolve : Mitos.Rules.Resolver
  edges   : Mitos.Rules.Table → Mitos.Rules.Scan → List Mitos.Rules.Edge
  impact  : Mitos.Rules.Impact
def Mitos.Rules.Correct (_ : Mitos.Rules.Programs) : Prop := True\n" approved "trivial"
      expect := .failed .statement
      error := "Const does not match between challenge and target 'Mitos.Rules.Correct'" },
    { name := "a macro that turns the statement into True"
      solution := solution specImport
        "macro_rules | `(Mitos.Rules.Correct $_) => `(True)\n" approved "trivial"
      expect := .failed .statement, error := statementDiffers },
    { name := "a goal of the contract that core does not prove"
      solution := unproved, expect := .failed .missingConst
      contract := { rules with decls := rules.decls ++ [.goal "Mitos.Proofs.extra" "_root_.True"] }
      error := "Constant Mitos.Proofs.extra not found in environment." } ]

/-- Run Lake in the copy, with core's packages mounted read-only. -/
def lake (packages core : FilePath) (args : Array String) : IO IO.Process.Output :=
  runOutput "bwrap" (#["--dev-bind", "/", "/",
    "--ro-bind", packages.toString, (core / ".lake" / "packages").toString, "--unshare-net", "--",
    "lake"] ++ args) (some core)

/-- Run the comparator as `mitos-gate core` does. -/
def judge (packages core : FilePath) (c : Contract) : IO (Outcome × String) := do
  let r ← lake packages core (comparatorArgs c false)
  return (Outcome.parse r.exitCode ⟨r.stdout, r.stderr⟩, r.stdout ++ r.stderr)

/-- A copy of core's spec, with what the checkout has built of it. -/
def prepare (root core : FilePath) : IO Unit := do
  MitosGate.copyFile (root / "lean-toolchain") (core / "lean-toolchain")
  for file in ["lakefile.toml", "lake-manifest.json", "Mitos/Core.lean"] do
    MitosGate.copyFile (root / "core" / file) (core / file)
  CheatsRun.copyTree (root / "core" / "Mitos" / "Core") (core / "Mitos" / "Core")
  IO.FS.createDirAll (core / ".lake" / "packages")
  for dir in ["lib/lean/Mitos/Core", "ir/Mitos/Core"] do
    let built := root / "core" / ".lake" / "build" / dir
    if ← built.isDir then CheatsRun.copyTree built (core / ".lake" / "build" / dir)

def noContract (obligation : String) : String :=
  s!"{obligation} has no contract: add one to MitosGate.CoreContract, or list it as pending with its issue"

/-- The problems that the command finds in the copy, before and after a change that leaves an
obligation with no component. -/
def specCases (packages core : FilePath) : CheckM Unit := do
  let check (name : String) (cs : List Component) (waiting : List SpecObligations.Pending)
      (want : List String) : CheckM Unit := do
    let found ← specProblems core cs waiting (lake packages core)
    expect name (found == want) (toString found)
  check "the spec's obligations are all judged or pending" components pending []
  for c in components do
    check s!"reported: the entry of {c.spec} is removed" (components.filter (·.spec != c.spec)) pending
      [noContract c.obligation]
    let waiting : SpecObligations.Pending := { obligation := c.obligation, issue := 1 }
    check s!"accounted for: {c.obligation} is pending and has no entry"
      (components.filter (·.spec != c.spec)) (waiting :: pending) []
    check s!"reported: {c.obligation} is pending and has an entry" components (waiting :: pending)
      [s!"{c.obligation} is pending (#1), but a contract judges it: take it off the list"]
  let added := core / "Mitos" / "Core" / "Spec" / "Added.lean"
  for (kind, scope, shown) in [("a public", "public section", "Mitos.Added.Obligation"),
      ("a private", "", "_private.Mitos.Core.Spec.Added.0.Mitos.Added.Obligation")] do
    IO.FS.writeFile added s!"module\n\n{scope}\n\ninductive Mitos.Added.Obligation where\n  | one\n"
    check s!"reported: {kind} obligation that a new spec file adds" components pending [noContract shown]
  for o in (components.map (·.obligation)) ++ pending.map (·.obligation) do
    IO.FS.writeFile added s!"module\n\npublic inductive {o} where\n  | one\n"
    check s!"reported: a new spec file declares another {o}" components pending
      [s!"{o} is declared by more than one spec module, and a contract judges only one of them"]
  IO.FS.writeFile added "module\n\nexample : False := trivial\n"
  let failed ← try
      discard <| specProblems core components pending (lake packages core)
      pure ""
    catch e => pure (toString e)
  expect "refused: a spec that does not build" (Workspace.has failed "the spec does not build") failed
  IO.FS.removeFile added
  -- The comparator's answer is given here, so only the spec's obligations decide the exit code.
  let accepting (args : Array String) : IO IO.Process.Output :=
    if args[0]? == some "comparator" then
      return { exitCode := 0, stdout := "Your solution is okay!\n", stderr := "" }
    else lake packages core args
  expect "exit 0 when every obligation is judged or pending"
    ((← judgeAll core components pending false accepting) == 0)
  expect "exit 1 when the comparator accepts and an obligation has no contract"
    ((← judgeAll core (components.drop 1) pending false accepting) == 1)

def run (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun tmp => do
  let packages ← IO.FS.realPath (ctx.root / "core" / ".lake" / "packages")
  let core := tmp / "core"
  prepare ctx.root core
  specCases packages core
  let proofs := core / "Mitos" / "Proofs"
  IO.FS.createDirAll proofs
  for c in cases do
    IO.FS.writeFile (proofs / "Rules.lean") c.solution
    write core [c.contract]
    let (outcome, out) ← judge packages core c.contract
    expect s!"refused: {c.name}" (outcome == c.expect && Workspace.has out c.error) out
  IO.FS.writeFile (proofs / "Rules.lean") unproved
  -- `core/lakefile.toml` makes every warning in a Challenge an error, but for the one about its holes.
  let old := core / "Mitos" / "Core" / "Old.lean"
  let warns := { rules with
    imports := rules.imports ++ ["Mitos.Core.Old"]
    decls := rules.decls ++ [.goal "Mitos.Proofs.old" "_root_.Mitos.Old"] }
  write core [warns]
  for (what, header, attr, line, message) in [
      ("deprecated name", "", "@[deprecated \"unused\" (since := \"2026-12-23\")]\n", 14,
        "`Mitos.Old` has been deprecated"),
      ("deprecated import", "deprecated_module \"unused\" (since := \"2026-12-23\")\n\n", "", 4,
        "'Mitos.Core.Old' has been deprecated")] do
    IO.FS.writeFile old s!"module\n\n{header}{attr}public def Mitos.Old : Prop := True\n"
    let (outcome, out) ← judge packages core warns
    expect s!"refused: a Challenge that warns about a {what}"
      (outcome == .failed .noJudgment && Workspace.has out s!"error: .lake/challenge/Challenge/Rules.lean:{line}:" &&
        Workspace.has out message && !Workspace.has out "declaration uses") out
  IO.FS.removeFile old
  write core [rules]
  IO.FS.removeFile (core / sourcePath rules.challenge)
  let (outcome, out) ← judge packages core rules
  expect "refused: no generated Challenge" (outcome == .failed .noJudgment &&
    Workspace.has out "no such file or directory" && Workspace.has out "- Challenge.Rules\n") out
  let stale := core / sourcePath "Challenge.Stale"
  IO.FS.writeFile stale ""
  write core [rules]
  expect "writing the contracts removes an earlier run's Challenge" (!(← stale.pathExists))

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CoreContract
