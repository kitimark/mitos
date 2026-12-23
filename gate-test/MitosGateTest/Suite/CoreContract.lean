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
implementation and the proofs one module, `Mitos.Proofs.Correct`, whose programs are stubs. The
comparator compares only their types. The `sorry` case is the control: its statement and its programs
match the Challenge, so the comparator gets as far as its axioms. CI's core lane judges the real proofs.

Like the other suites that build, it needs `bwrap`, `lake` and core's built packages.
-/

namespace MitosGateTest.Suite.CoreContract

open MitosGate MitosGate.CoreContract
open Accept (Outcome)
open System (FilePath)

def solution (imports before statement proof : String) : String :=
  s!"module\n\n{imports}\n@[expose] public section\n\n{before}
def Mitos.Impl.resolve : Mitos.Resolver := fun _ => ⟨[], []⟩
def Mitos.Impl.impact : List Mitos.Edge → String → List String := fun _ _ => []

theorem Mitos.Proofs.correct : {statement} := {proof}\n"

def specImport : String := "public import Mitos.Core.Spec.Obligation\n"

def approved : String := "Mitos.Spec.Correct ⟨Mitos.Impl.resolve, Mitos.Impl.impact⟩"

structure Case where
  name     : String
  solution : String
  expect   : Outcome
  contract : Contract := resolver
  /-- The comparator's error, so that a case cannot pass on another failure. -/
  error    : String

def unproved : String := solution specImport "" approved "sorry"

def statementDiffers : String :=
  "Challenge and solution theorem statement do not match: 'Mitos.Proofs.correct'"

def cases : List Case :=
  [ { name := "the approved statement, proved with sorry"
      solution := unproved, expect := .failed .illegalAxiom
      error := "Illegal axiom detected: 'sorryAx'" },
    { name := "a weaker theorem under the approved name"
      solution := solution specImport "" "True" "trivial", expect := .failed .statement
      error := statementDiffers },
    { name := "Mitos.Spec.Correct redefined as True"
      solution := solution "public import Mitos.Core.Spec.Resolve\n"
        "structure Mitos.Spec.Programs where
  resolve : Mitos.Resolver
  impact  : List Mitos.Edge → String → List String
def Mitos.Spec.Correct (_ : Mitos.Spec.Programs) : Prop := True\n" approved "trivial"
      expect := .failed .statement
      error := "Const does not match between challenge and target 'Mitos.Spec.Correct'" },
    { name := "a macro that turns the statement into True"
      solution := solution specImport
        "macro_rules | `(Mitos.Spec.Correct $_) => `(True)\n" approved "trivial"
      expect := .failed .statement, error := statementDiffers },
    { name := "a goal of the contract that core does not prove"
      solution := unproved, expect := .failed .missingConst
      contract := { resolver with decls := resolver.decls ++ [.goal "Mitos.Proofs.extra" "_root_.True"] }
      error := "Constant Mitos.Proofs.extra not found in environment." } ]

/-- Run the comparator as `mitos-gate core` does, with core's packages mounted read-only. -/
def judge (packages core : FilePath) (c : Contract) : IO (Outcome × String) := do
  let r ← runOutput "bwrap" (#["--dev-bind", "/", "/",
    "--ro-bind", packages.toString, (core / ".lake" / "packages").toString, "--unshare-net", "--",
    "lake"] ++ comparatorArgs c false) (some core)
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

def run (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun tmp => do
  let packages ← IO.FS.realPath (ctx.root / "core" / ".lake" / "packages")
  let core := tmp / "core"
  prepare ctx.root core
  let proofs := core / "Mitos" / "Proofs"
  IO.FS.createDirAll proofs
  for c in cases do
    IO.FS.writeFile (proofs / "Correct.lean") c.solution
    write core [c.contract]
    let (outcome, out) ← judge packages core c.contract
    expect s!"refused: {c.name}" (outcome == c.expect && Workspace.has out c.error) out
  IO.FS.writeFile (proofs / "Correct.lean") unproved
  write core [resolver]
  IO.FS.removeFile (core / sourcePath resolver.challenge)
  let (outcome, out) ← judge packages core resolver
  expect "refused: no generated Challenge" (outcome == .failed .noJudgment &&
    Workspace.has out "no such file or directory" && Workspace.has out "- Challenge.Core\n") out
  let stale := core / sourcePath "Challenge.Stale"
  IO.FS.writeFile stale ""
  write core [resolver]
  expect "writing the contracts removes an earlier run's Challenge" (!(← stale.pathExists))

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CoreContract
