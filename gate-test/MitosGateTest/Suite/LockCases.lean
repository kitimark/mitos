module

public import MitosGate.Lock
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
The lock's cases: which names of the fixtures of the library `LockFixtures` `MitosGate.Lock` lists
in `statements.lock`, the declaration ranges it reads to tell them apart, and its refusal of an
unlisted `partial` twin. `LockFixtures.Plain` and `LockFixtures.Meta` have no module header, and
`LockFixtures.Module` is a module, so the cases cover both kinds of file. Before the cases, the
suite checks that Lean compiled each fixture as the kind its cases are for (`kindProblem`), since
the cases alone pass on a `Module` compiled without its header.

The cases load each fixture in the driver's process with `Lock.importRoot`, as `lock` loads the
core, from the `LEAN_PATH` that `lake test` gives the driver, inside `Context.importing`, so no
other suite imports at the same time. `mitos-test` needs `LockFixtures`, so Lake builds a changed
fixture before the suite runs.
-/

namespace MitosGateTest.Suite.LockCases

open Lean MitosGate

def plainRoot : Name := `LockFixtures.Plain
def metaRoot : Name := `LockFixtures.Meta
def moduleRoot : Name := `LockFixtures.Module

/-- A fixture's root module, and whether its cases are for a module (`ModuleData.isModule`). -/
structure Fixture where
  root : Name
  isModule : Bool

def fixtures : List Fixture :=
  [{ root := plainRoot, isModule := false }, { root := metaRoot, isModule := false },
    { root := moduleRoot, isModule := true }]

/-- Whether Lean compiled `root` as a module, as the `ModuleData` of its `.olean` on the search
path records it, or `none` when there is no such file. -/
def isModuleOf (root : Name) : IO (Option Bool) := do
  let file ← findOLean root
  unless ← file.pathExists do return none
  let (data, _) ← readModuleData file
  return some data.isModule

/-- The problem with fixture `f` when Lean recorded `got` for its root, or `none`. -/
def kindProblem (f : Fixture) (got : Option Bool) : Option String :=
  match got with
  | none => some s!"{f.root} has no .olean on the search path"
  | some b =>
    if b = f.isModule then none
    else some s!"{f.root} was compiled with isModule {b}, and its cases are for isModule {f.isModule}"

theorem kindProblem_eq_none_iff {f : Fixture} {got : Option Bool} :
    kindProblem f got = none ↔ got = some f.isModule := by
  cases got <;> simp [kindProblem]

/-- Each fixture of `fs` with its kind problem, in the order of `fs`. -/
def kindFindings (fs : List Fixture := fixtures) : IO (List (Fixture × Option String)) := do
  initSearchPath (← findSysroot)
  fs.mapM fun f => return (f, kindProblem f (← isModuleOf f.root))

/-- Every lock case that fails, as a line of text; empty when all hold. -/
def findings : IO (List String) := do
  let priv (mod n : Name) : Name := mkPrivateNameCore mod n
  let errs ← IO.mkRef (#[] : Array String)
  let fail (msg : String) : IO Unit :=
    errs.modify (·.push msg)
  let checkListed (env : Environment) (n : Name) (want : Bool) : IO Unit := do
    if !env.contains n then
      fail s!"missing lock fixture {n}"
    else
      let got := Lock.nameListed env n
      if got != want then
        fail s!"nameListed {n} = {got}, expected {want}"

  let core ← Lock.importRoot plainRoot
  let fx := plainRoot
  let listed : List Name := [
    `MitosGate.LockFixture.match_foo,
    `MitosGate.LockFixture.proof_of_x,
    `MitosGate.LockFixture.proof_2,
    `MitosGate.LockFixture.proof_,
    `MitosGate.LockFixture.proof_2x,
    `MitosGate.LockFixture.early.eq_2,
    `MitosGate.LockFixture.early,
    `MitosGate.LockFixture.earlym.match_1.eq_1,
    `MitosGate.LockFixture.earlym,
    `MitosGate.LockFixture.nested,
    `MitosGate.LockFixture.equation,
    `MitosGate.LockFixture.equation.eq_of_id,
    `MitosGate.LockFixture.equation_true,
    `MitosGate.LockFixture.equation_def,
    `MitosGate.LockFixture.earlym.match_1.eq_of_id,
    `MitosGate.LockFixture.earlym.match_1.eq_def,
    `MitosGate.LockFixture.earlym.match_1.eq_unfold,
    `MitosGate.LockFixture.congrm.match_1.congr_eq_1,
    `MitosGate.LockFixture.congrm,
    `MitosGate.LockFixture.congrm_step,
    `MitosGate.LockFixture.Plain.rec,
    `MitosGate.LockFixture.Plain.sizeOf_spec,
    `MitosGate.LockFixture.Plain.noConfusionType,
    `MitosGate.LockFixture.Plain.ctorIdx,
    `MitosGate.LockFixture.Plain.ofNat_ctorIdx,
    `MitosGate.LockFixture.Plain.toCtorIdx,
    `MitosGate.LockFixture.Plain.ofNat,
    `MitosGate.LockFixture.Plain.ctorElim,
    `MitosGate.LockFixture.Plain.ctorElimType,
    `MitosGate.LockFixture.Plain.inj,
    `MitosGate.LockFixture.Plain.injEq,
    `MitosGate.LockFixture.Plain.repr,
    `MitosGate.LockFixture.Plain.decEq,
    `MitosGate.LockFixture.Plain.noConfusion,
    `MitosGate.LockFixture.Plain.casesOn,
    `MitosGate.LockFixture.Plain.recOn,
    `MitosGate.LockFixture.Plain.below,
    `MitosGate.LockFixture.Plain.brecOn,
    `MitosGate.LockFixture.Plain.congr_eq_1,
    `MitosGate.LockFixture.Plain.induct,
    `MitosGate.LockFixture.Plain.fun_cases,
    `MitosGate.LockFixture.Plain.eq_1,
    `MitosGate.LockFixture.Plain.match_1,
    `MitosGate.LockFixture.HiddenAx.inj,
    priv fx `MitosGate.LockFixture.privAx,
    `MitosGate.LockFixture._internalAx,
    `MitosGate.LockFixture.Color,
    `MitosGate.LockFixture.Color.red,
    `MitosGate.LockFixture.Color.green,
    `MitosGate.LockFixture.instDecidableEqColor,
    `MitosGate.LockFixture.instReprColor,
    `MitosGate.LockFixture.Tag,
    `MitosGate.LockFixture.Tag.a,
    `MitosGate.LockFixture.Tag.b,
    `MitosGate.LockFixture.Tag.c,
    `MitosGate.LockFixture.instDecidableEqTag,
    `MitosGate.LockFixture.Rel,
    `MitosGate.LockFixture.Rel.step,
    `MitosGate.LockFixture.Rel.trans,
    `MitosGate.LockFixture.Box,
    `MitosGate.LockFixture.Box.mk,
    `MitosGate.LockFixture.Box.val,
    `MitosGate.LockFixture.mutEven,
    `MitosGate.LockFixture.mutOdd,
    `MitosGate.LockFixture.mutEven_zero,
    `MitosGate.LockFixture.mutOdd_zero,
    `MitosGate.LockFixture.wfDown,
    `MitosGate.LockFixture.wfDown_zero,
    `MitosGate.LockFixture.withWhere,
    `MitosGate.LockFixture.withWhere.go,
    `MitosGate.LockFixture.withWhere_go_zero,
    `MitosGate.LockFixture.partLoop,
    `MitosGate.LockFixture.usesPrivPart
  ]
  for n in listed do
    checkListed core.env n true

  let unlisted : List Name := [
    `MitosGate.LockFixture.equation.eq_1,
    `MitosGate.LockFixture.equation.eq_def,
    `MitosGate.LockFixture.earlym.match_1,
    `MitosGate.LockFixture.nested.match_1_1,
    priv fx `MitosGate.LockFixture.privHelper,
    `MitosGate.LockFixture.Color.rec,
    `MitosGate.LockFixture.Color.casesOn,
    `MitosGate.LockFixture.Color.recOn,
    `MitosGate.LockFixture.Color.noConfusion,
    `MitosGate.LockFixture.Color.noConfusionType,
    `MitosGate.LockFixture.Color.ctorIdx,
    `MitosGate.LockFixture.Color.green.inj,
    `MitosGate.LockFixture.Color.green.injEq,
    `MitosGate.LockFixture.Color.green.sizeOf_spec,
    `MitosGate.LockFixture.instDecidableEqColor.decEq,
    `MitosGate.LockFixture.instReprColor.repr,
    `MitosGate.LockFixture.Tag.ctorIdx,
    `MitosGate.LockFixture.Tag.ofNat,
    `MitosGate.LockFixture.Tag.ofNat_ctorIdx,
    `MitosGate.LockFixture.Tag.ctorElim,
    `MitosGate.LockFixture.Tag.ctorElimType,
    `MitosGate.LockFixture.Rel.below,
    `MitosGate.LockFixture.Rel.below.step,
    `MitosGate.LockFixture.Rel.below.trans,
    `MitosGate.LockFixture.Rel.brecOn,
    `MitosGate.LockFixture.Box.rec,
    `MitosGate.LockFixture.Box.casesOn,
    `MitosGate.LockFixture.Box.noConfusion,
    `MitosGate.LockFixture.Box.mk.inj,
    `MitosGate.LockFixture.Box.mk.injEq,
    `MitosGate.LockFixture.Box.mk.sizeOf_spec,
    `MitosGate.LockFixture.mutEven.eq_1,
    `MitosGate.LockFixture.mutOdd.eq_1,
    `MitosGate.LockFixture.wfDown.eq_1,
    `MitosGate.LockFixture.withWhere.go.eq_1,
    `MitosGate.LockFixture.partLoop._unsafe_rec,
    priv fx `MitosGate.LockFixture.privPartLoop
  ]
  for n in unlisted do
    checkListed core.env n false

  let unlistedWhenPresent : List Name := [
    `MitosGate.LockFixture.congrm.match_1.congr_eq_2,
    `MitosGate.LockFixture.congrm.match_1.congr_eq_3,
    `MitosGate.LockFixture.Tag.toCtorIdx,
    `MitosGate.LockFixture.Tag.ctorIdx._impl,
    `MitosGate.LockFixture.Color.ctorIdx._impl
  ]
  for n in unlistedWhenPresent do
    if core.env.contains n then
      checkListed core.env n false

  let instName := `MitosGate.LockFixture.instDecidableEqColor
  let helperName := `MitosGate.LockFixture.instDecidableEqColor.decEq
  match declRangeExt.find? core.env instName, declRangeExt.find? core.env helperName with
  | some ri, some rh =>
    unless ri.range == rh.range && ri.selectionRange == rh.selectionRange do
      fail s!"expected deriving helper {helperName} to share span with {instName}"
    unless core.env.getModuleIdxFor? instName == core.env.getModuleIdxFor? helperName do
      fail s!"expected deriving helper {helperName} in same module as {instName}"
  | _, _ =>
    fail s!"expected declaration ranges on {instName} and {helperName}"

  let privPart := priv fx `MitosGate.LockFixture.privPartLoop
  match core.env.find? privPart with
  | none => fail s!"missing {privPart}"
  | some privPartCi =>
    unless privPartCi matches .opaqueInfo _ && Lock.blockedMeaning privPartCi do
      fail s!"expected derived partial opaque {privPart} to be blocked"
    let origins : NameMap Lock.Origin := ({} : NameMap Lock.Origin).insert privPart .spec
    match Lock.refOf core.env origins (Lock.nameListed core.env) (fun _ => false) {} privPart with
    | .error _ => pure ()
    | .ok _ => fail s!"expected unlisted derived partial opaque {privPart} to be refused"

  let metaCore ← Lock.importRoot metaRoot
  let metaAx := `MitosGate.LockFixtureMeta.Foo.inj
  let metaThm := `MitosGate.LockFixtureMeta.claim
  let crossMod := `Nat.crossModSameSpan
  unless (declRangeExt.find? metaCore.env metaAx).isNone do
    fail s!"expected {metaAx} to carry no declaration range"
  unless (declRangeExt.find? metaCore.env metaThm).isNone do
    fail s!"expected {metaThm} to carry no declaration range"
  checkListed metaCore.env metaAx true
  checkListed metaCore.env metaThm false
  match declRangeExt.find? metaCore.env `Nat, declRangeExt.find? metaCore.env crossMod with
  | some rn, some rc =>
    unless rn.range == rc.range && rn.selectionRange == rc.selectionRange do
      fail s!"expected {crossMod} to share span with Nat"
    unless metaCore.env.getModuleIdxFor? `Nat != metaCore.env.getModuleIdxFor? crossMod do
      fail s!"expected {crossMod} in a different module from Nat"
  | _, _ =>
    fail s!"expected declaration ranges on Nat and {crossMod}"
  checkListed metaCore.env crossMod true

  let modCore ← Lock.importRoot moduleRoot
  let fm := moduleRoot
  unless (declRangeExt.find? modCore.env `MitosGate.LockFixtureModule.pubDef).isSome do
    fail "expected module-system declaration range on pubDef"
  for n in [
    `MitosGate.LockFixtureModule.pubDef,
    `MitosGate.LockFixtureModule.pubHiddenDef,
    `MitosGate.LockFixtureModule.pubThm,
    `MitosGate.LockFixtureModule.ModColor,
    `MitosGate.LockFixtureModule.ModColor.red,
    `MitosGate.LockFixtureModule.ModColor.blue,
    `MitosGate.LockFixtureModule.instDecidableEqModColor,
    `MitosGate.LockFixtureModule.instReprModColor,
    `MitosGate.LockFixtureModule.pubAx,
    priv fm `MitosGate.LockFixtureModule.privModAx
  ] do
    checkListed modCore.env n true
  for n in [
    `MitosGate.LockFixtureModule.ModColor.rec,
    `MitosGate.LockFixtureModule.ModColor.ctorIdx,
    `MitosGate.LockFixtureModule.ModColor.ofNat,
    `MitosGate.LockFixtureModule.ModColor.ofNat_ctorIdx,
    `MitosGate.LockFixtureModule.instReprModColor.repr,
    priv fm `MitosGate.LockFixtureModule.privModDef
  ] do
    checkListed modCore.env n false

  return (← errs.get).toList

def run (ctx : Context) : CheckM Unit := do
  for (f, p) in ← kindFindings do
    expect s!"everyFixtureHasItsKind: {f.root} has isModule {f.isModule}" p.isNone (p.getD "")
  for (f, p) in ← kindFindings (fixtures.map fun f => { f with isModule := !f.isModule }) do
    expect s!"theOtherKindIsRefused: {f.root} listed with isModule {f.isModule}" p.isSome
      "no kind problem"
  let fs ← ctx.importing findings
  expect "lockCasesHold" fs.isEmpty s!"{fs.length} lock case violation(s): {"; ".intercalate fs}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockCases
