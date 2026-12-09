import MitosGate.Yaml

/-!
The guards of the YAML audit's machinery, `MitosGate.Yaml`: each runs a function of the audit on a
planted declaration or a forged entry and checks its answer, then restores the environment. The
suite `Audits` of `lake test` runs this file with `lean` and passes it only on exit 0 with
`yaml guards passed` alone on standard output.

This file has no module header, so Lean loads its imports with every private declaration and proof:
two guards read an imported theorem as a theorem, which a module sees as an axiom. No Lake library
holds it. It names the parser's declarations only through `MitosGate.Yaml.vendorFacts`, which the
seam file spells.
-/

namespace MitosGate.Yaml

section
open Lean MitosGate.CtorIdx

#eval show CoreM Unit from do
  let env ← getEnv
  let imported := vendorDecl env.allImportedModuleNames env.getModuleIdxFor?
  unless imported vendorFacts.sampleType && !imported ``Nat.add do
    throwError "audit guard: imported module ownership"
  let entry : Compiler.CSimp.Entry := ⟨`Foreign.source, `Foreign.target, `Unprefixed.proof⟩
  let other : Compiler.CSimp.Entry := ⟨`Other.source, `Other.target, vendorFacts.root ++ `unrelated⟩
  let entries := [(entry.fromDeclName, entry), (other.fromDeclName, other)]
  let owner (n : Name) : Option ModuleIdx := if n == entry.thmName then some (1 : Nat) else some (0 : Nat)
  let sources := vendorCSimpSources (vendorDecl #[`Init, vendorFacts.root ++ `Fixture] owner) entries
  unless sources == [entry.fromDeclName] do
    throwError "audit guard: csimp sources {sources}"
  let type := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
    (mkConst entry.fromDeclName) (mkConst entry.toDeclName)
  let c : ConstantVal := { name := entry.thmName, levelParams := [], type }
  let value := mkRawNatLit 0
  let d : DefinitionVal := { toConstantVal := c, value, hints := .opaque, safety := .safe }
  let o : OpaqueVal := { toConstantVal := c, value, isUnsafe := false }
  for info in [ConstantInfo.defnInfo d, .opaqueInfo o] do
    unless proofReasons entry info #[] == [s!"csimp {entry.thmName} is not a theorem"] do
      throwError "audit guard: csimp proof kind {info.name}"
  let proof : ConstantInfo := .thmInfo { toConstantVal := c, value }
  unless proofReasons entry proof (standardAxioms.toArray.push `Lean.ofReduceBool) ==
      [s!"csimp {entry.thmName} uses axiom {`Lean.ofReduceBool}"] do
    throwError "audit guard: csimp proof axioms"
  let p := ConstantInfo.defnInfo { d with safety := .partial }
  unless safetyReasons p false == ["partial without total companion"] && (safetyReasons p true).isEmpty do
    throwError "audit guard: partial companion"

end

private unsafe def auditEvil (_ : String) : Nat := 0

@[implemented_by auditEvil] private def auditHandWritten (_ : String) : Nat := 1

set_option genCtorIdx false in
private inductive AuditProbe where
  | a
  | b

private unsafe def AuditProbe.ctorIdx._impl (_ : AuditProbe) : Nat := 0

@[implemented_by AuditProbe.ctorIdx._impl] private def AuditProbe.ctorIdx : AuditProbe → Nat
  | .a => 0
  | .b => 1

private inductive AuditOk where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditReach where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditBody where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditKernel where
  | a
  | b

section
open Lean MitosGate.CtorIdx
#guard implMirrors
  (.forallE `x (mkConst ``AuditOk) (mkConst ``Nat) .default)
  (.lam `x (mkConst ``AuditOk)
    (mkApp2 (mkConst objTagNat [Level.succ .zero]) (mkConst ``AuditOk) (.bvar 0)) .default)
#guard !implMirrors
  (.forallE `x (mkConst ``AuditOk) (mkConst ``Nat) .default)
  (.lam `x (mkConst ``AuditOk) (mkRawNatLit 0) .default)
end

open Lean Elab Command in
private def elabAudit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e

open Lean Elab Command in
local elab "audit_tag_lookalike" : command => do
  unless (← getEnv).contains (.str .anonymous "getObjTagNat") do
    return
  elabAudit "set_option genCtorIdx false"
  elabAudit "private inductive AuditTag where\n  | a\n  | b"
  elabAudit "private unsafe def AuditTag.ctorIdx._impl (x : AuditTag) : Nat := getObjTagNat x"
  elabAudit "@[implemented_by AuditTag.ctorIdx._impl] private def AuditTag.ctorIdx : AuditTag → Nat\n  | .a => 0\n  | .b => 1"
  elabAudit "set_option genCtorIdx true"

audit_tag_lookalike

open Lean MitosGate.CtorIdx in
#eval show CoreM Unit from do
  let env ← getEnv
  let expect (n : Name) (want : List String) : CoreM Unit := do
    let got ← overrideReasons env n
    unless got == want do
      throwError "audit guard: {n} reasons {got}"
  expect vendorFacts.generatedCtorIdx []
  expect ``AuditOk.ctorIdx []
  expect ``auditHandWritten [s!"implemented_by {``auditEvil}"]
  expect ``AuditProbe.ctorIdx [s!"implemented_by {``AuditProbe.ctorIdx._impl}"]
  let some ind := isCtorIdxCore? env ``AuditOk.ctorIdx | throwError "audit guard: AuditOk.ctorIdx"
  let some (.defnInfo d) := env.find? ``AuditOk.ctorIdx | throwError "audit guard: AuditOk.ctorIdx"
  let ty := stripMData d.type
  unless kernelOk env ind ty (stripMData d.value) do
    throwError "audit guard: generated kernel rejected"
  unless !kernelOk env ind ty (litZero ind) do
    throwError "audit guard: literal kernel accepted"
  unless inPrelude env ``Nat.add do
    throwError "audit guard: Nat.add is not Init.Prelude"
  unless !inPrelude env vendorFacts.enumType do
    throwError "audit guard: {vendorFacts.enumType} is Init.Prelude"
  if inPrelude env objTagNat then
    let hits := (env.constants.toList.map Prod.fst).filter fun n =>
      (privateToUserName n).toString == "MitosGate.Yaml.AuditTag.ctorIdx"
    match hits with
    | [n] => expect n [s!"implemented_by {n.str "_impl"}"]
    | other => throwError "audit guard: tag lookalike names {other}"
    let expectNow (n : Name) (want : List String) : CoreM Unit := do
      let got ← overrideReasons (← getEnv) n
      unless got == want do
        throwError "audit guard: {n} reasons {got}"
    let forge (user : String) (badKernel badBody : Bool) : CoreM Name := do
      let some indName := (env.constants.toList.map Prod.fst).find? fun n =>
          (privateToUserName n).toString == user
        | throwError "audit guard: missing {user}"
      let some (.inductInfo info) := env.find? indName | throwError "audit guard: {user} is not inductive"
      let table ← match rawCtorIdx env info with
        | .ok v => pure v
        | .error e => throwError "audit guard: {e}"
      installCtorIdx indName (if badKernel then litZero info else table)
        (if badBody then litZero info else tagReader info)
      return indName.str "ctorIdx"
    let reach ← forge "MitosGate.Yaml.AuditReach" false false
    expectNow reach []
    let body ← forge "MitosGate.Yaml.AuditBody" false true
    expectNow body [s!"implemented_by {body.str "_impl"}"]
    let kern ← forge "MitosGate.Yaml.AuditKernel" true false
    expectNow kern [s!"implemented_by {kern.str "_impl"}"]
  else
    let saved ← getEnv
    installRootTag
    let expectNow (n : Name) (want : List String) : CoreM Unit := do
      let got ← overrideReasons (← getEnv) n
      unless got == want do
        throwError "audit guard: {n} reasons {got}"
    let some indName := (env.constants.toList.map Prod.fst).find? fun n =>
        (privateToUserName n).toString == "MitosGate.Yaml.AuditReach"
      | throwError "audit guard: missing AuditReach"
    let some (.inductInfo info) := env.find? indName | throwError "audit guard: AuditReach is not inductive"
    let table ← match rawCtorIdx env info with
      | .ok v => pure v
      | .error e => throwError "audit guard: {e}"
    installCtorIdx indName table (tagReader info)
    expectNow (indName.str "ctorIdx") [s!"implemented_by {(indName.str "ctorIdx").str "_impl"}"]
    setEnv saved
    if (← getEnv).contains objTagNat then
      throwError "audit guard: root getObjTagNat was left in the environment"

private def auditSlow (x : Nat) : Nat := x + 0

private def auditFast (x : Nat) : Nat := x

@[csimp] private theorem auditSlow_eq : @auditSlow = @auditFast := by
  funext x
  rfl

private def auditSource (_ : String) : Nat := 1

private def auditTwin (_ : String) : Nat := 1

private theorem auditSource_eq_twin : @auditSource = @auditTwin := rfl

private theorem auditSource_eq_handWritten : @auditSource = @auditHandWritten := rfl

open Lean in
#eval show CoreM Unit from do
  let saved ← getEnv
  let expect (n : Name) (want : List String) (twin : Name) : CoreM Unit := do
    let got ← compiledReasons (← getEnv) n
    unless got.reasons == want && got.replacement == some twin do
      throwError
        "audit guard: {n} csimp reasons {got.reasons} replacement {got.replacement}, want {want}"
  let forge (src twin thm : Name) : CoreM Unit :=
    modifyEnv (Compiler.CSimp.ext.addEntry · { fromDeclName := src, toDeclName := twin, thmName := thm })
  let strNat := Expr.forallE `x (mkConst ``String) (mkConst ``Nat) .default
  let one := Expr.lam `x (mkConst ``String) (mkNatLit 1) .default
  let eqOf (lhs rhs : Expr) := mkApp3 (mkConst ``Eq [Level.succ .zero]) strNat lhs rhs
  let swap := eqOf (mkConst ``auditSource) (mkConst ``auditTwin)
  let def_ (n : Name) (type value : Expr) (safety : DefinitionSafety) : CoreM Unit :=
    Lean.addDecl <| .defnDecl {
      name := n, levelParams := [], type, value, hints := .opaque, safety }
  let thm (n : Name) (type value : Expr) : CoreM Unit :=
    withOptions (·.setBool `warn.sorry false) <| Lean.addDecl <| .thmDecl {
      name := n, levelParams := [], type, value }
  let seen ← auditReach saved (· == ``auditSlow_eq) #[]
  unless seen.contains ``auditSlow && seen.contains ``auditFast do
    throwError "audit guard: vendor theorem did not reach its external source and replacement"
  let reached ← auditReach saved (· == ``auditSlow) #[``auditSlow]
  let outside ← auditReach saved (fun _ => false) #[``auditSlow]
  unless reached.contains ``auditFast && !outside.contains ``auditFast do
    throwError "audit guard: reached declaration ownership"
  expect ``auditSlow [] ``auditFast
  expect vendorFacts.csimpSource [] vendorFacts.csimpTarget
  let entry : Compiler.CSimp.Entry := { fromDeclName := `f, toDeclName := `g, thmName := `t }
  let u := Level.param `u
  let v := Level.param `v
  for (lhs, rhs, want) in [(mkConst `f [u, v], mkConst `g [u, v], true),
      (mkConst `g, mkConst `g, false), (mkConst `f, mkConst `f, false),
      (mkConst `f [u], mkConst `g [v], false), (mkConst `f [.zero], mkConst `g [.zero], false),
      (mkConst `f [u, u], mkConst `g [u, u], false)] do
    unless statesSwap entry (eqOf lhs rhs) == want do
      throwError "audit guard: statesSwap of f to g gave {!want} for {lhs}.{lhs.constLevels!} = \
        {rhs}.{rhs.constLevels!}"
  forge ``auditSource ``auditTwin ``Nat.add_comm
  expect ``auditSource [s!"csimp {``Nat.add_comm} does not state @{``auditSource} = @{``auditTwin}"]
    ``auditTwin
  setEnv saved
  let unsafeEq := `MitosGate.Yaml.auditUnsafeEq
  def_ unsafeEq swap (mkConst unsafeEq) .unsafe
  forge ``auditSource ``auditTwin unsafeEq
  expect ``auditSource [s!"csimp {unsafeEq} is not a theorem"] ``auditTwin
  setEnv saved
  let unsafeTwin := `MitosGate.Yaml.auditUnsafeTwin
  let unsafeTwinEq := `MitosGate.Yaml.auditUnsafeTwinEq
  def_ unsafeTwin strNat one .unsafe
  def_ unsafeTwinEq (eqOf (mkConst ``auditSource) (mkConst unsafeTwin)) (mkConst unsafeTwinEq)
    .unsafe
  forge ``auditSource unsafeTwin unsafeTwinEq
  expect ``auditSource
    [s!"csimp {unsafeTwinEq} is not a theorem", s!"csimp replacement {unsafeTwin}: unsafe"]
    unsafeTwin
  setEnv saved
  forge ``auditSource ``auditHandWritten ``auditSource_eq_handWritten
  expect ``auditSource [s!"csimp replacement {``auditHandWritten}: implemented_by {``auditEvil}"]
    ``auditHandWritten
  setEnv saved
  let sorryEq := `MitosGate.Yaml.auditSorryEq
  let viaSorry := `MitosGate.Yaml.auditViaSorryEq
  thm sorryEq swap (mkApp2 (mkConst ``sorryAx [Level.zero]) swap (toExpr false))
  forge ``auditSource ``auditTwin sorryEq
  expect ``auditSource [s!"csimp {sorryEq} uses axiom {``sorryAx}"] ``auditTwin
  thm viaSorry swap (mkConst sorryEq)
  forge ``auditSource ``auditTwin viaSorry
  expect ``auditSource [s!"csimp {viaSorry} uses axiom {``sorryAx}"] ``auditTwin
  setEnv saved
  let missingEq := `MitosGate.Yaml.auditMissingEq
  forge ``auditSource ``auditTwin missingEq
  expect ``auditSource [s!"csimp theorem {missingEq} is missing"] ``auditTwin
  setEnv saved
  forge ``auditSource ``auditTwin ``auditSource_eq_twin
  forge ``auditTwin ``auditSource ``auditSlow_eq
  expect ``auditSource [s!"csimp replacement {``auditTwin} is itself replaced by csimp"] ``auditTwin
  setEnv saved
  let src := vendorFacts.root ++ `MitosAudit.src
  let twin := vendorFacts.root ++ `MitosAudit.twin
  let dep := vendorFacts.root ++ `MitosAudit.dep
  let walkEq := vendorFacts.root ++ `MitosAudit.src_eq_twin
  def_ dep strNat one .safe
  setImplementedBy dep ``auditEvil
  def_ twin strNat (.lam `x (mkConst ``String) (mkApp (mkConst dep) (.bvar 0)) .default) .safe
  def_ src strNat one .safe
  thm walkEq (eqOf (mkConst src) (mkConst twin))
    (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) strNat (mkConst src))
  forge src twin walkEq
  expect src [] twin
  let refused ← try
      discard <| auditReach (← getEnv) ([src, twin, dep, walkEq].contains ·) #[src]
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  match refused with
  | some msg =>
    unless msg.startsWith "YAML audit: unsafe or overridden parser dependency" &&
        (msg.splitOn s!"{dep}").length > 1 do
      throwError "audit guard: the csimp walk refused with {msg}"
  | none => throwError "audit guard: the csimp walk admitted {dep} behind {twin}"
  setEnv saved
  for n in [unsafeEq, unsafeTwin, unsafeTwinEq, sorryEq, viaSorry, src, twin, dep, walkEq] do
    if (← getEnv).contains n then
      throwError "audit guard: {n} was left in the environment"

#eval IO.println "yaml guards passed"

end MitosGate.Yaml
