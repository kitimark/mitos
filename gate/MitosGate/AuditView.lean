module

public import Lean.CoreM
public import Lean.Compiler.CSimpAttr

/-!
Which environment an audit may read. An audit is a gate definition that takes a `PrivateView`, so
it runs only where `PrivateView.current` makes one: in a file without a module header, whose imports
Lean loads with every private declaration, proof, body, `init` entry and declaration range, and with
their extensions. A module loads its imports at the exported level, and an environment imported
without its extensions has an empty csimp map; `current` refuses both. The suite `Audits` of
`lake test` finds every audit and runs it from such a file (`MitosGate.AuditRun`).
-/

namespace MitosGate.AuditView

open Lean

/-- Why `PrivateView.current` refuses the current environment. -/
public inductive Refusal where
  /-- The file being elaborated is a module. -/
  | moduleHeader
  /-- The environment holds no csimp entry, so it was imported without its extensions. -/
  | noExtensions
  deriving DecidableEq, Repr

@[expose] public def Refusal.render : Refusal → String
  | .moduleHeader =>
    "audit: this file is a module, so Lean loaded its imports at the exported level, without \
      their private declarations, proofs, hidden bodies, init entries or declaration ranges; run \
      the audit from a file without a module header"
  | .noExtensions =>
    "audit: this environment was imported without its extensions, so it holds no csimp entry"

/-- The decision of `PrivateView.current`, on the environment's module flag and the size of its
csimp map. -/
@[expose] public def check (isModule : Bool) (csimpEntries : Nat) : Except Refusal Unit :=
  if isModule then .error .moduleHeader
  else if csimpEntries = 0 then .error .noExtensions
  else .ok ()

public theorem check_eq_ok_iff {m : Bool} {n : Nat} :
    check m n = .ok () ↔ m = false ∧ n ≠ 0 := by
  cases m <;> simp [check]

public theorem check_module {n : Nat} : check true n = .error .moduleHeader := by
  simp [check]

public theorem check_noExtensions : check false 0 = .error .noExtensions := by
  simp [check]

/-- The current environment, read where `check` accepts it. Only `current` makes one. -/
public structure PrivateView where
  private mk ::
  env : Environment

public def PrivateView.current : CoreM PrivateView := do
  let env ← getEnv
  match check env.header.isModule (Compiler.CSimp.ext.getState env).map.toList.length with
  | .ok () => return ⟨env⟩
  | .error r => throwError r.render

end MitosGate.AuditView
