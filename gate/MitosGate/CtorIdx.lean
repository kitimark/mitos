module

public import Lean.CoreM
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.InlineAttrs
public import Lean.Compiler.LCNF.Util
public import Lean.Meta.Constructions.CtorIdx
public import Lean.AuxRecursor

@[expose] public section

namespace MitosGate.CtorIdx

open Lean

def objTagNat : Name := .str .anonymous "getObjTagNat"

def inPrelude (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]? == some `Init.Prelude
  | none => false

def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n t b bi => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b d => .letE n (stripMData t) (stripMData v) (stripMData b) d
  | .proj n i e => .proj n i (stripMData e)
  | e => e

private def isTagReader (domain body : Expr) : Bool :=
  match body with
  | .app (.app (.const n _) ty) (.bvar 0) =>
    n == objTagNat && ty == domain.liftLooseBVars 0 1
  | _ => false

@[no_expose]
def implMirrors : Expr → Expr → Bool
  | .forallE _ t b _, .lam _ t' v _ =>
    t == t' &&
      match b with
      | .forallE .. => implMirrors b v
      | _ => b == mkConst ``Nat && isTagReader t v
  | _, _ => false

private def lamLit (fields cidx : Nat) (e : Expr) : Bool :=
  match fields, e with
  | 0, .lit (.natVal n) => n == cidx
  | f + 1, .lam _ _ b _ => lamLit f cidx b
  | _, _ => false

private def motiveOk (n : Nat) (e : Expr) : Bool :=
  match n, e with
  | 0, e => e == mkConst ``Nat
  | k + 1, .lam _ _ b _ => motiveOk k b
  | _, _ => false

private def altsOk (env : Environment) (ctors : List Name) (args : Array Expr) (start : Nat) : Bool :=
  match ctors with
  | [] => start == args.size
  | c :: cs =>
    match env.find? c, args[start]? with
    | some (.ctorInfo ci), some alt =>
      lamLit ci.numFields ci.cidx alt && altsOk env cs args (start + 1)
    | _, _ => false

private def paramsOk (args : Array Expr) (numParams numIndices : Nat) : Bool :=
  let nB := numParams + numIndices + 1
  (List.range numParams).all fun i => args[i]? == some (.bvar (nB - 1 - i))

private def indicesOk (args : Array Expr) (numParams numIndices : Nat) : Bool :=
  (List.range numIndices).all fun j =>
    args[numParams + 1 + j]? == some (.bvar (numIndices - j))

private def kernelBody (env : Environment) (ind : InductiveVal) (body : Expr) : Bool :=
  let fn := body.getAppFn
  let args := body.getAppArgs
  let nParams := ind.numParams
  let nIdx := ind.numIndices
  match fn with
  | .const n ls =>
    n == mkCasesOnName ind.name &&
      ls == Level.succ Level.zero :: ind.levelParams.map Level.param &&
      args.size == nParams + nIdx + ind.numCtors + 2 &&
      paramsOk args nParams nIdx &&
      indicesOk args nParams nIdx &&
      args[nParams + 1 + nIdx]? == some (.bvar 0) &&
      motiveOk (nIdx + 1) (args[nParams]?.getD default) &&
      altsOk env ind.ctors args (nParams + nIdx + 2)
  | _ => false

private def stripBinders (n : Nat) (type value : Expr) : Option Expr :=
  match n, type, value with
  | 0, t, v => if t == mkConst ``Nat then some v else none
  | k + 1, .forallE _ t b _, .lam _ t' v _ =>
    if t == t' then stripBinders k b v else none
  | _, _, _ => none

@[no_expose]
def kernelOk (env : Environment) (ind : InductiveVal) (type value : Expr) : Bool :=
  match stripBinders (ind.numParams + ind.numIndices + 1) type value with
  | some body => kernelBody env ind body
  | none => false

def generatedCtorIdxImpl (env : Environment) (n target : Name) : CoreM Bool := do
  let some ind := isCtorIdxCore? env n | return false
  if ind.numCtors ≤ 1 then return false
  if Compiler.LCNF.isRuntimeBuiltinType ind.name then return false
  if target != n.str "_impl" then return false
  let some (.defnInfo d) := env.find? n | return false
  let some (.defnInfo t) := env.find? target | return false
  if d.safety != .safe || t.safety != .unsafe then return false
  if !(match t.hints with | .opaque => true | _ => false) then return false
  if t.type != d.type || t.levelParams != d.levelParams then return false
  if (getExternAttrData? env target).isSome then return false
  if (Compiler.getImplementedBy? env target).isSome then return false
  if Compiler.getInlineAttribute? env target != some .alwaysInline then return false
  if !isProtected env n || !isProtected env target then return false
  if (← findDeclarationRanges? n).isSome || (← findDeclarationRanges? target).isSome then
    return false
  let ty := stripMData d.type
  unless inPrelude env objTagNat do return false
  return implMirrors ty (stripMData t.value) && kernelOk env ind ty (stripMData d.value)

end MitosGate.CtorIdx
