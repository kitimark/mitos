module

public import Lean.CoreM
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.InlineAttrs
public import Lean.Compiler.LCNF.Util
public import Lean.Meta.Constructions.CtorIdx
public import Lean.AuxRecursor
public import Batteries.Data.List.Basic
import all Lean.Declaration
import all Lean.Compiler.InlineAttrs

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

/-- Every check of `generatedCtorIdxImpl` that needs only the environment. -/
@[no_expose]
def generatedPair (env : Environment) (n target : Name) : Bool := Id.run do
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
  let ty := stripMData d.type
  unless inPrelude env objTagNat do return false
  return implMirrors ty (stripMData t.value) && kernelOk env ind ty (stripMData d.value)

/-- A pair Lean generated has no declaration range, which a pair written in a file has. -/
def generatedCtorIdxImpl (env : Environment) (n target : Name) : CoreM Bool := do
  if !generatedPair env n target then return false
  return (← findDeclarationRanges? n).isNone && (← findDeclarationRanges? target).isNone

/-!
What the checks above accept, as the shape of the terms. `==` on `Expr` and on `Level` is an opaque
function of Lean's kernel (for `Expr`, equality up to binder names and annotations), so the theorems
keep it as `==` and no proof here can say more about it.
-/

/-- One pass takes off every annotation. -/
theorem stripMData_idem (e : Expr) : stripMData (stripMData e) = stripMData e := by
  induction e with
  | mdata _ _ ih => exact ih
  | app _ _ h1 h2 | lam _ _ _ _ h1 h2 | forallE _ _ _ _ h1 h2 => simp only [stripMData, h1, h2]
  | letE _ _ _ _ _ h1 h2 h3 => simp only [stripMData, h1, h2, h3]
  | proj _ _ _ ih => simp only [stripMData, ih]
  | _ => rfl

abbrev Binder := Name × Expr × BinderInfo

def foralls (bs : List Binder) (e : Expr) : Expr :=
  bs.foldr (fun b e => .forallE b.1 b.2.1 e b.2.2) e

def lams (bs : List Binder) (e : Expr) : Expr :=
  bs.foldr (fun b e => .lam b.1 b.2.1 e b.2.2) e

/-- The same number of binders, with the same types. -/
def SameTypes : List Binder → List Binder → Prop :=
  List.Forall₂ fun b b' => (b.2.1 == b'.2.1) = true

private theorem isTagReader_iff (dom body : Expr) :
    isTagReader dom body = true ↔ ∃ us ty,
      body = .app (.app (.const objTagNat us) ty) (.bvar 0) ∧
        (ty == dom.liftLooseBVars 0 1) = true := by
  unfold isTagReader
  split
  · simp only [Bool.and_eq_true, beq_iff_eq (α := Name)]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨_, _, rfl, h⟩
    · rintro ⟨us, ty, heq, h⟩
      cases heq
      exact ⟨rfl, h⟩
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨us, ty, rfl, -⟩
    exact hne _ _ _ rfl

private theorem implMirrors_cons {b : Expr} (hb : b.isForall = true) (x x' : Name) (t t' v : Expr)
    (bi bi' : BinderInfo) :
    implMirrors (.forallE x t b bi) (.lam x' t' v bi') = (t == t' && implMirrors b v) := by
  cases b <;> first | rfl | cases hb

private theorem implMirrors_last {b : Expr} (hb : b.isForall = false) (x x' : Name) (t t' v : Expr)
    (bi bi' : BinderInfo) :
    implMirrors (.forallE x t b bi) (.lam x' t' v bi') =
      (t == t' && (b == mkConst ``Nat && isTagReader t v)) := by
  cases b <;> first | rfl | cases hb

private theorem isForall_foralls (bs : List Binder) (last : Binder) (e : Expr) :
    (foralls (bs ++ [last]) e).isForall = true := by
  cases bs <;> rfl

/-- The compiled body is `fun xs x => getObjTagNat x` for the type `∀ xs x, Nat`: it reads the tag of
its last argument, at that argument's own type. -/
theorem implMirrors_iff (ty value : Expr) :
    implMirrors ty value = true ↔ ∃ bs bs' last last' res us dom,
      ty = foralls (bs ++ [last]) res ∧ res.isForall = false ∧ (res == mkConst ``Nat) = true ∧
        SameTypes (bs ++ [last]) (bs' ++ [last']) ∧
        value = lams (bs' ++ [last']) (.app (.app (.const objTagNat us) dom) (.bvar 0)) ∧
        (dom == last.2.1.liftLooseBVars 0 1) = true := by
  constructor
  · intro h
    induction ty generalizing value with
    | forallE x t b bi _ ih =>
      cases value with
      | lam x' t' v bi' =>
        cases hb : b.isForall with
        | true =>
          rw [implMirrors_cons hb, Bool.and_eq_true] at h
          obtain ⟨bs, bs', last, last', res, us, dom, rfl, hr, hn, hs, rfl, hd⟩ := ih v h.2
          exact ⟨(x, t, bi) :: bs, (x', t', bi') :: bs', last, last', res, us, dom,
            rfl, hr, hn, .cons h.1 hs, rfl, hd⟩
        | false =>
          rw [implMirrors_last hb, Bool.and_eq_true, Bool.and_eq_true] at h
          obtain ⟨us, dom, rfl, hd⟩ := (isTagReader_iff t v).1 h.2.2
          exact ⟨[], [], (x, t, bi), (x', t', bi'), b, us, dom, rfl, hb, h.2.1,
            .cons h.1 .nil, rfl, hd⟩
      | _ => cases h
    | _ => cases h
  · rintro ⟨bs, bs', last, last', res, us, dom, rfl, hr, hn, hs, rfl, hd⟩
    induction bs generalizing bs' with
    | nil =>
      cases bs' with
      | nil =>
        have ht : (last.2.1 == last'.2.1) = true := by cases hs; assumption
        have hread := (isTagReader_iff last.2.1 _).2 ⟨us, dom, rfl, hd⟩
        exact (implMirrors_last hr ..).trans (by rw [ht, hn]; exact hread)
      | cons b' bs' =>
        cases hs with
        | cons _ hs => cases bs' <;> cases hs
    | cons b bs ih =>
      cases bs' with
      | nil =>
        cases hs with
        | cons _ hs => cases bs <;> cases hs
      | cons b' bs' =>
        cases hs with
        | cons ht hs =>
          exact (implMirrors_cons (isForall_foralls bs last res) ..).trans (by
            rw [ht]; exact ih bs' hs)

private theorem lamLit_iff (fields cidx : Nat) (e : Expr) :
    lamLit fields cidx e = true ↔
      ∃ bs, bs.length = fields ∧ e = lams bs (.lit (.natVal cidx)) := by
  induction fields generalizing e with
  | zero =>
    constructor
    · intro h
      unfold lamLit at h
      split at h
      · obtain rfl := beq_iff_eq.1 h
        exact ⟨[], rfl, rfl⟩
      · rename_i heq
        cases heq
      · cases h
    · rintro ⟨bs, hl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hl
      exact beq_self_eq_true cidx
  | succ f ih =>
    constructor
    · intro h
      cases e with
      | lam x t b bi =>
        obtain ⟨bs, hl, rfl⟩ := (ih b).1 h
        exact ⟨(x, t, bi) :: bs, by simp [hl], rfl⟩
      | _ => cases h
    · rintro ⟨bs, hl, rfl⟩
      cases bs with
      | nil => simp at hl
      | cons b bs => exact (ih _).2 ⟨bs, by simpa using hl, rfl⟩

private theorem motiveOk_iff (n : Nat) (e : Expr) :
    motiveOk n e = true ↔
      ∃ bs res, bs.length = n ∧ e = lams bs res ∧ (res == mkConst ``Nat) = true := by
  induction n generalizing e with
  | zero =>
    constructor
    · intro h
      unfold motiveOk at h
      exact ⟨[], e, rfl, rfl, h⟩
    · rintro ⟨bs, res, hl, rfl, hr⟩
      obtain rfl := List.length_eq_zero_iff.1 hl
      unfold motiveOk
      exact hr
  | succ n ih =>
    constructor
    · intro h
      cases e with
      | lam x t b bi =>
        obtain ⟨bs, res, hl, rfl, hr⟩ := (ih b).1 h
        exact ⟨(x, t, bi) :: bs, res, by simp [hl], rfl, hr⟩
      | _ => cases h
    · rintro ⟨bs, res, hl, rfl, hr⟩
      cases bs with
      | nil => simp at hl
      | cons b bs => exact (ih _).2 ⟨bs, res, by simpa using hl, rfl, hr⟩

private theorem altsOk_iff (env : Environment) (ctors : List Name) (args : Array Expr) (start : Nat) :
    altsOk env ctors args start = true ↔ args.size = start + ctors.length ∧
      ∀ j c, ctors[j]? = some c → ∃ ci bs, env.find? c = some (.ctorInfo ci) ∧
        bs.length = ci.numFields ∧ args[start + j]? = some (lams bs (.lit (.natVal ci.cidx))) := by
  induction ctors generalizing start with
  | nil =>
    rw [altsOk, beq_iff_eq]
    exact ⟨fun h => ⟨h.symm, fun _ _ hj => nomatch hj⟩, fun h => h.1.symm⟩
  | cons c cs ih =>
    have hstep : altsOk env (c :: cs) args start = true ↔
        (∃ ci bs, env.find? c = some (.ctorInfo ci) ∧ bs.length = ci.numFields ∧
          args[start]? = some (lams bs (.lit (.natVal ci.cidx)))) ∧
        altsOk env cs args (start + 1) = true := by
      rw [altsOk]
      split
      · rename_i ci alt hc ha
        simp only [Bool.and_eq_true, lamLit_iff, hc, ha, Option.some.injEq]
        constructor
        · rintro ⟨⟨bs, hl, he⟩, h⟩
          exact ⟨⟨ci, bs, rfl, hl, he⟩, h⟩
        · rintro ⟨⟨ci', bs, hci, hl, he⟩, h⟩
          cases hci
          exact ⟨⟨bs, hl, he⟩, h⟩
      · rename_i hne
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨⟨ci, bs, hc, -, ha⟩, -⟩
        exact hne ci _ hc ha
    rw [hstep, ih]
    constructor
    · rintro ⟨h0, hsize, h⟩
      refine ⟨by simp only [List.length_cons]; omega, fun j c' hj => ?_⟩
      cases j with
      | zero =>
        obtain rfl : c = c' := by simpa using hj
        exact h0
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using h j c' (by simpa using hj)
    · rintro ⟨hsize, h⟩
      refine ⟨by simpa using h 0 c rfl, by simp only [List.length_cons] at hsize; omega,
        fun j c' hj => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) c' (by simpa using hj)

private theorem stripBinders_iff (n : Nat) (ty value body : Expr) :
    stripBinders n ty value = some body ↔ ∃ bs bs' res, bs.length = n ∧ ty = foralls bs res ∧
      (res == mkConst ``Nat) = true ∧ SameTypes bs bs' ∧ value = lams bs' body := by
  induction n generalizing ty value with
  | zero =>
    simp only [stripBinders, List.length_eq_zero_iff]
    constructor
    · intro h
      split at h
      · exact ⟨[], [], ty, rfl, rfl, by assumption, .nil, Option.some.inj h⟩
      · cases h
    · rintro ⟨_, bs', res, rfl, rfl, hr, hs, rfl⟩
      cases hs
      simp [lams, hr]
  | succ n ih =>
    constructor
    · intro h
      cases ty with
      | forallE x t b bi =>
        cases value with
        | lam x' t' v bi' =>
          simp only [stripBinders] at h
          split at h
          · rename_i ht
            obtain ⟨bs, bs', res, hl, rfl, hr, hs, rfl⟩ := (ih b v).1 h
            exact ⟨(x, t, bi) :: bs, (x', t', bi') :: bs', res, by simp [hl], rfl, hr,
              .cons ht hs, rfl⟩
          · cases h
        | _ => cases h
      | _ => cases h
    · rintro ⟨bs, bs', res, hl, rfl, hr, hs, rfl⟩
      cases hs with
      | nil => simp at hl
      | cons ht hs =>
        have := (ih _ _).2 ⟨_, _, res, by simpa using hl, rfl, hr, hs, rfl⟩
        simpa [foralls, lams, stripBinders, ht] using this

/-- `body` is `casesOn` applied to the enclosing parameters, a motive that is constantly `Nat`, the
enclosing indices, the enclosing major premise, and one branch per constructor that ignores its
fields and returns that constructor's index. -/
structure IsIndexTable (env : Environment) (ind : InductiveVal) (body : Expr) : Prop where
  fn : ∃ ls, body.getAppFn = .const (mkCasesOnName ind.name) ls ∧
    (ls == Level.succ Level.zero :: ind.levelParams.map Level.param) = true
  size : body.getAppArgs.size = ind.numParams + ind.numIndices + 2 + ind.numCtors
  ctors : ind.ctors.length = ind.numCtors
  params : ∀ j < ind.numParams,
    (body.getAppArgs[j]? == some (.bvar (ind.numParams + ind.numIndices - j))) = true
  motive : ∃ bs res, bs.length = ind.numIndices + 1 ∧
    body.getAppArgs[ind.numParams]?.getD default = lams bs res ∧ (res == mkConst ``Nat) = true
  indices : ∀ j < ind.numIndices,
    (body.getAppArgs[ind.numParams + 1 + j]? == some (.bvar (ind.numIndices - j))) = true
  major : (body.getAppArgs[ind.numParams + 1 + ind.numIndices]? == some (.bvar 0)) = true
  branches : ∀ j c, ind.ctors[j]? = some c → ∃ ci bs, env.find? c = some (.ctorInfo ci) ∧
    bs.length = ci.numFields ∧
    body.getAppArgs[ind.numParams + ind.numIndices + 2 + j]? =
      some (lams bs (.lit (.natVal ci.cidx)))

private theorem kernelBody_iff (env : Environment) (ind : InductiveVal) (body : Expr) :
    kernelBody env ind body = true ↔ IsIndexTable env ind body := by
  unfold kernelBody
  simp only
  split
  · rename_i n ls hfn
    simp only [Bool.and_eq_true, beq_iff_eq (α := Name), beq_iff_eq (α := Nat), paramsOk, indicesOk,
      List.all_eq_true, List.mem_range, motiveOk_iff, altsOk_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨hn, hls⟩, hsize⟩, hp⟩, hi⟩, hm⟩, hmot⟩, hlen, hb⟩
      refine ⟨⟨ls, by rw [hfn, hn], hls⟩, by omega, by omega, fun j hj => ?_, hmot, hi, hm, hb⟩
      simpa using hp j hj
    · rintro ⟨⟨ls', hfn', hls⟩, hsize, hlen, hp, hmot, hi, hm, hb⟩
      rw [hfn] at hfn'
      cases hfn'
      refine ⟨⟨⟨⟨⟨⟨⟨rfl, hls⟩, by omega⟩, fun j hj => ?_⟩, hi⟩, hm⟩, hmot⟩, by omega, hb⟩
      simpa using hp j hj
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨⟨ls, hfn, -⟩, -⟩
    exact hne _ _ hfn

/-- The kernel body is `fun params indices x => casesOn …` for the type `∀ params indices x, Nat`,
where the `casesOn` sends each constructor to its own index. -/
theorem kernelOk_iff (env : Environment) (ind : InductiveVal) (ty value : Expr) :
    kernelOk env ind ty value = true ↔ ∃ bs bs' res body,
      bs.length = ind.numParams + ind.numIndices + 1 ∧ ty = foralls bs res ∧
        (res == mkConst ``Nat) = true ∧ SameTypes bs bs' ∧ value = lams bs' body ∧
        IsIndexTable env ind body := by
  unfold kernelOk
  constructor
  · intro h
    split at h
    · rename_i body hs
      obtain ⟨bs, bs', res, hl, ht, hr, hs, hv⟩ := (stripBinders_iff _ _ _ _).1 hs
      exact ⟨bs, bs', res, body, hl, ht, hr, hs, hv, (kernelBody_iff env ind body).1 h⟩
    · cases h
  · rintro ⟨bs, bs', res, body, hl, ht, hr, hs, hv, hb⟩
    rw [(stripBinders_iff _ _ _ _).2 ⟨bs, bs', res, hl, ht, hr, hs, hv⟩]
    exact (kernelBody_iff env ind body).2 hb

private theorem safety_of_bne {a b : DefinitionSafety} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem inline_of_bne {o : Option Compiler.InlineAttributeKind}
    (h : (o != some .alwaysInline) = false) : o = some .alwaysInline := by
  rcases o with _ | k
  · cases h
  · cases k <;> first | rfl | cases h

private theorem bne_of_beq {a b : Expr} (h : (a == b) = true) : (a != b) = false := by
  rw [bne, h]
  rfl

/-- What the pair must be before its two bodies count: `T.ctorIdx` of an inductive type with at least
two constructors that the runtime does not represent specially, and its own `_impl`, with the
attributes Lean gives them and no other override. -/
theorem generatedPair_iff (env : Environment) (n target : Name) :
    generatedPair env n target = true ↔ ∃ ind d t,
      isCtorIdxCore? env n = some ind ∧ 1 < ind.numCtors ∧
      Compiler.LCNF.isRuntimeBuiltinType ind.name = false ∧
      target = n.str "_impl" ∧
      env.find? n = some (.defnInfo d) ∧ env.find? target = some (.defnInfo t) ∧
      d.safety = .safe ∧ t.safety = .unsafe ∧ t.hints = .opaque ∧
      (t.type == d.type) = true ∧ t.levelParams = d.levelParams ∧
      getExternAttrData? env target = none ∧ Compiler.getImplementedBy? env target = none ∧
      Compiler.getInlineAttribute? env target = some .alwaysInline ∧
      isProtected env n = true ∧ isProtected env target = true ∧
      inPrelude env objTagNat = true ∧
      implMirrors (stripMData d.type) (stripMData t.value) = true ∧
      kernelOk env ind (stripMData d.type) (stripMData d.value) = true := by
  unfold generatedPair
  constructor
  · intro h
    simp only [Id.run, pure] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    · rename_i ind h1 h2 h3 h4 _ d h5 _ t h6 h7 _ h8 _ h9 h10 h11 h12 h13 h14
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq (α := Name),
        bne_eq_false_iff_eq (α := List Name), Bool.not_eq_false', Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, Bool.and_eq_true] at h h3 h4 h7 h9 h10 h11 h12 h13
      exact ⟨ind, d, t, h1, Nat.not_le.1 h2, h3, h4, h5, h6, safety_of_bne h7.1, safety_of_bne h7.2,
        h8, by simpa [bne] using h9.1, h9.2, h10, h11, inline_of_bne h12, h13.1, h13.2, h14, h.1, h.2⟩
    · rename_i hints _ _ _ _ _ _
      exact absurd rfl hints
  · rintro ⟨ind, d, t, h1, h2, h3, rfl, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19⟩
    have hs : (DefinitionSafety.safe != .safe) = false := rfl
    have hu : (DefinitionSafety.unsafe != .unsafe) = false := rfl
    have hi : (some Compiler.InlineAttributeKind.alwaysInline != some .alwaysInline) = false := rfl
    simp [Id.run, h1, h3, h5, h6, h7, h8, h9, bne_of_beq h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, Nat.not_le.2 h2, hs, hu, hi]
    rfl

end MitosGate.CtorIdx
