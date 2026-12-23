module

public import Lean.Meta.AppBuilder
public import Mutants.Challenge
meta import Mutants.Challenge
meta import Lean.Expr

@[expose] public section

/-!
What Lean built, read back: the obligations of the approved Challenge, from the type of its theorem,
and the check that each generated Challenge states what it must.
-/

namespace Mutants.Output

open Lean

/-! ### What the approved Challenge declares -/

inductive Kind where
  | thm
  | hole
  | other
  deriving DecidableEq, Repr

/-- Whether `v` is exactly `sorry` of type `ty`: `sorryAx ty s`, or the labeled or unique sorry
`sorryAx (τ → ty) s tag` that `sorry` elaborates to in this toolchain
(`Lean.Meta.mkLabeledSorry`). -/
def sorryOf (ty v : Expr) : Bool :=
  match v.getAppFn, v.getAppArgs with
  | .const ``sorryAx _, #[a, _] => a == ty
  | .const ``sorryAx _, #[.forallE _ _ b _, _, _] => b == ty
  | _, _ => false

/-- A hole is a safe definition whose value is exactly `sorry`. An obligation read through any other
definition would hold of the Challenge's own program. -/
def kindOf : ConstantInfo → Kind
  | .thmInfo _ => .thm
  | .defnInfo d => if d.safety == .safe && sorryOf d.type d.value then .hole else .other
  | _ => .other

inductive ChallengeProblem where
  | unlisted (name : String) (kind : Kind)
  | absent (name : String) (kind : Kind)
  deriving DecidableEq, Repr

def listed (thm : String) (defs : List String) : List (String × Kind) :=
  (thm, .thm) :: defs.map (·, .hole)

/-- How what the Challenge's module declares differs from the theorem and the holes that the
comparator's configuration names. -/
def challengeProblems (thm : String) (defs : List String) (ds : List (String × Kind)) :
    List ChallengeProblem :=
  (ds.filter (!(listed thm defs).contains ·)).map (fun (n, k) => .unlisted n k) ++
    ((listed thm defs).filter (!ds.contains ·)).map fun (n, k) => .absent n k

theorem challengeProblems_nil {thm : String} {defs : List String} {ds : List (String × Kind)} :
    challengeProblems thm defs ds = [] ↔ ∀ d, d ∈ ds ↔ d ∈ listed thm defs := by
  simp only [challengeProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, List.contains_iff_mem]
  exact ⟨fun ⟨h1, h2⟩ d => ⟨h1 d, h2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

def ChallengeProblem.text : ChallengeProblem → String
  | .unlisted n .other => s!"{n} is neither a theorem nor a definition whose value is exactly `sorry`"
  | .unlisted n _ => s!"it declares {n}, which the contract does not name as it is declared"
  | .absent n .thm => s!"it does not declare the theorem {n}"
  | .absent n _ => s!"it does not declare the definition hole {n}"

#guard challengeProblems "t" ["f"] [("f", .hole), ("t", .thm)] == []
#guard challengeProblems "t" ["f"] [("f", .other), ("t", .thm), ("u", .thm)] ==
  [.unlisted "f" .other, .unlisted "u" .thm, .absent "f" .hole]

/-! ### The obligations of the approved Challenge -/

/-- Lean text for a term of constants without universe levels and applications, with every argument
explicit. Glue: `outProblems` compares the type that Lean reads from this text with the term. -/
def termText : Expr → Option String
  | .const n [] => some s!"@_root_.{n}"
  | .app f a => do return s!"({← termText f} {← termText a})"
  | _ => none

#guard termText (mkApp (mkConst `A.f) (mkApp2 (mkConst `B.mk) (mkConst `x) (mkConst `y))) ==
  some "(@_root_.A.f ((@_root_.B.mk @_root_.x) @_root_.y))"
#guard termText (mkApp (mkConst `f [Level.one]) (mkConst `x)) == none
#guard termText (mkApp (mkConst `f) (mkRawNatLit 1)) == none

/-- Each constructor's name with what `body`, the body of `∀ o, body`, says for it. An inductive type
that is not a plain list of names, such as one whose constructor takes an argument, has none. -/
def instances (env : Environment) (type : Name) (body : Expr) : Except String (List (String × Expr)) := do
  let some (.inductInfo i) := env.find? type | throw s!"{type} is not an inductive type"
  unless i.levelParams.isEmpty && i.numParams == 0 && i.numIndices == 0 do
    throw s!"{type} has parameters or indices"
  if i.ctors.isEmpty then throw s!"{type} has no constructor"
  i.ctors.mapM fun c => do
    let some (.ctorInfo ci) := env.find? c | throw s!"{c} is not a constructor"
    unless ci.numFields == 0 do throw s!"the obligation {c} takes an argument"
    let .str p n := c | throw s!"{c} is not a plain name"
    unless p == type && plainName n.toList do throw s!"{c} is not a plain name in {type}"
    return (n, body.instantiate1 (mkConst c))

/-- Refuting one obligation refutes the Challenge's theorem, `∀ o, P o`. -/
theorem refutes {α : Type} {P : α → Prop} {o : α} (h : ¬ P o) : ¬ ∀ o, P o := fun all => h (all o)

/-- The obligations of the approved theorem `thm`: its type unfolds to `∀ o : T, body`, and each
constructor of `T` gives one. `Meta.whnfD` unfolds by definition only, so the theorem's type is that
`∀` (`refutes`). -/
def obligationsOf (env : Environment) (thm : Name) : IO (Except String (List (String × Expr))) := do
  let some (.thmInfo t) := env.find? thm | return .error s!"{thm} is not a theorem"
  unless t.levelParams.isEmpty do return .error s!"{thm} has universe parameters"
  try
    let (e, _) ← (Meta.MetaM.run' (Meta.whnfD t.type)).toIO
      { fileName := "<obligations>", fileMap := default } { env }
    match e with
    | .forallE _ (.const type []) body _ => return instances env type body
    | _ => return .error s!"the type of {thm} does not unfold to one ∀ over an inductive type"
  catch e => return .error s!"cannot read the type of {thm}: {e}"

/-- The obligations with their statements as text. -/
def textsOf (os : List (String × Expr)) : Except String (List Obligation) :=
  os.mapM fun (n, e) => match termText e with
    | some s => .ok ⟨n, s⟩
    | none => .error s!"the statement of {n} is not made of constants and applications"

/-! ### The generated Challenges -/

inductive Want where
  | negated (obligation : String)
  | holes (defs : List String)
  deriving DecidableEq, Repr

structure Gen where
  what    : String
  text    : String
  wants   : List (String × Want)
  imports : List String
  deriving Repr

def wantsOf (defs names : List String) : List (String × Want) :=
  (if defs.isEmpty then [] else [(holesName, .holes defs)]) ++
    names.map fun n => (refutedName n, .negated n)

def refutationGen (imports defs : List String) (os : List Obligation) (names : List String) :
    Except String Gen :=
  match refutation defs os names with
  | .ok rs => .ok { what := s!"the refutation Challenge for {names}", text := refutationChallenge imports rs,
                    wants := wantsOf defs names, imports }
  | .error e => .error e

/-- The check wants a type for each theorem that the comparator is told to compare, and no other. -/
theorem refutation_wants {defs : List String} {os : List Obligation} {names : List String}
    {rs : List Refuted} (h : refutation defs os names = .ok rs) :
    (wantsOf defs names).map (·.1) = rs.map (·.name) := by
  obtain ⟨picked, rfl, -, rfl⟩ := refutation_states h
  unfold wantsOf holesRefuted
  split <;> simp [Function.comp_def, Obligation.refuted]

inductive OutProblem where
  | missing (name : String)
  | notTheorem (name : String)
  | differs (name : String)
  | extra (name : String)
  | imports (want lean : List String)
  deriving DecidableEq, Repr

def outProblems {α : Type} (same : α → α → Bool) (want : List (String × α))
    (wantImps imps : List String) (found : List (String × Option α)) : List OutProblem :=
  let ri := "Init" :: wantImps
  want.filterMap (fun (n, t) => match found.lookup n with
      | none => some (.missing n)
      | some none => some (.notTheorem n)
      | some (some t') => if same t t' then none else some (.differs n)) ++
    (found.filter fun f => !want.any (·.1 == f.1)).map (.extra ·.1) ++
    (if imps.all ri.contains && ri.all imps.contains then [] else [.imports ri imps])

theorem outProblems_nil {α : Type} {same : α → α → Bool} {want : List (String × α)}
    {wantImps imps : List String} {found : List (String × Option α)}
    (h : outProblems same want wantImps imps found = []) :
    (∀ n t, (n, t) ∈ want → ∃ t', found.lookup n = some (some t') ∧ same t t' = true) ∧
      (∀ f ∈ found, ∃ t, (f.1, t) ∈ want) ∧ ∀ m, m ∈ imps ↔ m ∈ "Init" :: wantImps := by
  unfold outProblems at h
  simp only [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun n t hn => ?_, fun f hf => ?_, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have := h1 (n, t) hn
    revert this
    cases hl : found.lookup n with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some t' => intro hx; exact ⟨t', rfl, by simpa using hx⟩
  · have := h2 f hf
    cases ha : want.any (·.1 == f.1)
    · simp [ha] at this
    · obtain ⟨⟨n, t⟩, hm, he⟩ := List.any_eq_true.mp ha
      have he' : n = f.1 := by simpa using he
      exact ⟨t, he' ▸ hm⟩
  · split at h3
    · rename_i hi
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hi
      exact hi.1 m hm
    · simp at h3
  · split at h3
    · rename_i hi
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hi
      exact hi.2 m hm
    · simp at h3

def normLevels (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const n (ls.map Level.normalize))
    | .sort l => some (.sort l.normalize)
    | _ => none

def sameType (a b : Expr) : Bool := Expr.eqv (normLevels a) (normLevels b)

/-- What a module's own record imports and declares, each theorem with its type. -/
def theoremsOf (md : ModuleData) : List String × List (String × Option Expr) :=
  (md.imports.toList.map (·.module.toString), md.constants.toList.map fun c =>
    (c.name.toString, match c with
      | .thmInfo t => if t.levelParams.isEmpty then some t.type else none
      | _ => none))

/-- The record that `importModules #[m]` puts in `header.moduleData` for `m`, read without importing
what `m` imports: the private part of a module-system file, else the only part. The mapped region is
never freed, so the result may outlive the call. Only the small generated modules are read this way. -/
def readOwnData (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let priv := OLeanLevel.private.adjustFileName file
  let files := if ← priv.pathExists then #[file, OLeanLevel.server.adjustFileName file, priv] else #[file]
  let parts ← readModuleDataParts files
  let some (md, _) := parts.back? | throw <| IO.userError s!"{m}: no module data"
  unless md.isModule == (files.size == 3) do
    throw <| IO.userError s!"{m}: its .olean parts do not fit its header"
  return md

def holesType (defs : List String) : MetaM Expr := do
  let cs ← defs.mapM fun d => do
    let n := d.toName
    let some c := (← getEnv).find? n | throwError "the approved Challenge has no definition hole {n}"
    unless c.levelParams.isEmpty do throwError "the definition hole {n} has universe parameters"
    pure (mkConst n)
  match cs.reverse with
  | [] => throwError "no definition holes"
  | c :: rest =>
    let t ← rest.foldlM (fun acc x => Meta.mkAppM ``Prod.mk #[x, acc]) c
    Meta.mkEq t t

def wantTypes (env : Environment) (obligations : List (String × Expr)) (wants : List (String × Want)) :
    IO (Except String (List (String × Expr))) := do
  let mut out := #[]
  for (n, w) in wants do
    let t : Except String Expr ← match w with
      | .negated a => pure <| match obligations.lookup a with
        | some t => .ok (mkNot t)
        | none => .error s!"the approved Challenge has no obligation {a}"
      | .holes defs =>
        try
          let (t, _) ← (holesType defs).toIO { fileName := "<output check>", fileMap := default }
            { env }
          pure (.ok t)
        catch e => pure (.error s!"cannot state {n}: {e}")
    match t with
    | .ok t => out := out.push (n, t)
    | .error e => return .error e
  return .ok out.toList

def OutProblem.text : OutProblem → String
  | .missing n => s!"it must declare {n}; Lean declares nothing of that name"
  | .notTheorem n => s!"Lean declares {n}, but not as a theorem without universe parameters"
  | .differs n => s!"Lean declares {n} with another type than it must state"
  | .extra n => s!"Lean declares {n}, which it must not"
  | .imports w l => s!"it must import {w}; Lean's imports are {l}"

def OutProblem.key : OutProblem → String × String
  | .missing n => ("missing", n)
  | .notTheorem n => ("notTheorem", n)
  | .differs n => ("differs", n)
  | .extra n => ("extra", n)
  | .imports _ _ => ("imports", "")

/-! ### Probes: generated texts that the check must refuse -/

structure OutProbe where
  module : String
  gen    : Gen
  expect : List (String × String)

/-- Texts that keep what `g` wants but do not state it: each obligation replaced by `True`, a
hypothesis `False` before each theorem, and a file that ends before its theorems. `#exit` warns, and
the Challenge library makes a warning an error, so that file sets the option back. -/
def outProbes (g : Gen) (rs : List Refuted) : List OutProbe :=
  let negations := g.wants.filterMap fun | (n, .negated _) => some n | _ => none
  let holes := g.wants.filterMap fun | (n, .holes _) => some n | _ => none
  let mapped (f : Refuted → Refuted) : String := refutationChallenge g.imports (rs.map f)
  let true_ := mapped fun r => if negations.contains r.name then { r with stmt := "¬ True" } else r
  let false_ := mapped fun r => { r with stmt := "False → " ++ r.stmt }
  let exit := moduleHead g.imports ++ "\nset_option warningAsError false\n#exit\n" ++ String.join (rs.map (·.text "sorry"))
  [⟨"Challenge.OutputProbeTrue", { g with text := true_ }, negations.map (("differs", ·))⟩,
    ⟨"Challenge.OutputProbeFalse", { g with text := false_ }, (holes ++ negations).map (("differs", ·))⟩,
    ⟨"Challenge.OutputProbeExit", { g with text := exit }, (holes ++ negations).map (("missing", ·))⟩]

#guard outProblems (· == ·) [("Mitos.Refute.t", "¬ P"), (holesName, "H")] ["Mitos.Core"]
    ["Init", "Mitos.Core"] [(holesName, some "H"), ("Mitos.Refute.t", some "¬ P")] == []
#guard (outProblems (· == ·) [("Mitos.Refute.t", "¬ P"), (holesName, "H"), ("Mitos.Refute.u", "¬ Q")]
    ["Mitos.Core"] ["Init"]
    [("Mitos.Refute.t", some "False → ¬ P"), ("Mitos.Refute.u", none), ("Mitos.Impl.x", some "X")]).map
      (·.key) ==
  [("differs", "Mitos.Refute.t"), ("missing", holesName), ("notTheorem", "Mitos.Refute.u"),
    ("extra", "Mitos.Impl.x"), ("imports", "")]

end Mutants.Output
