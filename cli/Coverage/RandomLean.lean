module

public import Coverage.Random
public import Coverage.RandomC
public import Coverage.RandomGo

public section

/-!
# Programs in Lean that nobody chose

Lean has no calls to run while it reads a file, so here a number and not a function goes from step to step. `A/G.lean` takes it from `target` and leaves it at a
place, such as an instance of a class, an option or a simp theorem, and `A.lean` makes `start` of it. `A/H.lean` and `A/R.lean` do the same with
`other`, or the other way round. Each step gives the number back as it was, so `start` is another number or does not compile if `target` is another
one. That decides what is true (`truth: change`), also where Lean leaves no trace.
-/

namespace Coverage.Random
open Cli.Case (File)

/-- What a value can be used for. What only the compiled program knows cannot be used while Lean reads a file, and no proof can look into it. -/
inductive Use where
  /-- The kernel can compute it. -/
  | proof
  /-- A program that runs while Lean reads the file can have it, and no proof. -/
  | read
  /-- Only the compiled program has it. -/
  | run
  deriving DecidableEq, Repr, Inhabited

def Use.rank : Use → Nat | .proof => 0 | .read => 1 | .run => 2

/-- What stays possible after two steps. -/
def Use.and (a b : Use) : Use := if a.rank ≤ b.rank then b else a

/-- What a step loses stays lost. -/
theorem Use.and_rank (a b : Use) : a.rank ≤ (a.and b).rank ∧ b.rank ≤ (a.and b).rank := by
  unfold Use.and; split <;> omega

/-- One step. In the texts `¹` is its number in the program, `²` a name that is new for each of the two chains, `³` the value that goes in, and `⁴` the number
that the value is. -/
structure LeanStep where
  name : String
  /-- What stands once in `A/S.lean`, for both chains. -/
  top : String := ""
  /-- The declarations of this step. -/
  own : String := ""
  value : String
  /-- What the value that goes in has to be good for, and what the one that comes out is good for. -/
  needs : Use := .run
  gives : Use := .proof
  deriving Inhabited

/-- Where the number waits between two files. `own` is in the first one, and `take` in the second. -/
structure LeanPlace extends LeanStep where
  take : String := ""
  /-- The tactic of `start`, if only a proof can take the number from here. -/
  proof : Option String := none
  deriving Inhabited

private def leanFill (number new value known text : String) : String :=
  String.join (text.toList.map fun c => if c == '¹' then number else if c == '²' then new else if c == '³' then value else if c == '⁴' then known else c.toString)

def leanSteps : Array LeanStep := #[
  { name := "definition", own := "def v² : Nat := ³", value := "v²" },
  { name := "abbreviation", own := "abbrev v² : Nat := ³", value := "v²" },
  { name := "function", top := "def id¹ (n : Nat) : Nat := n", value := "(id¹ ³)" },
  { name := "generic function", top := "def id¹ {α : Type} (x : α) : α := x", value := "(id¹ ³)" },
  { name := "let", value := "(let x := ³; x)" },
  { name := "where", own := "def v² : Nat := go 0\nwhere go (_ : Nat) : Nat := ³", value := "v²" },
  { name := "do", own := "def v² : Nat := Id.run do\n  let mut x := 0\n  for _ in [1] do x := ³\n  return x", value := "v²", gives := .read },
  { name := "partial", own := "partial def v² (n : Nat) : Nat := if n > 0 then v² (n - 1) else ³", value := "(v² 1)", gives := .read },
  { name := "instance", top := "class C¹ (α : Type) where\n  c : Nat", own := "structure K²\ninstance : C¹ K² := ⟨³⟩", value := "(C¹.c K²)" },
  { name := "default of a class", top := "class C¹ (α : Type) where\n  n : Nat\n  m : Nat := n", own := "structure K²\ninstance : C¹ K² where\n  n := ³", value := "(C¹.m K²)" },
  { name := "instance through another", top := "class C¹ (α : Type) where\n  c : Nat\ninstance {α : Type} [C¹ α] : C¹ (List α) := ⟨C¹.c α⟩",
    own := "structure K²\ninstance : C¹ K² := ⟨³⟩", value := "(C¹.c (List K²))" },
  { name := "default instance", top := "class C¹ (α : Type) where\n  c : α → Nat", own := "structure K²\n@[default_instance] instance : C¹ K² := ⟨fun _ => ³⟩", value := "(C¹.c (K².mk))" },
  { name := "default of a field", own := "structure K² where\n  n : Nat := ³", value := "({} : K²).n" },
  { name := "default of an argument", own := "def v² (n : Nat := ³) : Nat := n", value := "(v²)" },
  { name := "coercion", own := "structure K²\ninstance : Coe K² Nat := ⟨fun _ => ³⟩", value := "((K².mk : K²) : Nat)" },
  { name := "coercion to a function", own := "structure K²\ninstance : CoeFun K² (fun _ => Nat → Nat) := ⟨fun _ _ => ³⟩", value := "((K².mk) 0)" },
  { name := "subtype", own := "def v² : { n : Nat // n = ⁴ } := ⟨³, by decide⟩", value := "v².val", needs := .proof },
  { name := "notation", own := "set_option quotPrecheck false in\nnotation \"nt²\" => ³", value := "nt²" },
  { name := "macro", own := "macro \"mc²\" : term => `(³)", value := "mc²" },
  { name := "unification hint", value := "(m² (0 : Nat))",
    own := "structure M² where\n  a : Type\n  f : Nat\ndef q² : M² := ⟨Nat, ³⟩\ndef m² {s : M²} (_ : s.a) : Nat := s.f\nunif_hint (s : M²) where\n  s ≟ q² ⊢ s.a ≟ Nat" },
  { name := "tactic macro", own := "macro \"tc²\" : tactic => `(tactic| exact ³)\ndef v² : Nat := by tc²", value := "v²" },
  { name := "elaborator", own := "elab \"el²\" : term => return Lean.mkNatLit ³", value := "el²", needs := .read },
  { name := "elaborator and a text", own := "def v² : Nat := ³\nelab \"et²\" : term => do\n  let some v := (← Lean.getConstInfo (.mkSimple \"v²\")).value? | throwError \"no value\"\n  return v", value := "et²", needs := .proof }]

/-- A number that only the theorem `s²` gives away, and that has `³` in its proof. -/
private def hidden (rule : String) : String :=
  s!"@[irreducible] def k² : Nat := ⁴\n@[{rule}] theorem s² : k² = ⁴ := (fun (_ : ³ = ⁴) => by unfold k²; rfl) (by decide)"

def leanPlaces : Array LeanPlace := #[
  { name := "definition", own := "def p² : Nat := ³", value := "p²" },
  { name := "theorem", own := "theorem p² : ³ = ⁴ := by decide\ndef q² : { n : Nat // n = ⁴ } := ⟨_, p²⟩", value := "q².val", needs := .proof },
  { name := "option", own := "register_option p² : Nat := { defValue := ³ }\nelab \"po²\" : term => return Lean.mkNatLit (p².get (← Lean.getOptions))", value := "po²", needs := .read },
  { name := "reference that an elaborator reads", own := "initialize p² : IO.Ref Nat ← IO.mkRef ³\nelab \"pr²\" : term => return Lean.mkNatLit (← p².get)", value := "pr²", needs := .read },
  { name := "deriving handler", top := "class C¹ (α : Type) where\n  c : Nat", needs := .read, take := "structure Q² where\nderiving C¹", value := "(C¹.c Q²)",
    own := "initialize Lean.Elab.registerDerivingHandler ``C¹ fun ns => do\n  for n in ns do Lean.Elab.Command.elabCommand (← `(instance : C¹ $(Lean.mkIdent n) := ⟨$(Lean.quote (³ : Nat))⟩))\n  return true" },
  { name := "environment extension", needs := .read, value := "pe²", own := "def p² : Nat := ³\nkeep¹ p²
elab \"pe²\" : term => do\n  let some n := (kept¹.getState (← Lean.getEnv)).toList.find? (·.toString == \"p²\") | throwError \"nothing is kept\"
  unsafe Lean.Elab.Term.evalTerm Nat (Lean.mkConst ``Nat) (Lean.mkIdent n) >>= fun v => return Lean.mkNatLit v",
    top := "initialize kept¹ : Lean.SimplePersistentEnvExtension Lean.Name Lean.NameSet ← Lean.registerSimplePersistentEnvExtension {
  addEntryFn := fun s n => s.insert n, addImportedFn := fun es => es.foldl (fun s e => e.foldl (fun s n => s.insert n) s) {} }
elab \"keep¹\" x:ident : command => do\n  let n ← Lean.Elab.Command.liftCoreM (Lean.realizeGlobalConstNoOverload x)\n  Lean.modifyEnv (kept¹.addEntry · n)" },
  { name := "initialize", own := "initialize p² : Nat ← pure ³", value := "p²", gives := .run },
  { name := "export and extern", own := "@[export c_²] def p² (_ : Nat) : Nat := ³", take := "@[extern \"c_²\"] opaque q² (n : Nat) : Nat", value := "(q² 0)", gives := .run },
  { name := "implemented_by", own := "def p² (_ : Nat) : Nat := ³\n@[implemented_by p²] opaque q² (n : Nat) : Nat", value := "(q² 0)", gives := .run },
  { name := "csimp", own := "def p² (_ : Nat) : Nat := ⁴\ndef q² (_ : Nat) : Nat := ³\n@[csimp] theorem s² : @p² = @q² := rfl", value := "(p² 0)", needs := .proof, gives := .run },
  { name := "simp", own := hidden "simp", value := "k²", needs := .proof, proof := some "simp" },
  { name := "simp set", top := "register_simp_attr set¹", own := hidden "set¹", value := "k²", needs := .proof, proof := some "simp only [set¹]" },
  { name := "grind", own := hidden "grind =", value := "k²", needs := .proof, proof := some "grind" },
  { name := "simproc", own := "@[irreducible] def k² : Nat := ⁴\nsimproc s² (k²) := fun _ => return .done { expr := Lean.mkNatLit ³ }", value := "k²", needs := .read, proof := some "simp" },
  { name := "dsimproc", own := "@[irreducible] def k² : Nat := ⁴\ndsimproc s² (k²) := fun _ => return .done (Lean.mkNatLit ³)", value := "k²", needs := .read, proof := some "dsimp" }]

/-- How `start` is made of the value. -/
def leanLasts : Array LeanStep := #[
  { name := "definition", value := "def start : Nat := ³" },
  { name := "tactic", value := "def start : Nat := by exact ³" },
  { name := "theorem by decide", value := "theorem start : ³ = ⁴ := by decide", needs := .proof },
  { name := "theorem by rfl", value := "theorem start : ³ = ⁴ := rfl", needs := .proof }]

private def choose {α : Type} [Inhabited α] (xs : Array α) (needs : α → Use) (has : Use) : StateM Nat α :=
  let ys := xs.filter fun x => has.rank ≤ (needs x).rank
  return ys[← draw ys.size]!

private def chooseSteps (has : Use) (count : Nat) : StateM Nat (List LeanStep × Use) :=
  (List.range count).foldlM (init := ([], has)) fun (steps, has) _ => do
    let s ← choose leanSteps (·.needs) has
    return (steps ++ [s], has.and s.gives)

/-- The program of one seed. -/
def leanProgram (seed : Nat) : Made := Id.run do
  let act : StateM Nat Made := do
    for _ in List.range 4 do discard <| draw 2
    let (before, has) ← chooseSteps .proof (← draw 3)
    let place ← choose leanPlaces (·.needs) has
    let (behind, has) ← if place.proof.isSome then pure ([], has) else chooseSteps (has.and place.gives) (← draw 3)
    let last ← match place.proof with
      | some tactic => pure { name := tactic.replace "¹" "", value := s!"theorem start : ³ = ⁴ := by {tactic}" }
      | none => choose leanLasts (·.needs) has
    let gets := (← draw 3) != 0
    let steps := before ++ behind
    let n := toString steps.length
    let through (letter known : String) (i : Nat) (steps : List LeanStep) (value : String) : List String × String :=
      steps.zipIdx i |>.foldl (init := ([], value)) fun (lines, value) (s, i) =>
        let put := leanFill (toString i) s!"{letter}{i}" value known
        (lines ++ [put s.own], put s.value)
    let file (path import_ : String) (parts : List String) : File := ⟨path, ("\n\n".intercalate (s!"import {import_}" :: parts.filter (· != ""))).splitOn "\n"⟩
    let chain (number known letter giver taker : String) (name : String) : List File :=
      let at_ (value : String) := leanFill n letter value known
      let (given, value) := through letter known 0 before number
      let (taken, called) := through letter known before.length behind (at_ "" place.value)
      [file s!"A/{giver}.lean" "A.S" (given ++ [at_ value place.own]),
        file taker s!"A.{giver}" (at_ "" place.take :: taken ++ [(at_ called last.value).replace " start :" s!" {name} :"])]
    let target := ("target", "7")
    let other := ("other", "5")
    let (mine, rest) := if gets then (target, other) else (other, target)
    let top := (steps.zipIdx.map fun (s, i) => leanFill (toString i) "" "" "" s.top) ++ [leanFill n "" "" "" place.top]
    return { steps := s!"place: {place.name}" :: steps.map (·.name) ++ [s!"end: {last.name}"], truth := some "change", files :=
      [file "A/S.lean" "Lean" (["def target : Nat := 7", "def other : Nat := 5"] ++ top)] ++ chain mine.1 mine.2 "a" "G" "A.lean" "start" ++ chain rest.1 rest.2 "b" "H" "A/R.lean" "rest" ++
      (if last.value.startsWith "def" then [⟨"O.lean", ["import A", "", "def main : IO Unit := IO.println start"]⟩] else []) ++
      [⟨"lakefile.toml", ["name = \"a\"", "defaultTargets = [\"A\"]", "", "[[lean_lib]]", "name = \"A\"", "globs = [\"A.*\"]"] ++
        if last.value.startsWith "def" then ["", "[[lean_exe]]", "name = \"o\"", "root = \"O\""] else []⟩] }
  return (act.run seed).1

/-- Who makes programs, for each language. -/
def makers : List Maker := (goMore :: vocabularies).map (fun v => ⟨v.language, program v⟩) ++ [⟨"lean", leanProgram⟩] ++ cMakers

end Coverage.Random
