module

public import Lean.Data.Json
import all Lean.Data.Json.Basic

/-!
# The built check's facts and rules (gate 2)

After gate 2's comparator run passed, the gate reads each judged module of the build (the plugin,
and every model file with a built `.olean`) in a sandboxed process of its own
(`MitosGate.BuiltScan`), which prints one `Facts` per module. This file holds those facts and the
pure rules the gate applies to them. Every rule is a closed list: a fact that no rule names as
allowed is a violation.
-/

@[expose] public section

namespace MitosGate.Built

open Lean

/-- How Lean marks a constant. The kernel checks neither a `partial` nor an `unsafe` body. -/
inductive Safety where
  | safe
  | «partial»
  | «unsafe»
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a constant, as `Lean.ConstantInfo` tells it. -/
inductive Kind where
  | defn | thm | «opaque» | «axiom» | induct | ctor | recursor | quot
  deriving DecidableEq, Repr, Inhabited

structure Const where
  name : Name
  kind : Kind
  safety : Safety
  deriving BEq, Repr, Inhabited

/-- One `@[implemented_by target] decl` entry that the module carries. `generated` is the
reader's `MitosGate.CtorIdx.generatedCtorIdxImpl` verdict: the pair is the one Lean writes for
`T.ctorIdx`, with the canonical kernel body and tag-reading implementation. -/
structure ImplPair where
  decl : Name
  target : Name
  generated : Bool
  deriving BEq, Repr, Inhabited

/-- An environment extension with entries in a judged module, named with `Name.toString`. -/
structure ExtEntries where
  name : String
  entries : Nat
  deriving BEq, Repr, Inhabited

/-- What the reader saw in one judged module. -/
structure Facts where
  name : Name
  consts : Array Const
  extensions : Array ExtEntries
  implementedBy : Array ImplPair
  /-- The names of the module's compiled (IR) declarations. -/
  compiled : Array Name
  /-- The names of `compiled` that a module the judged one imports compiles too. Lean's names
  mangle to C symbols one to one, so each is a second definition of an imported symbol. -/
  shadowed : Array Name
  deriving BEq, Repr, Inhabited

/-! ## Rules -/

inductive Rule where
  | extension
  | implementedBy
  | «unsafe»
  | unsafeRec
  | compiledName
  deriving BEq, DecidableEq, Repr

def Rule.id : Rule → String
  | .extension => "built:extension"
  | .implementedBy => "built:implemented_by"
  | .unsafe => "built:unsafe"
  | .unsafeRec => "built:unsafe_rec"
  | .compiledName => "built:compiled_name"

def Rule.all : List Rule := [.extension, .implementedBy, .unsafe, .unsafeRec, .compiledName]

theorem Rule.mem_all (r : Rule) : r ∈ Rule.all := by cases r <;> simp [Rule.all]

theorem Rule.id_injective {a b : Rule} (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Rule.id] at h)

structure Violation where
  module : Name
  rule : Rule
  subject : String
  detail : String
  deriving BEq, Repr

def Violation.render (v : Violation) : String :=
  s!"{v.rule.id} {v.module} {v.subject}: {v.detail}"

/-- The environment extensions whose entries a judged module may carry: what elaborating
ordinary definitions, structures, inductives, instances, theorems, `simp`, `grind`, `ext` and
doc comments writes at Lean v4.36.0. None of them changes which code runs for a kernel-checked
constant. `implementedByAttr` is listed only for the pairs `implementedByViolations` accepts.
Every other extension (`externAttr`, `exportAttr`, `regularInitAttr`, `builtinInitAttr`,
`Compiler.CSimp.ext`, `neverExtractAttr`, the parser, macro and elaborator tables, and any
extension a later Lean adds outside the versioned exceptions below) is a violation.
`Suite.BuiltCheck` reads an honest probe file and `accept` reads acme's build against this
list, so a toolchain bump shows each new extension honest code writes. -/
def baseExtensions : List String :=
  [ -- names, scopes, ranges, docs
    "_private.Lean.Namespace.0.Lean.namespacesExt", "Lean.protectedExt", "Lean.declRangeExt",
    "Lean.docStringExt", "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
    "Lean.deprecatedModuleExt", "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
    "_private.Lean.ExtraModUses.0.Lean.extraModUses", "Lean.Linter.lintLogExt",
    "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
    -- the kind a module's declaration had when Lean exports it as an axiom (`Lean.addDecl`)
    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
    -- declarations Lean derives for inductives, structures, matchers and recursion
    "Lean.auxRecExt", "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt", "Lean.noConfusionExt",
    "recExt", "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
    "Lean.projectionFnInfoExt", "_private.Lean.Structure.0.Lean.structureExt",
    "Lean.classExtension", "Lean.Meta.Match.Extension.extension",
    "Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.WF.eqnInfoExt",
    -- elaboration data for later proofs
    "reducibilityCore", "Lean.Meta.instanceExtension", "Lean.Meta.simpExtension",
    "Lean.Meta.completionBlackListExt", "Lean.Meta.Grind.grindExt", "Lean.Meta.Ext.extExtension",
    "Lean.backwardDefeqAttr", "Lean.defeqAttr", "Lean.Elab.Term.elabAsElim",
    "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
    -- the compiler's output for the module's own declarations, and its hints
    "Lean.IR.declMapExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt",
    "Lean.Compiler.LCNF.impureSigExt", "Lean.Compiler.LCNF.monoTypeExt",
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
    "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
    "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt", "Lean.Compiler.inlineAttrs",
    "Lean.Compiler.implementedByAttr" ]

/-- A final release of the Lean 4.37 line, `4.37.N`. Release candidates, other lines and longer
or empty patch numbers are excluded: 4.37.0 and 4.37.1 were audited (#1276, #1329), and a later
patch release of the same line keeps the same extension set. -/
def v437 (version : String) : Bool :=
  match version.splitOn "." with
  | ["4", "37", patch] => !patch.isEmpty && patch.all Char.isDigit
  | _ => false

/-- Additional metadata in the Lean 4.37 line, selected by the gate's own toolchain.

* `Elab.Structural.registerEqnsInfo` also records the recursive argument position.
  `Meta.WHNF` reads that index to decide whether to unfold a term.
* `registerSimpleScopedEnvExtensionWithSummaries` indexes exported global entries.
  `InstanceModuleSummary.addImported` and `SimpModuleSummary.addImported` use those
  indices for instance search and simplification, respectively.

These are elaborator data for the already admitted equation, instance and simp tables.
None redirects a compiled declaration. Other summaries, including compiler extensions,
need their own review. -/
def additionalExtensions (version : String) : List String :=
  if v437 version then
    ["Lean.Meta.structuralRecArgPosExt", "Lean.Meta.instanceExtension.moduleSummary",
     "Lean.Meta.simpExtension.moduleSummary"]
  else []

def allowedExtensions : List String := baseExtensions ++ additionalExtensions Lean.versionString

theorem mem_additionalExtensions_iff {version name : String} :
    name ∈ additionalExtensions version ↔
      v437 version ∧ (name = "Lean.Meta.structuralRecArgPosExt" ∨
        name = "Lean.Meta.instanceExtension.moduleSummary" ∨
        name = "Lean.Meta.simpExtension.moduleSummary") := by
  by_cases h : v437 version <;> simp [additionalExtensions, h]

theorem v437_iff {version : String} :
    v437 version ↔ ∃ patch, version.splitOn "." = ["4", "37", patch] ∧ !patch.isEmpty ∧
      patch.all Char.isDigit := by
  unfold v437
  split
  · rename_i patch h
    simp [h]
  · rename_i h
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro patch eq
    exact absurd eq (h patch)

def extensionViolations (m : Facts) : Array Violation :=
  m.extensions.filterMap fun e =>
    if e.entries == 0 || allowedExtensions.contains e.name then none
    else some ⟨m.name, .extension, e.name,
      s!"{e.entries} entries in an extension outside the closed list"⟩

/-- Lean's own pair for `T.ctorIdx` targets `T.ctorIdx._impl`, and the reader checked its shape. -/
def ImplPair.allowed (p : ImplPair) : Bool := p.generated && p.target == p.decl.str "_impl"

def implementedByViolations (m : Facts) : Array Violation :=
  m.implementedBy.filterMap fun p =>
    if p.allowed then none
    else some ⟨m.name, .implementedBy, toString p.decl,
      s!"runs {p.target} in place of its kernel-checked definition"⟩

def generatedTargets (m : Facts) : Array Name :=
  (m.implementedBy.filter ImplPair.allowed).map (·.target)

def unsafeViolations (m : Facts) : Array Violation :=
  m.consts.filterMap fun c =>
    if c.safety == .unsafe && !(generatedTargets m).contains c.name then
      some ⟨m.name, .unsafe, toString c.name,
        "an unsafe constant that no generated ctorIdx pair targets"⟩
    else none

/-- `n` is the recursion twin of `base`: Lean compiles `base` from `base._unsafe_rec` when it
exists (`Lean.Compiler.LCNF.getDeclInfo?`), with no attribute. -/
def twinOf? : Name → Option Name
  | .str base "_unsafe_rec" => some base
  | _ => none

/-- A twin is allowed when it is what Lean writes for a recursive definition: a `partial`
definition whose base is a safe definition of the same module. Gate 1 bans `partial`, so a
`partial` constant can come only from Lean's recursion elaboration. -/
def twinAllowed (m : Facts) (c : Const) (base : Name) : Bool :=
  c.kind == .defn && c.safety == .partial &&
    m.consts.any fun b => b.name == base && b.kind == .defn && b.safety == .safe

def unsafeRecViolations (m : Facts) : Array Violation :=
  m.consts.filterMap fun c =>
    match twinOf? c.name with
    | some base =>
      if twinAllowed m c base then none
      else some ⟨m.name, .unsafeRec, toString c.name,
        s!"compiled in place of {base}, but it is not the partial twin Lean writes for a recursive {base}"⟩
    | none =>
      if c.safety == .partial then
        some ⟨m.name, .unsafeRec, toString c.name, "a partial constant that is not a recursion twin"⟩
      else none

/-- The components after the last `_at_` component, where Lean's specializer names the caller
(`List.foldl._at_.GoMod.extractor.spec_0`); all of them when there is none. -/
def afterLastAt (cs : List Name) : List Name :=
  (cs.reverse.takeWhile (· != `_at_)).reverse

/-- The name whose components are `cs`. It extends the name one component at a time, since
`Name.append` reads macro scopes, and a hygienic name split into components has none. -/
def ofComponents (cs : List Name) : Name :=
  cs.foldl (fun acc c => match c with
    | .str _ s => .str acc s
    | .num _ k => .num acc k
    | .anonymous => acc) .anonymous

def ownerPart (n : Name) : Name := ofComponents (afterLastAt n.components)

def prefixes : Name → List Name
  | .anonymous => []
  | n@(.str p _) => n :: prefixes p
  | n@(.num p _) => n :: prefixes p

/-- A compiled declaration belongs to the module when a prefix of its owner part is one of the
module's constants. -/
def owned (m : Facts) (n : Name) : Bool :=
  (prefixes (ownerPart n)).any fun p => m.consts.any (·.name == p)

/-- Code compiled under a name the module does not own, or under a name an import also
compiles, could stand in for that symbol when the two are linked. -/
def compiledNameViolations (m : Facts) : Array Violation :=
  m.compiled.filterMap fun n =>
    if !owned m n then
      some ⟨m.name, .compiledName, toString n, "compiled code under a name the module does not own"⟩
    else if m.shadowed.contains n then
      some ⟨m.name, .compiledName, toString n, "compiled code under a name an imported module also compiles"⟩
    else none

def violations (m : Facts) : Array Violation :=
  extensionViolations m ++ implementedByViolations m ++ unsafeViolations m ++
    unsafeRecViolations m ++ compiledNameViolations m

/-! ## Statements -/

theorem extensionViolations_eq_empty {m : Facts} :
    extensionViolations m = #[] ↔
      ∀ e ∈ m.extensions, e.entries = 0 ∨ e.name ∈ allowedExtensions := by
  simp only [extensionViolations, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  by_cases h0 : e.entries = 0 <;> by_cases hm : e.name ∈ allowedExtensions <;> simp [h0, hm]

theorem implementedByViolations_eq_empty {m : Facts} :
    implementedByViolations m = #[] ↔ ∀ p ∈ m.implementedBy, p.allowed = true := by
  simp only [implementedByViolations, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  cases p.allowed <;> simp

theorem unsafeViolations_eq_empty {m : Facts} :
    unsafeViolations m = #[] ↔
      ∀ c ∈ m.consts, c.safety = .unsafe → c.name ∈ generatedTargets m := by
  simp only [unsafeViolations, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  by_cases hs : c.safety = .unsafe <;> by_cases hg : c.name ∈ generatedTargets m <;>
    simp [hs, hg]

theorem unsafeRecViolations_eq_empty {m : Facts} :
    unsafeRecViolations m = #[] ↔
      ∀ c ∈ m.consts, (∀ b, twinOf? c.name = some b → twinAllowed m c b = true) ∧
        (twinOf? c.name = none → c.safety ≠ .partial) := by
  simp only [unsafeRecViolations, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  cases ht : twinOf? c.name with
  | none => by_cases hp : c.safety = .partial <;> simp [hp]
  | some b => cases ha : twinAllowed m c b <;> simp

theorem compiledNameViolations_eq_empty {m : Facts} :
    compiledNameViolations m = #[] ↔ ∀ n ∈ m.compiled, owned m n = true ∧ n ∉ m.shadowed := by
  simp only [compiledNameViolations, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  cases ho : owned m n <;> by_cases hs : n ∈ m.shadowed <;> simp [hs]

/-- No rule reports a violation exactly when each of the five rules' conditions holds. -/
theorem violations_eq_empty_iff {m : Facts} :
    violations m = #[] ↔
      (∀ e ∈ m.extensions, e.entries = 0 ∨ e.name ∈ allowedExtensions) ∧
      (∀ p ∈ m.implementedBy, p.allowed = true) ∧
      (∀ c ∈ m.consts, c.safety = .unsafe → c.name ∈ generatedTargets m) ∧
      (∀ c ∈ m.consts, (∀ b, twinOf? c.name = some b → twinAllowed m c b = true) ∧
        (twinOf? c.name = none → c.safety ≠ .partial)) ∧
      (∀ n ∈ m.compiled, owned m n = true ∧ n ∉ m.shadowed) := by
  simp only [violations, Array.append_eq_empty_iff, ← extensionViolations_eq_empty,
    ← implementedByViolations_eq_empty, ← unsafeViolations_eq_empty,
    ← unsafeRecViolations_eq_empty, ← compiledNameViolations_eq_empty, and_assoc]

theorem takeWhile_self {p : α → Bool} {l : List α} (h : ∀ a ∈ l, p a) : l.takeWhile p = l := by
  simpa using List.takeWhile_append_of_pos (l₂ := []) h

theorem afterLastAt_of_not_mem {cs : List Name} (h : `_at_ ∉ cs) : afterLastAt cs = cs := by
  unfold afterLastAt
  rw [takeWhile_self (fun x hx => by
    have : x ≠ `_at_ := fun e => h (e ▸ List.mem_reverse.mp hx)
    simpa using this), List.reverse_reverse]

theorem afterLastAt_append {as bs : List Name} (h : `_at_ ∉ bs) :
    afterLastAt (as ++ `_at_ :: bs) = bs := by
  unfold afterLastAt
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.takeWhile_append_of_pos (fun x hx => by
    have : x ≠ `_at_ := fun e => h (e ▸ List.mem_reverse.mp hx)
    simpa using this)]
  simp

/-- `ownerPart n` is the name of the components after the last `_at_` component of `n`
(`afterLastAt_append`), or of all of them when there is none (`afterLastAt_of_not_mem`). -/
theorem ownerPart_eq (n : Name) : ownerPart n = ofComponents (afterLastAt n.components) :=
  rfl

#guard ownerPart `List.foldl._at_.GoMod.extractor.spec_0 == `GoMod.extractor.spec_0
#guard ownerPart `List.isPrefixOf._at_.List.isSuffixOf._at_.M.reads.spec_0.spec_0 ==
  `M.reads.spec_0.spec_0
#guard ownerPart `ToyRequire.ofLine._boxed == `ToyRequire.ofLine._boxed
#guard
  let n := Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum
    (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum `_private.P 0) "initFn") "_@") "P") 7)
    "_hygCtx") "_hyg") 2
  ownerPart n == n
#guard twinOf? `honestRun._unsafe_rec == some `honestRun
#guard twinOf? `honestRun == none

/-! ## Names in JSON

A name travels as an array of its components, strings and numbers, so that no rendering can merge
two names (`_private.….0.…` holds a number). -/

def nameParts : Name → List Json
  | .anonymous => []
  | .str p s => nameParts p ++ [.str s]
  | .num p k => nameParts p ++ [(k : Json)]

def nameToJson (n : Name) : Json := .arr (nameParts n).toArray

def nameFromParts (acc : Name) : List Json → Except String Name
  | [] => .ok acc
  | .str s :: js => nameFromParts (.str acc s) js
  | j@(.num _) :: js => do nameFromParts (.num acc (← j.getNat?)) js
  | _ :: _ => .error "a name component is neither a string nor a natural number"

def nameFromJson? (j : Json) : Except String Name := do
  nameFromParts .anonymous (← j.getArr?).toList

theorem nameFromParts_nameParts (n : Name) :
    ∀ (rest : List Json), nameFromParts .anonymous (nameParts n ++ rest) = nameFromParts n rest := by
  induction n with
  | anonymous => intro rest; rfl
  | str p s ih =>
    intro rest
    simp only [nameParts, List.append_assoc, List.singleton_append, ih]
    rfl
  | num p k ih =>
    intro rest
    simp only [nameParts, List.append_assoc, List.singleton_append, ih]
    simp only [nameFromParts]
    rfl

theorem nameFromJson_nameToJson (n : Name) : nameFromJson? (nameToJson n) = .ok n := by
  have := nameFromParts_nameParts n []
  simp only [List.append_nil] at this
  exact this.trans rfl

#guard
  let n := Name.mkNum `_private.Models.GoMod 0 ++ `Models.GoMod.x
  match nameFromJson? (nameToJson n) with
  | .ok m => m == n
  | .error _ => false

end MitosGate.Built
