module

public import Lean.Data.Json
public import Mathlib.Data.List.Basic

/-!
# What a solution must prove, as one value

`lake comparator` takes a Challenge, whose definitions and proofs are `sorry`, and a configuration
that names the declarations to compare. A declaration of the Challenge that the configuration does not
name, and that no named one's type reaches, passes unchecked. `Contract.source` and `Contract.config`
generate both from one `Contract`, and the names in the configuration are exactly the declarations of
the Challenge (`Contract.mem_targets`). `Contract.configFor` names the targets it is given: gate 6's
examples run uses it to compare one declaration of a Challenge that a later run compares whole.

The Challenge needs its `sorry`: the comparator refuses a definition whose body is anything else and
an axiom where the solution has a theorem, and a Challenge with a real proof would pass as its own
solution. It is only ever written to a judging directory, or for core to `core/.lake/challenge/`, which
Git ignores (`MitosGate.CoreContract`).
-/

public section

namespace MitosGate

def permittedAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

def quote (s : String) : String := "\"" ++ s ++ "\""

/-- A declaration of a Challenge, by its full name, with its type as Lean text. The generated text
declares it from `_root_`, and `type` should name every constant from `_root_` too. `theorem p.sound`
would open namespace `p` while elaborating its type, and Lean would look `_root_.Mitos.SoundWrt` up
as `p._root_.Mitos.SoundWrt` and `Mitos.SoundWrt` as `p.Mitos.SoundWrt` first, so a judged module that
declared either would change what the Challenge states. -/
inductive Decl where
  /-- A definition that the solution fills. The comparator compares its type only. -/
  | hole (name type : String)
  /-- A theorem that the solution proves. -/
  | goal (name type : String)

def Decl.name : Decl → String
  | .hole n _ | .goal n _ => n

def Decl.text : Decl → String
  | .hole n t => s!"def _root_.{n} : {t} := sorry\n"
  | .goal n t => s!"theorem _root_.{n} : {t} := sorry\n"

/-- The declarations that one run of the comparator compares. -/
structure Targets where
  theorems : List String
  definitions : List String

structure Contract where
  /-- The module of the generated Challenge. -/
  challenge : String
  solution  : String
  imports   : List String
  /-- Whether the Challenge has a `module` header, which core's package requires. -/
  isModule  : Bool := false
  /-- The text of the Challenge's module comment. -/
  doc       : String
  decls     : List Decl

namespace Contract

/-- The Challenge. -/
def source (c : Contract) : String :=
  let (head, keyword, scope) :=
    if c.isModule then ("module\n\n", "public import", "@[expose] public section\n\n") else ("", "import", "")
  head ++ String.join (c.imports.map (s!"{keyword} {·}\n")) ++ s!"\n/-! {c.doc} -/\n\n" ++ scope ++
    String.join (c.decls.map Decl.text)

@[expose] def targets (c : Contract) : Targets where
  theorems := c.decls.filterMap fun | .goal n _ => some n | .hole .. => none
  definitions := c.decls.filterMap fun | .hole n _ => some n | .goal .. => none

theorem mem_theorems {c : Contract} {n : String} :
    n ∈ c.targets.theorems ↔ ∃ t, .goal n t ∈ c.decls := by
  simp only [targets, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d <;> simp_all
    exact ⟨_, hd⟩
  · rintro ⟨t, h⟩
    exact ⟨_, h, rfl⟩

theorem mem_definitions {c : Contract} {n : String} :
    n ∈ c.targets.definitions ↔ ∃ t, .hole n t ∈ c.decls := by
  simp only [targets, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d <;> simp_all
    exact ⟨_, hd⟩
  · rintro ⟨t, h⟩
    exact ⟨_, h, rfl⟩

/-- The targets are exactly the declarations. -/
theorem mem_targets (c : Contract) (n : String) :
    n ∈ c.targets.theorems ∨ n ∈ c.targets.definitions ↔ n ∈ c.decls.map Decl.name := by
  rw [mem_theorems, mem_definitions, List.mem_map]
  constructor
  · rintro (⟨t, h⟩ | ⟨t, h⟩) <;> exact ⟨_, h, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    cases d with
    | hole n t => exact .inr ⟨t, hd⟩
    | goal n t => exact .inl ⟨t, hd⟩

/-- The `external_kernels` entry of a configuration, after its last key: none without kernels, so
a configuration without them is the text it was before. -/
def kernelsField : Option (List (String × List String)) → String
  | none => ""
  | some ks =>
    ",\n \"external_kernels\": " ++
      (Lean.Json.mkObj (ks.map fun (n, cmd) => (n, Lean.toJson cmd))).compress

/-- The comparator's configuration that names the targets `t` of the Challenge `challenge`. -/
def configFor (challenge solution : String) (t : Targets)
    (kernels : Option (List (String × List String)) := none) : String :=
  let names (xs : List String) := String.intercalate ", " (xs.map quote)
  s!"\{\"challenge_module\": \"{challenge}\", \"solution_module\": \"{solution}\",
 \"theorem_names\": [{names t.theorems}],
 \"definition_names\": [{names t.definitions}],
 \"permitted_axioms\": [{names permittedAxioms}]{kernelsField kernels}}
"

/-- The comparator's configuration for the whole contract. -/
def config (c : Contract) (kernels : Option (List (String × List String)) := none) : String :=
  configFor c.challenge c.solution c.targets kernels

end Contract
end MitosGate
