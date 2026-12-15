module

public import Lean.DeclarationRange
public import Lean.Util.FoldConsts

@[expose] public section

/-!
The implementation layer states no fact about itself (#1184). A case's hole run builds every
`Mitos/Impl/` module of the case's core, and a generated Challenge imports them all. A theorem
written in one of them that uses a constant of the layer can break when a mutant edits that
constant, and the case then reads UNBOUND instead of being judged against the Challenge.
`resolve_eq_resolveIndexed` (#1171) did that while its module was under `Mitos/Impl/`. It is under
`Mitos/Proofs/` now, which no hole run builds.

`facts` is the decision: the theorems of the layer that a user wrote and whose statement or proof
names a constant the layer declares. `mitos-mutants` reads the declarations from the approved core
as Lean built it (`decls`) and stops with exit 2 when `facts` is not empty. A theorem that Lean
generates for a definition (an equation lemma such as `eq_def` or `match_1.eq_1`, a termination
proof `_proof_N`) is not a fact: Lean records no declaration range for it, and it is generated again
from the mutated definition. Lean records one for every declaration a user writes, `private` ones
included.
-/

namespace Mutants.ImplFacts

open Lean

/-- A constant that an implementation module declares: its module, whether it is a theorem,
whether a user wrote it (Lean recorded its declaration range), and the constants its type and value
name. -/
structure Decl where
  name    : String
  module  : String
  isThm   : Bool
  written : Bool
  uses    : List String
  deriving DecidableEq, Repr

/-- Whether `d` names a constant that one of `ds` declares. -/
def usesLayer (ds : List Decl) (d : Decl) : Bool :=
  d.uses.any fun u => ds.any (·.name == u)

/-- The written theorems of `ds` that name a constant of `ds`: the facts a mutant of `ds` can
break. -/
def facts (ds : List Decl) : List Decl :=
  ds.filter fun d => d.isThm && d.written && usesLayer ds d

theorem mem_facts {ds : List Decl} {d : Decl} :
    d ∈ facts ds ↔ d ∈ ds ∧ d.isThm = true ∧ d.written = true ∧
      ∃ u ∈ d.uses, ∃ e ∈ ds, e.name = u := by
  simp [facts, usesLayer, List.any_eq_true, and_assoc]

/-- No fact means: every theorem a user wrote in the layer names only constants from outside it. -/
theorem facts_eq_nil_iff {ds : List Decl} :
    facts ds = [] ↔
      ∀ d ∈ ds, d.isThm = true → d.written = true → ∀ u ∈ d.uses, ∀ e ∈ ds, e.name ≠ u := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h d hd ht hw u hu e he heu
    exact h d (mem_facts.mpr ⟨hd, ht, hw, u, hu, e, he, heu⟩)
  · intro h d hd
    obtain ⟨hd, ht, hw, u, hu, e, he, heu⟩ := mem_facts.mp hd
    exact h d hd ht hw u hu e he heu

/-- The layer's constant of `d.uses` that `facts` found, for the message. -/
def firstUse (ds : List Decl) (d : Decl) : String :=
  (d.uses.find? fun u => ds.any (·.name == u)).getD ""

def text (ds : List Decl) (d : Decl) : String :=
  s!"core/{d.module.replace "." "/"}.lean: theorem {d.name} uses {firstUse ds d}, which a mutant " ++
    "may edit; the case would read UNBOUND, not be judged against the Challenge. State facts " ++
    "about the implementation under Mitos/Proofs/, which no hole run builds (#1184)"

/-- The constants of the modules `mods` in `env`, read from the module data that Lean wrote. IO
glue: it only reads what Lean recorded. -/
def decls (env : Environment) (mods : List String) : List Decl := Id.run do
  let mut out := #[]
  for m in mods do
    let some i := env.header.moduleNames.idxOf? m.toName | continue
    let some md := env.header.moduleData[i]? | continue
    for c in md.constants do
      let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map
        Expr.getUsedConstants).getD #[]
      let written := [OLeanLevel.exported, .server, .private].any fun level =>
        (declRangeExt.find? (level := level) env c.name).isSome
      out := out.push { name := c.name.toString, module := m, isThm := c matches .thmInfo _,
                        written, uses := (used.map (·.toString)).toList.eraseDups }
  return out.toList

private def mk (name : String) (isThm written : Bool) (uses : List String) : Decl :=
  { name, module := "Mitos.Impl.X", isThm, written, uses }

/- The shape of #1171's module: definitions, a theorem about the layer, a theorem about lists. -/
#guard (facts [mk "Mitos.Impl.resolve" false true ["List.map"],
    mk "Mitos.Impl.resolveIndexed" false true ["List.map"],
    mk "Mitos.Impl.resolve_eq_resolveIndexed" true true
      ["Eq", "Mitos.Impl.resolve", "Mitos.Impl.resolveIndexed"],
    mk "Mitos.Impl.flatMap_filter_of_nil" true true ["List.flatMap", "List.filter"]]).map (·.name) ==
  ["Mitos.Impl.resolve_eq_resolveIndexed"]
/- What Lean generates for `Impact.lean`'s `impactGo`, which names the layer: no fact. -/
#guard facts [mk "Mitos.Impl.fires" false true [], mk "Mitos.Impl.impactGo" false true ["Mitos.Impl.fires"],
  mk "Mitos.Impl.impactGo.eq_def" true false ["Mitos.Impl.impactGo"],
  mk "Mitos.Impl.impactGo._proof_4" true false ["Mitos.Impl.fires"]] == []
/- A private theorem that a user wrote is a fact. -/
#guard (facts [mk "Mitos.Impl.resolve" false true [],
    mk "_private.Mitos.Impl.X.0.Mitos.Impl.t" true true ["Mitos.Impl.resolve"]]).length == 1
#guard firstUse [mk "Mitos.Impl.resolve" false true []]
  (mk "t" true true ["Eq", "Mitos.Impl.resolve"]) == "Mitos.Impl.resolve"

end Mutants.ImplFacts
