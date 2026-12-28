module

@[expose] public section

namespace MitosGate.Vendor

/-- Paths relative to the vendor root. An edge points from a file to a file it imports. -/
structure Graph where
  paths : List String
  edges : List (String × String)

namespace Graph

def Imports (g : Graph) (x y : String) : Prop := (x, y) ∈ g.edges

/-- Number sources first. A round adds every remaining file whose importers
already have a number. We *check* this proposed numbering below, so the
proof does not depend on the sorting algorithm or its bound. -/
def ordering (g : Graph) : List String :=
  g.paths.foldl (fun done _ => done ++ g.paths.filter fun p =>
    !done.contains p && g.edges.all fun (x, y) => y != p || done.contains x) []

def valid (g : Graph) (entry : String) : Bool :=
  let order := g.ordering
  g.paths.contains entry &&
    g.edges.all (fun (x, y) => g.paths.contains y && decide (order.idxOf x < order.idxOf y)) &&
    g.paths.all (fun y => y == entry || g.edges.any fun (x, z) => z == y && g.paths.contains x)

/-- All and only modules reached from the entry are present. Strictly
increasing indices along *every* import path also exclude every cycle. -/
theorem sound {g : Graph} {entry : String} (ok : g.valid entry) :
    (∀ p, p ∈ g.paths ↔ p = entry ∨ Relation.TransGen g.Imports entry p) ∧
    ∀ p, ¬ Relation.TransGen g.Imports p p := by
  simp only [valid, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.forall, Prod.exists] at ok
  obtain ⟨⟨first, step⟩, parent⟩ := ok
  let rank : String → Nat := g.ordering.idxOf
  have path {x y} (h : Relation.TransGen g.Imports x y) : y ∈ g.paths ∧ rank x < rank y := by
    induction h with
    | single e => exact step _ _ e
    | tail _ e ih =>
      obtain ⟨mem, lt⟩ := step _ _ e
      exact ⟨mem, Nat.lt_trans ih.2 lt⟩
  refine ⟨fun p => ⟨?_, ?_⟩, fun p h => Nat.lt_irrefl _ (path h).2⟩
  · generalize eq : rank p = n
    induction n using Nat.strongRecOn generalizing p with
    | ind n ih =>
      intro hp
      rcases parent p hp with same | ⟨x, _, edge, rfl, hx⟩
      · exact .inl same
      · have lt : rank x < n := eq ▸ (step _ _ edge).2
        right
        rcases ih _ lt x rfl hx with rfl | prev
        · exact .single edge
        · exact .tail prev edge
  · rintro (rfl | h)
    · exact first
    · exact (path h).1

end Graph

end MitosGate.Vendor
