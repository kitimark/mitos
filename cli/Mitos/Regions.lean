module

public import Mitos.Graph

@[expose] public section

/-!
# Whether one of many names is in a region

A real project has 5,000 groups and an answer 27,000 names. To ask for each name whether it is in each group takes minutes, so the names are looked
up by their keys.
-/

namespace Mitos
open Std

/-- The names that have each key. -/
def Graph.byKey (G : Graph) (ns : List Name) : HashMap String (List Name) :=
  ns.foldl (fun m n => (G.keyOf n).foldl (fun m k => m.insert k (n :: m.getD k [])) m) ∅

/-- `ns.any (r.has G.ledger.inGroup)`, with `ns` as a set and by key. -/
def Graph.anyIn (G : Graph) (ns : List Name) (set : HashSet Name) (keyed : HashMap String (List Name)) : Region → Bool
  | .any => !ns.isEmpty
  | .name n => set.contains n
  | .group g => match G.keysOf g with
    | some ks => ks.any fun k => (keyed.getD k []).any (G.ledger.inGroup g)
    | none => ns.any (G.ledger.inGroup g)

private theorem mem_keys {n x : Name} {k : String} (ks : List String) (m : HashMap String (List Name)) :
    x ∈ (ks.foldl (fun m k => m.insert k (n :: m.getD k [])) m).getD k [] ↔ x ∈ m.getD k [] ∨ x = n ∧ k ∈ ks := by
  induction ks generalizing m with
  | nil => simp
  | cons a ks ih =>
    rw [List.foldl_cons, ih, HashMap.getD_insert, List.mem_cons]
    by_cases h : a = k
    · subst h; simp only [beq_self_eq_true, ite_true, List.mem_cons]; grind
    · simp only [beq_iff_eq, h, ite_false]; grind

theorem Graph.mem_byKey {G : Graph} {ns : List Name} {k : String} {x : Name} : x ∈ (G.byKey ns).getD k [] ↔ x ∈ ns ∧ k ∈ G.keyOf x := by
  suffices ∀ m : HashMap String (List Name), x ∈ (ns.foldl (fun m n => (G.keyOf n).foldl (fun m k => m.insert k (n :: m.getD k [])) m) m).getD k [] ↔
      x ∈ m.getD k [] ∨ x ∈ ns ∧ k ∈ G.keyOf x by simpa [byKey] using this ∅
  induction ns with
  | nil => simp
  | cons n ns ih => intro m; rw [List.foldl_cons, ih, mem_keys, List.mem_cons]; grind

/-- **The fast way finds exactly what the plain one does.** -/
theorem Graph.anyIn_eq (G : Graph) (ns : List Name) : G.anyIn ns (.ofList ns) (G.byKey ns) = fun r => ns.any (r.has G.ledger.inGroup) := by
  funext r
  cases r with
  | any => cases ns <;> simp [anyIn, Region.has]
  | name n =>
    rw [Bool.eq_iff_iff]
    simp [anyIn, Region.has]
  | group g =>
    simp only [anyIn]
    split
    · next ks hk =>
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, mem_byKey]
      constructor
      · rintro ⟨k, -, n, ⟨hn, -⟩, h⟩; exact ⟨n, hn, h⟩
      · rintro ⟨n, hn, h⟩
        obtain ⟨k, hk, hks⟩ := G.keys_ok g ks n hk h
        exact ⟨k, hks, n, ⟨hn, hk⟩, h⟩
    · rfl

end Mitos
