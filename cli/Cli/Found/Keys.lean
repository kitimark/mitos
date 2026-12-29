module

public import Cli.Found.Basic
import all Cli.Found.Basic

public section

/-!
# How the names of a group are found without asking for each name

`Mitos/Regions.lean` looks names up by these keys. A key that is missing would lose a hole, so it asks for the proof that none is.
-/

namespace Cli
open Mitos

/-- What a word of a group can be compared with. -/
def nameKeys (n : Name) : List String := [lastPart n, spelling (lastPart n)]

/-- A group with words, and with no other way in, has only names that end with one of them. -/
def Group.keys (g : Group) : Option (List String) := if g.registered || g.names.isSome then none else g.words.map (·.toList)

/-- The keys of a group, by the first source that describes it. -/
def groupKeys (fs : List Found) (g : String) : Option (List String) := fs.findSome? (·.groups[g]?.bind Group.keys)

theorem groupKeys_ok {fs : List Found} {g : String} {ks : List String} {n : Name} (hk : groupKeys fs g = some ks)
    (h : fs.all (·.inside g n) = true) : ∃ k ∈ nameKeys n, k ∈ ks := by
  obtain ⟨f, hf, hk⟩ := List.exists_of_findSome?_eq_some hk
  have h := List.all_eq_true.1 h f hf
  obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.1 hk
  unfold Group.keys at hk
  split at hk
  · cases hk
  · next hn =>
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
    refine ⟨if r.loosely then spelling (lastPart n) else lastPart n, by unfold nameKeys; split <;> simp, ?_⟩
    have h := And.right (show _ ∧ _ by simpa [Found.inside, hr, hw, hn.1, hn.2] using h)
    simpa using h

end Cli
