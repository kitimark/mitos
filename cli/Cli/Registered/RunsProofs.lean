module

public import Cli.Registered.Runs

/-! # What runs in place of a declaration is not lost -/

set_option autoImplicit false

public section

namespace Registered
open Lean

theorem mem_grouped {β : Type} {xs : List (String × β)} {k : String} {v : β} : v ∈ (grouped xs).getD k [] ↔ (k, v) ∈ xs := by
  suffices ∀ m : Std.HashMap String (List β), v ∈ (xs.foldl (fun m (k, v) => m.insert k (v :: m.getD k [])) m).getD k [] ↔ v ∈ m.getD k [] ∨ (k, v) ∈ xs by
    simpa [grouped] using this ∅
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases h : x.1 = k
    · subst h; simp [or_assoc, or_left_comm, Prod.ext_iff]
    · have h' : ¬ k = x.1 := fun e => h e.symm
      simp [h, h', Prod.ext_iff]

/-- **Each pair with one C name is there, and no other.** -/
theorem mem_joined {externs : List (Name × List String)} {exports : List (String × Name)} {f g : Name} :
    (f, g) ∈ joined externs exports ↔ ∃ cs c, (f, cs) ∈ externs ∧ c ∈ cs ∧ (c, g) ∈ exports := by
  simp only [joined, List.mem_flatMap, List.mem_map, mem_grouped, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f', cs⟩, hf, c, hc, g', hg, rfl, rfl⟩; exact ⟨cs, c, hf, hc, hg⟩
  · rintro ⟨cs, c, hf, hc, hg⟩; exact ⟨(f, cs), hf, c, hc, g, hg, rfl, rfl⟩

/-- **C code that has the name of `f` and code that has the name of `g` is enough** for a hole from `f` to `g`. This does not see a name that C puts
together, or C code outside of the project. -/
theorem throughC_covers {externs : List (Name × List String)} {exports : List (String × Name)} {words : Std.HashSet String} {f g : Name}
    {cs : List String} {c d : String} (hf : (f, cs) ∈ externs) (hc : c ∈ cs) (hw : c ∈ words) (hg : (d, g) ∈ exports) (hd : d ∈ words) :
    ∃ gs, (f, gs) ∈ throughC externs exports words ∧ g ∈ gs := by
  have hm : g ∈ (exports.filter fun (c, _) => words.contains c).map (·.2) :=
    List.mem_map.2 ⟨(d, g), List.mem_filter.2 ⟨hg, by simpa using hd⟩, rfl⟩
  refine ⟨_, ?_, hm⟩
  unfold throughC
  rw [ite_eq_right (by simpa using List.ne_nil_of_mem hm)]
  exact List.mem_map.2 ⟨(f, cs), List.mem_filter.2 ⟨hf, by simpa using ⟨c, hc, hw⟩⟩, rfl⟩

/-- **Only a function that is known to read a reference and nothing more is left out.** -/
theorem mem_filled {uses : List (Name × Name × Bool)} {ref user : Name} :
    (ref, user) ∈ filled uses ↔ (user, ref, false) ∈ uses ∧ user ≠ ref := by
  simp only [filled, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, r, b⟩, h, he⟩
    cases b <;> simp at he
    obtain ⟨hn, rfl, rfl⟩ := he
    exact ⟨h, hn⟩
  · rintro ⟨h, hn⟩; exact ⟨_, h, by simp [hn]⟩

end Registered
