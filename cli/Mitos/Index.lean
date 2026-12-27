module

public import Std.Data.HashMap
public import Mitos.Ledger

@[expose] public section

/-!
# Lookup of links by one end
-/

set_option autoImplicit false

namespace Mitos

abbrev Index := Std.HashMap Ask (List Link)

def Index.look (I : Index) (a : Ask) : List Link := I.getD a []

def Index.put (I : Index) (e : End) (l : Link) : Index :=
  let a : Ask := ⟨l.rel, e, l.near e⟩
  I.insert a (l :: I.look a)

def index : List Link → Index
  | [] => ∅
  | l :: ls => ((index ls).put .src l).put .dst l

theorem mem_look_put {I : Index} {e : End} {l x : Link} {a : Ask} :
    x ∈ (I.put e l).look a ↔ (x = l ∧ a = ⟨l.rel, e, l.near e⟩) ∨ x ∈ I.look a := by
  simp only [Index.put, Index.look, Std.HashMap.getD_insert, beq_iff_eq]
  split
  · next h => subst h; simp
  · next h => simp only [show ¬ a = _ from fun h' => h h'.symm, and_false, false_or]

/-- The index gives what a scan of the whole ledger gives. -/
theorem mem_look {ls : List Link} {a : Ask} {x : Link} :
    x ∈ (index ls).look a ↔ x ∈ ls ∧ x.fits a = true := by
  induction ls with
  | nil => simp [index, Index.look]
  | cons l ls ih =>
    obtain ⟨r, e, n⟩ := a
    simp only [index, mem_look_put, ih, Link.fits, Bool.and_eq_true, beq_iff_eq, Ask.mk.injEq,
      List.mem_cons]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inr h, h'⟩
    · rintro ⟨rfl | h, h₁, h₂⟩
      · cases e
        · exact .inr (.inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩)
        · exact .inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩
      · exact .inr (.inr ⟨h, h₁, h₂⟩)

end Mitos
