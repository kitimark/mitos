module

public import Ir.Rows.Http
public import Ir.Found

public section

/-!
# From the steps of a program to the name of an operation

`found` says that the values at a place have each text that the program can make there, and `client_named` that the name of a value takes each address that the value
can be. Together: **an address that the program can make is in one of the names, or the place is open, or one of its values has no name.** Who asks for the names treats
a value without a name as open too (`Web.sends` gives `none`).
-/

namespace Ir.Rows.Http
open Ir Cli.Route

/-- The texts of these pieces if each part that is not known is one part of a path, as `readers/README.md` assumes. -/
inductive Fits : List String → String → Prop
  | one {p} : Fits [p] p
  | part {p x t ps} : Part x.toList → Fits ps t → Fits (p :: ps) (p ++ (x ++ t))

/-- Nothing new comes from that: these are texts of the pieces. -/
theorem Fits.lang {ps s} (h : Fits ps s) : Lang ps s := by
  induction h with
  | one => exact .one
  | part _ _ ih => exact .more ih

theorem known_cons {p q : String} {ps} : known (p :: q :: ps) = p.toList.map some ++ none :: known (q :: ps) := rfl

theorem fills_some (l : List Char) : Fills (l.map some) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .char ih

theorem Fits.fills {ps s} (h : Fits ps s) : Fills (known ps) s.toList := by
  induction h with
  | @one p => exact fills_some p.toList
  | @part p x t ps hx h ih =>
    obtain ⟨q, qs, rfl⟩ : ∃ q qs, ps = q :: qs := by cases h <;> exact ⟨_, _, rfl⟩
    rw [known_cons]; simp only [String.toList_append]
    exact (fills_some p.toList).append (.part hx ih)

/-- So such a text is one that `client_named` speaks of. In `["", "/users"]` the value in front is a base, and `Makes.base` is for that. -/
theorem Fits.makes {folder ps s} (h : Fits ps s) (n : ∀ t, known ps ≠ none :: some '/' :: t) : Makes folder (known ps) s.toList := .fills n h.fills

/-- **Each address that the program can make is in a name, or the place is open.** `folder`: where the page is that asks. -/
theorem sent_named {T : Protocol} {W : World} {R : Read} {B : Tables R} {S : Sol} {needs : List Name} (fit : Ir.Fits R W) (pr : Promise T W) (k : Checked T B S needs)
    (all : ∀ p, S.need p = true → p ∈ needs) {p : Name} {s : String} (h : Holds T W (.can p (.text s))) (n : S.need p = true) :
    Open S p ∨ ∃ v ∈ S.vals p, Lang v.pieces s ∧
      ∀ folder m o, Makes folder (known v.pieces) s.toList → client m (known v.pieces) = some o → o.takes ⟨m, asked folder s.toList⟩ = true := by
  refine (found fit pr k all h n).imp_right fun ⟨v, hv, c⟩ => ⟨v, hv, c.lang (by exact .one), fun _ _ _ a b => client_named a b⟩

/-- info: 'Ir.Rows.Http.sent_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent_named

end Ir.Rows.Http
