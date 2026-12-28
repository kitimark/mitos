module

public import Models.GoScope
public import Plugins.Shared.Go.Tokens

@[expose] public section

namespace Shared.Go

open Models.GoLex Models.GoPattern Models.GoScope

/-! ## Tokens by position -/

theorem drop_of_getElem? {α : Type} {l : List α} {i : Nat} {t : α} (h : l[i]? = some t) :
    l.drop i = t :: l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hi

theorem getElem?_of_drop {α : Type} {l rest : List α} {i : Nat} {t : α}
    (h : l.drop i = t :: rest) : l[i]? = some t ∧ l.drop (i + 1) = rest := by
  have h0 : (l.drop i)[0]? = some t := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h0
  exact ⟨h0, by rw [← List.drop_drop, h]; rfl⟩

/-- `At` of the model. -/
def row (a : Array Token) : Nat → List Pat → Bool
  | _, [] => true
  | i, p :: ps =>
    match a[i]? with
    | none => false
    | some t => p.fits t && row a (i + 1) ps

theorem row_eq (a : Array Token) (i : Nat) (ps : List Pat) : row a i ps = At a.toList i ps := by
  induction ps generalizing i with
  | nil => simp [row, At, Row]
  | cons p ps ih =>
    unfold row At
    cases h : a[i]? with
    | none =>
      rw [← Array.getElem?_toList, List.getElem?_eq_none_iff] at h
      simp [Row, List.drop_eq_nil_of_le h]
    | some t =>
      rw [← Array.getElem?_toList] at h
      simp [Row, drop_of_getElem? h, ih, At]

/-- `After` of the model. -/
def after (a : Array Token) (i : Nat) (p : Pat) : Bool := decide (0 < i) && row a (i - 1) [p]

theorem after_eq (a : Array Token) (i : Nat) (p : Pat) : after a i p = After a.toList i p := by
  simp only [after, After, row_eq]

/-- `called` of the model. -/
def isCalled (a : Array Token) (i : Nat) : Bool :=
  row a (i + 1) [.punct '('] &&
    a[i]?.any fun t => a[i + 1]?.any fun u => u.start == size t.text t.start

theorem isCalled_eq (a : Array Token) (i : Nat) : isCalled a i = called a.toList i := by
  simp only [isCalled, called, touches, row_eq, size_eq, Array.getElem?_toList]

/-- `textAt` of the model. -/
def text (a : Array Token) (i : Nat) : Option Stretch :=
  match a[i]? with
  | some t => some (t.start, t.text)
  | none => none

theorem text_eq (a : Array Token) (i : Nat) : text a i = textAt a.toList i := by
  simp only [text, textAt, Array.getElem?_toList]
  cases a[i]? <;> rfl

end Shared.Go
