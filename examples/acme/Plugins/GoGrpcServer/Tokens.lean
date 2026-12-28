module

public import Models.GoGrpcServer
public import Plugins.Shared.Go.Tokens

@[expose] public section

/-!
# Tests of one token

Each test reads a few tokens around a position of the array, and a theorem says which question of the
model it answers. The words are lists of characters, so a test unpacks no string.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer
open Shared.Go (size size_eq)

/-! ## Words -/

def wFunc : List Char := ['f', 'u', 'n', 'c']
def wType : List Char := ['t', 'y', 'p', 'e']
def wVar : List Char := ['v', 'a', 'r']
def wConst : List Char := ['c', 'o', 'n', 's', 't']
def wStruct : List Char := ['s', 't', 'r', 'u', 'c', 't']
def wInterface : List Char := ['i', 'n', 't', 'e', 'r', 'f', 'a', 'c', 'e']
def wCase : List Char := ['c', 'a', 's', 'e']
def wIf : List Char := ['i', 'f']
def wFor : List Char := ['f', 'o', 'r']
def wSwitch : List Char := ['s', 'w', 'i', 't', 'c', 'h']
def wChan : List Char := ['c', 'h', 'a', 'n']
def wError : List Char := ['e', 'r', 'r', 'o', 'r']
def wPackage : List Char := ['p', 'a', 'c', 'k', 'a', 'g', 'e']
def wService : List Char :=
  ['R', 'e', 'g', 'i', 's', 't', 'e', 'r', 'S', 'e', 'r', 'v', 'i', 'c', 'e']
def wRegister : List Char := ['R', 'e', 'g', 'i', 's', 't', 'e', 'r']
def wServer : List Char := ['S', 'e', 'r', 'v', 'e', 'r']

/-- The token at `i` is the word `w`. -/
def W (a : Array Token) (i : Nat) (w : List Char) : Bool :=
  match a[i]? with
  | some t => t.kind == .ident && t.text == w
  | none => false

/-- The token at `i` is the character `c`. -/
def P (a : Array Token) (i : Nat) (c : Char) : Bool :=
  match a[i]? with
  | some t => t.kind == .punct && t.text == [c]
  | none => false

/-- The token at `i` is an identifier. -/
def I (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => t.kind == .ident
  | none => false

/-- The token at `i` is a string literal. -/
def Q (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => t.kind == .interpreted || t.kind == .raw
  | none => false

/-! ## Around a position -/

/-- The token before `i` is the character `c`. -/
def PB (a : Array Token) (i : Nat) (c : Char) : Bool := decide (0 < i) && P a (i - 1) c

def WB (a : Array Token) (i : Nat) (w : List Char) : Bool := decide (0 < i) && W a (i - 1) w

def touchesF (a : Array Token) (i : Nat) : Bool :=
  match a[i]?, a[i + 1]? with
  | some t, some u => u.start == size t.text t.start
  | _, _ => false

def calledF (a : Array Token) (i : Nat) : Bool := P a (i + 1) '(' && touchesF a i

def selectedF (a : Array Token) (j : Nat) : Bool := P a (j + 1) '.' && !P a (j + 2) '.'

def isHeaderF (a : Array Token) (i : Nat) : Bool :=
  W a i wIf || W a i wFor || W a i wSwitch || W a i wCase

def isLastF (a : Array Token) (z : Nat) : Bool :=
  P a (z + 1) ')' || (P a (z + 1) ',' && P a (z + 2) ')')

def textF (a : Array Token) (i : Nat) : Option Stretch :=
  match a[i]? with
  | some t => some (t.start, t.text)
  | none => none

theorem getD_push {α : Type} (out : Array α) (v d : α) (i : Nat) :
    (out.push v).getD i d = if i = out.size then v else out.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem getD_toArray {α : Type} (l : List α) (d : α) (i : Nat) :
    l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

section Rows

variable (a : Array Token) (i : Nat)

theorem At_nil : At a.toList i [] = true := rfl

theorem At_cons (p : Pat) (ps : List Pat) :
    At a.toList i (p :: ps) = (a[i]?.any p.fits && At a.toList (i + 1) ps) := by
  unfold At
  rw [← Array.getElem?_toList]
  by_cases h : i < a.toList.length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem fit_word (w : String) : a[i]?.any (Pat.word w).fits = W a i w.toList := by
  unfold W; cases a[i]? <;> rfl

theorem fit_punct (c : Char) : a[i]?.any (Pat.punct c).fits = P a i c := by
  unfold P; cases a[i]? <;> rfl

theorem fit_ident : a[i]?.any Pat.ident.fits = I a i := by
  unfold I; cases a[i]? <;> rfl

theorem fit_string : a[i]?.any Pat.string.fits = Q a i := by
  unfold Q; cases a[i]? <;> rfl

theorem After_word (w : String) : After a.toList i (.word w) = WB a i w.toList := by
  unfold After WB; rw [At_cons, At_nil, fit_word, Bool.and_true]

theorem After_punct (c : Char) : After a.toList i (.punct c) = PB a i c := by
  unfold After PB; rw [At_cons, At_nil, fit_punct, Bool.and_true]

theorem After_ident : After a.toList i .ident = (decide (0 < i) && I a (i - 1)) := by
  unfold After; rw [At_cons, At_nil, fit_ident, Bool.and_true]

end Rows

theorem s_func : "func".toList = wFunc := by decide
theorem s_type : "type".toList = wType := by decide
theorem s_var : "var".toList = wVar := by decide
theorem s_const : "const".toList = wConst := by decide
theorem s_struct : "struct".toList = wStruct := by decide
theorem s_interface : "interface".toList = wInterface := by decide
theorem s_case : "case".toList = wCase := by decide
theorem s_if : "if".toList = wIf := by decide
theorem s_for : "for".toList = wFor := by decide
theorem s_switch : "switch".toList = wSwitch := by decide
theorem s_chan : "chan".toList = wChan := by decide
theorem s_error : "error".toList = wError := by decide
theorem s_package : "package".toList = wPackage := by decide
theorem s_service : "RegisterService".toList = wService := by decide
theorem s_register : "Register".toList = wRegister := by decide
theorem s_server : "Server".toList = wServer := by decide

theorem textF_eq (a : Array Token) (i : Nat) : textF a i = textAt a.toList i := by
  unfold textF textAt
  rw [Array.getElem?_toList]
  cases a[i]? <;> rfl

theorem touchesF_eq (a : Array Token) (i : Nat) : touchesF a i = touches a.toList i := by
  unfold touchesF touches
  simp only [Array.getElem?_toList, size_eq]
  cases a[i]? <;> cases a[i + 1]? <;> rfl

theorem calledF_eq (a : Array Token) (i : Nat) : calledF a i = called a.toList i := by
  simp only [calledF, called, At_cons, At_nil, fit_punct, Bool.and_true, touchesF_eq]

theorem selectedF_eq (a : Array Token) (i : Nat) : selectedF a i = selected a.toList i := by
  simp only [selectedF, selected, At_cons, At_nil, fit_punct, Bool.and_true]

theorem isHeaderF_eq (a : Array Token) (i : Nat) : isHeaderF a i = isHeader a.toList i := by
  simp only [isHeaderF, isHeader, At_cons, At_nil, fit_word, Bool.and_true, s_if, s_for, s_switch,
    s_case]

theorem isLastF_eq (a : Array Token) (i : Nat) : isLastF a i = isLast a.toList i := by
  simp only [isLastF, isLast, At_cons, At_nil, fit_punct, Bool.and_true, Nat.add_assoc]

theorem someFrom_iff {p : Nat → Bool} {a b : Nat} :
    someFrom p a b = true ↔ ∃ j, a ≤ j ∧ j < b ∧ p j = true := by
  unfold someFrom
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, allFrom_iff]
  simp

theorem same_iff {a : Array Token} {i j : Nat} : same a.toList i j = true ↔
    ∃ t u, a[i]? = some t ∧ a[j]? = some u ∧ t.kind = .ident ∧ t.text = u.text := by
  unfold same
  simp only [Array.getElem?_toList]
  cases a[i]? <;> cases a[j]? <;> simp

theorem P_ne {a : Array Token} {i : Nat} {c d : Char} (hp : P a i c = true) (hd : c ≠ d) :
    P a i d = false := by
  unfold P at hp ⊢
  cases hx : a[i]? with
  | none => rfl
  | some u =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hp
    simp [hp, hd]

theorem P_not_I {a : Array Token} {i : Nat} {c : Char} (hp : P a i c = true) : I a i = false := by
  unfold P at hp
  unfold I
  cases hx : a[i]? with
  | none => rfl
  | some u =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hp
    simp [hp]

end GoGrpcServer
