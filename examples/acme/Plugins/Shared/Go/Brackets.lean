module

public import Models.GoScope
public import Plugins.Shared.Go.Rows

@[expose] public section

/-!
# Where the blocks and the lists of a Go file end

`close` and `commaFrom` of `Models.GoScope` read on from each position. `brackets` finds their answers
for every position in one pass from the end of the file. The pass keeps the answers for every number
of open brackets: opening one takes the first answer away, and closing one puts a new answer in front.
-/

namespace Shared.Go

open Models.GoLex Models.GoPattern Models.GoScope

/-! ## The tokens that open, close or divide

These run on every token, so they compare with lists of characters and unpack no string. -/

/-- `isOpen` of the model. -/
def opens (t : Token) : Bool :=
  t.kind == .punct && (t.text == ['('] || t.text == ['['] || t.text == ['{'])

theorem opens_eq (t : Token) : opens t = isOpen t := by
  unfold opens isOpen Token.isPunct
  cases t.kind == .punct <;> simp

/-- `isClose` of the model. -/
def shuts (t : Token) : Bool :=
  t.kind == .punct && (t.text == [')'] || t.text == [']'] || t.text == ['}'])

theorem shuts_eq (t : Token) : shuts t = isClose t := by
  unfold shuts isClose Token.isPunct
  cases t.kind == .punct <;> simp

/-- The token is `case` or `default`. -/
def divides (t : Token) : Bool :=
  t.kind == .ident && (t.text == ['c', 'a', 's', 'e'] ||
    t.text == ['d', 'e', 'f', 'a', 'u', 'l', 't'])

theorem divides_eq (t : Token) : divides t = (t.isWord "case" || t.isWord "default") := by
  have h1 : "case".toList = ['c', 'a', 's', 'e'] := by decide
  have h2 : "default".toList = ['d', 'e', 'f', 'a', 'u', 'l', 't'] := by decide
  simp only [divides, Token.isWord, h1, h2]
  cases t.kind == .ident <;> simp

/-! ## The table -/

/-- The first comma from `i` on that no bracket holds. -/
def comma (ts : List Token) (i : Nat) : Option Nat := commaFrom (ts.drop i) i 0

theorem close_end {ts : List Token} {i : Nat} (h : ts.length ≤ i) : close ts i = none := by
  rw [close, List.drop_eq_nil_of_le h, closeFrom]

theorem comma_end {ts : List Token} {i : Nat} (h : ts.length ≤ i) : comma ts i = none := by
  rw [comma, List.drop_eq_nil_of_le h, commaFrom]

theorem closeFrom_bounds {l : List Token} {i d z : Nat} (h : closeFrom l i d = some z) :
    i ≤ z ∧ z < i + l.length := by
  induction l generalizing i d with
  | nil => simp [closeFrom] at h
  | cons t l ih =>
    unfold closeFrom at h
    simp only [List.length_cons]
    split at h
    · have := ih h; omega
    · split at h
      · split at h
        · cases h; omega
        · have := ih h; omega
      · split at h
        · cases h; omega
        · have := ih h; omega

theorem close_bounds {ts : List Token} {i z : Nat} (h : close ts i = some z) :
    i ≤ z ∧ z < ts.length := by
  have := closeFrom_bounds h
  rw [List.length_drop] at this
  omega

/-- `closes` and `commas` hold the answers of `closeFrom` and `commaFrom` at `i`. -/
def endsOf (a : Array Token) : (i : Nat) → (closes : List Nat) → (commas : List (Option Nat)) →
    List (Option Nat × Option Nat) → List (Option Nat × Option Nat)
  | 0, _, _, out => out
  | i + 1, closes, commas, out =>
    match a[i]? with
    | none => endsOf a i closes commas out
    | some t =>
      if opens t then
        endsOf a i closes.tail commas.tail ((closes.tail.head?, commas.tail.head?.join) :: out)
      else if shuts t then endsOf a i (i :: closes) (none :: commas) ((some i, none) :: out)
      else if divides t then
        endsOf a i (i :: closes.tail) commas ((some i, commas.head?.join) :: out)
      else if t.isPunct ',' then
        endsOf a i closes (some i :: commas.tail) ((closes.head?, some i) :: out)
      else endsOf a i closes commas ((closes.head?, commas.head?.join) :: out)

theorem isPunct_of_word {t : Token} {w : String} (h : t.isWord w = true) (c : Char) :
    t.isPunct c = false := by
  simp only [Token.isWord, Bool.and_eq_true, beq_iff_eq] at h
  simp [Token.isPunct, h.1]

theorem endsOf_eq (a : Array Token) (i : Nat) (hi : i ≤ a.size) (closes : List Nat)
    (commas : List (Option Nat)) (out : List (Option Nat × Option Nat))
    (h1 : ∀ d, closes[d]? = closeFrom (a.toList.drop i) i d)
    (h2 : ∀ d, commas[d]?.join = commaFrom (a.toList.drop i) i d) :
    endsOf a i closes commas out =
      ((List.range i).map fun j => (close a.toList j, comma a.toList j)) ++ out := by
  induction i generalizing closes commas out with
  | zero => simp [endsOf]
  | succ i ih =>
    have ht : a.toList[i]? = some a[i] := by simp [Nat.lt_of_succ_le hi]
    have hd := drop_of_getElem? ht
    have go (closes' : List Nat) (commas' : List (Option Nat))
        (h1' : ∀ d, closes'[d]? = closeFrom (a.toList.drop i) i d)
        (h2' : ∀ d, commas'[d]?.join = commaFrom (a.toList.drop i) i d) :
        endsOf a i closes' commas' ((closes'.head?, commas'.head?.join) :: out) =
          ((List.range (i + 1)).map fun j => (close a.toList j, comma a.toList j)) ++ out := by
      rw [ih (by omega) _ _ _ h1' h2', List.range_succ, List.map_append, List.append_assoc]
      simp only [close, comma, ← h1', ← h2', List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.head?_eq_getElem?]
    unfold endsOf
    rw [show a[i]? = some a[i] from by simp [Nat.lt_of_succ_le hi]]
    simp only [opens_eq, shuts_eq, divides_eq]
    generalize a[i] = t at hd
    split
    · rename_i ho
      refine go closes.tail commas.tail ?_ ?_ <;> intro d <;> rw [hd]
      · rw [closeFrom, ho, List.getElem?_tail]; exact h1 _
      · rw [commaFrom, ho, List.getElem?_tail]; exact h2 _
    · rename_i ho
      split
      · rename_i hc
        refine go (i :: closes) (none :: commas) ?_ ?_ <;> intro d <;> rw [hd]
        · rw [closeFrom]
          cases d with
          | zero => simp [ho, hc]
          | succ d => simp [ho, hc, h1]
        · rw [commaFrom]
          cases d with
          | zero => simp [ho, hc]
          | succ d => simp [ho, hc, h2]
      · rename_i hc
        split
        · rename_i hw
          have hp : t.isPunct ',' = false := by
            rcases Bool.or_eq_true_iff.1 hw with hw | hw <;> exact isPunct_of_word hw _
          refine go (i :: closes.tail) commas ?_ ?_ <;> intro d <;> rw [hd]
          · rw [closeFrom]
            cases d with
            | zero => simp [ho, hc, hw]
            | succ d => simp [ho, hc, ← h1]
          · rw [commaFrom]
            simp [ho, hc, hp, h2]
        · rename_i hw
          split
          · rename_i hp
            refine go closes (some i :: commas.tail) ?_ ?_ <;> intro d <;> rw [hd]
            · rw [closeFrom]
              simp only [ho, hc, hw, Bool.and_false, Bool.false_eq_true, ite_false, h1]
            · rw [commaFrom]
              cases d with
              | zero => simp [ho, hc, hp]
              | succ d => simp [ho, hc, ← h2]
          · rename_i hp
            refine go closes commas ?_ ?_ <;> intro d <;> rw [hd]
            · rw [closeFrom]
              simp only [ho, hc, hw, Bool.and_false, Bool.false_eq_true, ite_false, h1]
            · rw [commaFrom]
              simp only [ho, hc, hp, Bool.and_false, Bool.false_eq_true, ite_false, h2]

/-- `close` and `comma` at each position. -/
structure Brackets where
  ends : Array (Option Nat × Option Nat)

def brackets (a : Array Token) : Brackets := ⟨(endsOf a a.size [] [] []).toArray⟩

namespace Brackets

def close (b : Brackets) (i : Nat) : Option Nat :=
  match b.ends[i]? with
  | some p => p.1
  | none => none

def comma (b : Brackets) (i : Nat) : Option Nat :=
  match b.ends[i]? with
  | some p => p.2
  | none => none

/-- `argument` of the model. -/
def argument (b : Brackets) (a : Array Token) (i : Nat) : Nat → Option Nat
  | 0 => if a[i]?.any isClose then none else some i
  | k + 1 =>
    match b.comma i with
    | some c => b.argument a (c + 1) k
    | none => none

/-- The table says what the model says of `ts`. -/
structure Right (b : Brackets) (ts : List Token) : Prop where
  close (i : Nat) : b.close i = Models.GoScope.close ts i
  comma (i : Nat) : b.comma i = Shared.Go.comma ts i

theorem Right.argument {b : Brackets} {a : Array Token} (h : b.Right a.toList) (i k : Nat) :
    b.argument a i k = Models.GoScope.argument a.toList i k := by
  induction k generalizing i with
  | zero => simp only [Brackets.argument, Models.GoScope.argument, Array.getElem?_toList]
  | succ k ih =>
    simp only [Brackets.argument, Models.GoScope.argument, h.comma, Shared.Go.comma]
    cases commaFrom (a.toList.drop i) i 0 <;> simp [ih]

end Brackets

theorem brackets_right (a : Array Token) : (brackets a).Right a.toList := by
  have h : (brackets a).ends =
      ((List.range a.size).map fun j => (close a.toList j, comma a.toList j)).toArray := by
    have hd : a.toList.drop a.size = [] := List.drop_eq_nil_of_le (by simp)
    rw [brackets, endsOf_eq a _ (Nat.le_refl _) [] [] [] (fun d => by simp [hd, closeFrom])
      (fun d => by simp [hd, commaFrom]), List.append_nil]
  constructor <;> intro i <;>
    simp only [Brackets.close, Brackets.comma, h, List.getElem?_toArray] <;>
    rcases Nat.lt_or_ge i a.size with hi | hi
  · simp [hi]
  · simp [hi, close_end (ts := a.toList) (by simpa using hi)]
  · simp [hi]
  · simp [hi, comma_end (ts := a.toList) (by simpa using hi)]

end Shared.Go
