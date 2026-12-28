module

public import Mitos.Core
public import Models.GoPattern

@[expose] public section

/-!
# Scopes in Go code

The models of hand-written Go code follow a name from where it is declared to where it is used. The
functions here read the brackets around a position and say what a name is used for. They know no
types and resolve no scope: where a use could give the name another meaning, `reads` is false, and the
model then has to leave the name alone.

A line end is not a token, and in Go it can end a statement. So a bracket belongs to the name before
it, as the arguments of a call or the body of a literal, only when the two touch, as gofmt writes them.
-/

namespace Models.GoScope

open Models.GoLex Models.GoPattern

/-- `p` holds at every position from `a` on that is below the last argument. -/
def allFrom (p : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => if a ≤ b then p b && allFrom p a b else true

theorem allFrom_iff {p : Nat → Bool} {a b : Nat} :
    allFrom p a b = true ↔ ∀ j, a ≤ j → j < b → p j = true := by
  induction b with
  | zero => exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ b ih =>
    unfold allFrom
    split
    · rw [Bool.and_eq_true, ih]
      refine ⟨fun ⟨hb, h⟩ j ha hj => ?_, fun h => ⟨h b ‹_› (Nat.lt_succ_self b),
        fun j ha hj => h j ha (Nat.lt_succ_of_lt hj)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j ha hj
      · exact hb
    · rename_i hab
      exact ⟨fun _ j ha hj => absurd (Nat.le_trans ha (Nat.le_of_lt_succ hj)) hab, fun _ => rfl⟩

/-- `p` holds at some position from `a` on that is below `b`. -/
def someFrom (p : Nat → Bool) (a b : Nat) : Bool := !allFrom (fun j => !p j) a b

/-- The token before position `i` fits `p`. -/
def After (ts : List Token) (i : Nat) (p : Pat) : Bool := decide (0 < i) && At ts (i - 1) [p]

def isOpen (t : Token) : Bool := t.isPunct '(' || t.isPunct '[' || t.isPunct '{'

def isClose (t : Token) : Bool := t.isPunct ')' || t.isPunct ']' || t.isPunct '}'

/-- The first position from `i` on where the block that holds `i` ends: the bracket that closes it, or
the `case` or `default` of the next clause. `d` brackets are open. -/
def closeFrom : List Token → Nat → Nat → Option Nat
  | [], _, _ => none
  | t :: rest, i, d =>
    if isOpen t then closeFrom rest (i + 1) (d + 1)
    else if isClose t then if d = 0 then some i else closeFrom rest (i + 1) (d - 1)
    else if d = 0 && (t.isWord "case" || t.isWord "default") then some i
    else closeFrom rest (i + 1) d

/-- Where the block or the argument list that holds position `i` ends. -/
def close (ts : List Token) (i : Nat) : Option Nat := closeFrom (ts.drop i) i 0

/-- The first comma from `i` on that no bracket after `i` holds. -/
def commaFrom : List Token → Nat → Nat → Option Nat
  | [], _, _ => none
  | t :: rest, i, d =>
    if isOpen t then commaFrom rest (i + 1) (d + 1)
    else if isClose t then if d = 0 then none else commaFrom rest (i + 1) (d - 1)
    else if d = 0 && t.isPunct ',' then some i
    else commaFrom rest (i + 1) d

/-- Where argument `k` starts, counted from 0, in the list whose first token is at `i`. A comma may
follow the last argument. -/
def argument (ts : List Token) (i : Nat) : Nat → Option Nat
  | 0 => if ts[i]?.any isClose then none else some i
  | k + 1 => (commaFrom (ts.drop i) i 0).bind fun a => argument ts (a + 1) k

/-- No bracket is open at position `i`: it is not inside a function, a type or a parameter list. -/
def outside (ts : List Token) (i : Nat) : Bool :=
  (ts.take i).foldl (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0 == 0

/-- The tokens at `i` and `i + 1` touch. -/
def touches (ts : List Token) (i : Nat) : Bool :=
  ts[i]?.any fun t => ts[i + 1]?.any fun u => u.start == t.start + String.utf8Len t.text

/-- `F(`: the name at `i` is called, or declared with its parameters or with a type in brackets. -/
def called (ts : List Token) (i : Nat) : Bool := At ts (i + 1) [.punct '('] && touches ts i

/-- `x.`, and not the `x ...T` of a parameter or the `x...` of an argument. -/
def selected (ts : List Token) (j : Nat) : Bool :=
  At ts (j + 1) [.punct '.'] && !At ts (j + 2) [.punct '.']

/-- A word that a bracket can follow without being its argument list, where an assignment can start. -/
def isHeader (ts : List Token) (i : Nat) : Bool :=
  At ts i [.word "if"] || At ts i [.word "for"] || At ts i [.word "switch"] || At ts i [.word "case"]

/-- Position `j` stands right in the brackets of a group such as `const (…)`, and in no bracket inside
them. -/
def inGroup (ts : List Token) (word : String) (bracket : Char) (j : Nat) : Bool :=
  someFrom (fun k => At ts k [.word word, .punct bracket] &&
    (close ts (k + 2)).any fun z => (close ts j).any (· == z)) 0 j

/-- The use at `j` of a variable only reads it. It is a selection `x.…`, the last argument of a call
`f(x)`, or not the variable at all but a field `….x`. An assignment, a declaration, a parameter with
its type, an address and the key of a literal are none of these. -/
def reads (ts : List Token) (j : Nat) : Bool :=
  After ts j (.punct '.') || (!After ts j (.punct '&') && (selected ts j ||
    (At ts (j + 1) [.punct ')'] && !inGroup ts "const" '(' j &&
      (!After ts j (.punct '(') ||
        (After ts (j - 1) .ident && touches ts (j - 2) && !isHeader ts (j - 2))))))

/-- From position `a` up to `b`, every use of the name at `x` only reads it. -/
def kept (ts : List Token) (x a b : Nat) : Bool := allFrom (fun j => !same ts x j || reads ts j) a b

/-- The file declares the name at `q` as nothing but an imported package. Everywhere in the file it
stands beside a dot, or before the path of its import, so no variable, parameter, type or function of
the file has it. The package may still declare it in another file, and then no import of this file has
the name: whoever reads `q` as a package has to find its import. -/
def imported (ts : List Token) (q : Nat) : Bool :=
  allFrom (fun j => !same ts q j || After ts j (.punct '.') || selected ts j ||
    At ts (j + 1) [.string]) 0 ts.length

/-- `b` is in the function whose head starts at `v`, before any function or body that follows it. -/
def inBody (ts : List Token) (v b : Nat) : Bool :=
  allFrom (fun k => !(outside ts k && (At ts k [.word "func"] || After ts k (.punct '}')))) v (b + 1)

/-- The name at `n` is declared there: a function, a method, or a method of an interface. -/
def declared (ts : List Token) (n : Nat) : Bool :=
  After ts n (.word "func") ||
    (After ts n (.punct ')') && someFrom (fun j =>
      At ts j [.word "func", .punct '('] && outside ts j && close ts (j + 2) == some (n - 1)) 0 n) ||
    someFrom (fun j =>
      At ts j [.word "interface", .punct '{'] && (close ts (j + 2)).any (n < ·)) 0 n

/-- `if x :=`, `for x :=`, `switch x :=` or `…, x :=`: the variable at `v` is not declared by a
statement of its own, for the rest of the block that holds it. -/
def inHeader (ts : List Token) (v : Nat) : Bool :=
  After ts v (.word "if") || After ts v (.word "for") || After ts v (.word "switch") ||
    After ts v (.punct ',')

end Models.GoScope
