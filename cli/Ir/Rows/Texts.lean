module

public import Ir.Solved

public section

/-!
# The texts at a place, by the exact rule

`Only` follows no text. But it has each way from one place to another, so the texts of one place are what the steps write on the ways to it. Only who asks for a
name pays for this. Nothing here is proved yet: the theorem that fits says that each text that can get there by `Only`'s links and by `join` is one of these.
-/

namespace Ir.Rows
open Ir Std

/-- A place by its number, or by its name if nothing leads there. -/
inductive Spot where | nr (i : Nat) | name (n : Name)
  deriving BEq, Hashable
inductive Said where | is (v : Val) | join (a b : Name)

structure Words where
  ans : Only.Ans
  /-- What is written at a place, by its number or, if it has none, by its name. -/
  says : HashMap Spot (List Said)
  /-- From where something comes to a place. -/
  back : HashMap Nat (List Nat)

def Words.id (W : Words) (p : Name) : Spot := match W.ans.place[p]? with | some i => .nr i | none => .name p

def words (X : Only.Ans) (us : List Unit) : Words := Id.run do
  let id (p : Name) : Spot := match X.place[p]? with | some i => .nr i | none => .name p
  let mut says := ∅
  for u in us do for s in u.steps do
    match s with
    | .is d v => if v.words then says := says.insert (id d) (.is v :: says.getD (id d) [])
    | .join d a b => says := says.insert (id d) (.join a b :: says.getD (id d) [])
    | _ => pure ()
  let mut back := ∅
  for i in [0:X.to.size] do for j in X.to[i]!.list do back := back.insert j (i :: back.getD j [])
  return { ans := X, says, back }

def unknown : Val := .mix ["", ""]
/-- More than this is as good as not known. -/
def most : Nat := 200

/-- All places from which something comes to this one. -/
def Words.behind (W : Words) (p : Name) : List Spot := Id.run do
  let .nr i := W.id p | return [W.id p]
  let mut seen : HashSet Nat := {i}
  let mut todo := [i]
  for _ in [0:1000000] do
    match todo with
    | [] => break
    | x :: r =>
      todo := r
      for y in W.back.getD x [] do unless seen.contains y do seen := seen.insert y; todo := y :: todo
  return seen.toList.map .nr

/-- `deep`: a text that is put together from itself, as in a loop, is not known. -/
def Words.at' (W : Words) (on : List Name) : Nat → Name → List Val
  | 0, _ => [unknown]
  | deep + 1, p => if on.contains p then [unknown] else Id.run do
    let mut out : List Val := []
    for q in W.behind p do for w in W.says.getD q [] do
      if out.length > most then return [unknown]
      match w with
      | .is v => out := v :: out
      | .join a b =>
        let xs := W.at' (p :: on) deep a; let ys := W.at' (p :: on) deep b
        for x in xs do for y in ys do
          let z := x.join y
          out := (if z.pieces.length > 12 || z.pieces.any (·.length > 2000) then unknown else z) :: out
    return out.eraseDups

/-- All values at a place, with the texts. What a library gives is not known. -/
def Words.vals (W : Words) (p : Name) : List Val :=
  let others := match W.id p with | .nr i => (Only.at' W.ans.vals i).list.filterMap (W.ans.val[·]?) | .name _ => []
  let strange := others.any fun | .any => true | .obj o _ => o == Only.outside || Only.Name.isBox o | _ => false
  (if strange then [.any] else []) ++ others.filter (· != .any) ++ W.at' [] 20 p

end Ir.Rows
