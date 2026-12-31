module

public import Cli.RuleBook
meta import Cli.RuleBook
public import Cli.Found.Basic
public import Lean.Data.Json

public section

/-!
# What `ask`, `ask --to` and `uses` answer, as text and as JSON

One form for all three. The first line is the question with its result. Then come the two doubts, the names in groups with the surest first, what to do next,
and what the answer rests on. This file knows no graph.
-/

namespace Cli
open Book (Grade Lacks Weak)

/-- Names that are equally sure. -/
structure Graded where
  grade : Grade
  /-- They are tests, sure or not. Then `grade` says nothing, and a line says so if it is not `written`. -/
  tests : Bool := false
  /-- What the names have in common, such as the interface that all of them fit. -/
  through : String := ""
  names : List String
  /-- What is shown of them. -/
  lines : List String

structure Report where
  asks : Book.Asks
  /-- The question in full, and its result. -/
  head : String
  /-- There is none after a "yes", which lacks nothing. -/
  lacks : Option Lacks := none
  /-- There is none if no name is listed. -/
  weak : Option (Weak × String) := none
  /-- The definition that was asked about. -/
  about : List String := []
  groups : List Graded := []
  /-- What belongs to the list and is no part of it. -/
  more : List String := []
  basis : List String := []

/-- Each once with how often it is there, the most frequent first. -/
def counted (xs : List String) : List (String × Nat) :=
  let sizes := xs.foldl (init := (∅ : Std.HashMap String Nat)) fun m x => m.insert x (m.getD x 0 + 1)
  ((unique xs).map fun x => (x, sizes.getD x 0)).mergeSort fun a b => a.2 ≥ b.2

/-- What stands above the names. -/
def Graded.word (g : Graded) : String := if g.tests then "in tests" else g.grade.word

/-- At most so many lines, and then how many are left. -/
def cutTo (most : Nat) (xs : List String) (pad : String := "  ") : List String :=
  xs.take most ++ if xs.length > most then [s!"{pad}… and {xs.length - most} more (--all)"] else []

/-- A reason of a compiler can have a page of text. Its first line says what it is about. -/
private def brief (all : Bool) (why : String) : String :=
  if all then why else
    let l := (why.splitOn "\n").headD ""
    if l.length > 200 then (l.take 200).copy ++ " …" else if l == why then l else l ++ " …"

/-- What to do next, from the rules that the answer cites. -/
def Report.next (r : Report) : List String := (unique ((r.lacks.map fun l => (l.opens ++ l.cites).map (·.rule.next)).getD [])).filter (· != "")

/-- All but the last lines, `next` and `basis`. -/
def Report.body (r : Report) (all : Bool) : List String :=
  let reasons := match r.lacks with
    | none => []
    | some l => cutTo (if all then 100000 else 5) (((if all then id else alike) (l.opens.flatMap (·.reasons))).map ("  ? " ++ brief all ·))
  -- One line for each kind, with its nearest place. `--all` has all of them.
  let kind := fun (d : Book.Doubt) => match d.reasons with
    | [] => [s!"  ? {d.rule.says}"]
    | r :: rs => if all then s!"  ? {d.rule.says}:" :: (r :: rs).map ("    " ++ ·) else
      [s!"  ? {d.rule.says}{if rs.isEmpty then "" else s!" ({rs.length + 1} places)"}: {brief all r}"]
  let places := match r.lacks with | some l => if l.word == .resolved || !l.by_.isEmpty then l.cites.flatMap kind else [] | none => []
  let doubt := if r.lacks.any (·.word != .canBe) && (match r.asks with | .leads _ => true | _ => false) then [] else (r.lacks.map (·.text)).toList
  let groups := r.groups.flatMap fun g =>
    s!"  {g.word}{if g.through == "" then "" else s!", {g.through}"}" :: g.lines.map ("  " ++ ·)
  r.head :: doubt ++ reasons ++ places ++ (r.weak.map (·.2)).toList ++ r.about ++ groups ++ r.more

def Report.nextLines (r : Report) : List String := (r.next.take 3).map ("next: " ++ ·)
def Report.basisLines (r : Report) : List String := if r.basis.isEmpty then [] else ["basis: " ++ "; ".intercalate r.basis]

def Report.text (r : Report) (all : Bool) : String := "\n".intercalate (r.body all ++ r.nextLines ++ r.basisLines)

/-- The one list that all of these are, if they are the same. -/
def common : List (List String) → Option (List String)
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

/-- Answers about several names, each a report or why there is none. What all of them say at the end is said once, after the last one. An answer that
says nothing to do next does not count for `next`. -/
def together (rs : List (Except String Report)) (all : Bool) : String :=
  let own := rs.filterMap (·.toOption)
  let next := common ((own.map fun r => r.nextLines.mergeSort (· ≤ ·)).filter (!·.isEmpty))
  let basis := common (own.map (·.basisLines))
  let one : Except String Report → String
    | .error e => s!"mitos: {e}"
    | .ok r => "\n".intercalate (r.body all ++ (if next.isSome then [] else r.nextLines) ++ if basis.isSome then [] else r.basisLines)
  let last := next.getD [] ++ basis.getD []
  "\n\n".intercalate (rs.map one ++ if last.isEmpty then [] else ["\n".intercalate last])

#guard let r (n b : String) : Except String Report := .ok { asks := .uses, head := n, basis := [b] }
  together [r "a" "Go", .error "no b", r "c" "Go"] false == "a\n\nmitos: no b\n\nc\n\nbasis: Go" && together [r "a" "Go", r "c" "TS"] false == "a\nbasis: Go\n\nc\nbasis: TS"

/-- The fields that all answers have. The others are of the question. -/
def Report.json (r : Report) : List (String × Lean.Json) :=
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  let doubts (ds : List Book.Doubt) : Lean.Json := .arr (ds.map fun d => .mkObj [("rule", d.rule.id), ("says", d.rule.says), ("reasons", strs d.reasons), ("next", d.rule.next)]).toArray
  [("question", r.asks.text), ("result", r.head),
    ("missing", r.lacks.elim .null fun l => .mkObj [("word", l.word.text), ("opens", doubts l.opens), ("unless", doubts l.cites)]),
    ("wrong", r.weak.elim .null fun (w, _) => .mkObj [("of", w.of_), ("fits", w.fits), ("wide", w.wide)]),
    ("groups", .arr (r.groups.map fun g => .mkObj [("grade", g.word), ("through", g.through), ("count", g.names.length), ("names", strs g.names)]).toArray),
    ("next", strs r.next), ("basis", strs r.basis)]

/-- So many characters are an answer that somebody reads. One with 209,000 has happened. -/
def mostRead : Nat := 20000

end Cli
