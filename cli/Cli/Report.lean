module

public import Cli.RuleBook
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

def Report.text (r : Report) (all : Bool) : String :=
  let reasons := match r.lacks with
    | none => []
    | some l => cutTo (if all then 100000 else 5) (((if all then id else alike) (l.opens.flatMap (·.reasons))).map ("  ? " ++ brief all ·))
  let doubt := if r.lacks.any (·.word != .canBe) && (match r.asks with | .leads _ => true | _ => false) then [] else (r.lacks.map (·.text)).toList
  let groups := r.groups.flatMap fun g =>
    s!"  {g.word}{if g.through == "" then "" else s!", {g.through}"}" :: g.lines.map ("  " ++ ·)
  "\n".intercalate (r.head :: doubt ++ reasons ++ (r.weak.map (·.2)).toList ++ r.about ++ groups ++ r.more ++
    (r.next.take 3).map ("next: " ++ ·) ++ if r.basis.isEmpty then [] else ["basis: " ++ "; ".intercalate r.basis])

/-- The fields that all answers have. The others are of the question. -/
def Report.json (r : Report) : List (String × Lean.Json) :=
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  let doubts (ds : List Book.Doubt) : Lean.Json := .arr (ds.map fun d => .mkObj [("rule", d.rule.id), ("says", d.rule.says), ("reasons", strs d.reasons), ("next", d.rule.next)]).toArray
  [("question", r.asks.text), ("result", r.head),
    ("missing", r.lacks.elim .null fun l => .mkObj [("word", l.word.text), ("opens", doubts l.opens), ("unless", doubts l.cites)]),
    ("wrong", r.weak.elim .null fun (w, _) => .mkObj [("of", w.of_), ("fits", w.fits), ("wide", w.wide)]),
    ("groups", .arr (r.groups.map fun g => .mkObj [("grade", g.word), ("through", g.through), ("count", g.names.length), ("names", strs g.names)]).toArray),
    ("next", strs r.next), ("basis", strs r.basis)]

end Cli
