module

public import Cli.RuleBook
meta import Cli.RuleBook
public import Cli.Found.Basic
public import Cli.Sorts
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

/-- What the code lacks by itself (`lacks`), if that is less than what all of the answer lacks: the reasons that only the other part has, those that open it and the others. -/
structure ByItself where
  lacks : Book.Lacks
  opens : List String
  rest : List String := []

/-- What only `all` has. There is none if that is nothing. -/
def ByItself.of (own all : Book.Lacks) : Option ByItself :=
  let has := Std.HashSet.ofList ((own.opens ++ own.cites).flatMap (·.reasons))
  let more (ds : List Book.Doubt) := unique ((ds.flatMap (·.reasons)).filter (!has.contains ·))
  let a : ByItself := { lacks := own, opens := more all.opens, rest := more all.cites }
  if a.opens.isEmpty && a.rest.isEmpty then none else some a

structure Report where
  asks : Book.Asks
  /-- What a walk starts at. -/
  name : String := ""
  /-- The question in full, and its result. -/
  head : String
  /-- The calls over HTTP with the path of the route, in lines (`chainLines`). They come before all else. -/
  same : List String := []
  /-- The reasons are of an answer over HTTP, where there can be a thousand. Then each sort of them has a line. -/
  sorts : Bool := false
  /-- There is none after a "yes", which lacks nothing. -/
  lacks : Option Lacks := none
  /-- The same for what the code comes to by itself, if this is less. -/
  alone : Option ByItself := none
  /-- Where the walk stops though the program goes on: who sends a request over HTTP, with its place and its line. -/
  ends : List (String × String) := []
  /-- There is none if no name is listed. -/
  weak : Option (Weak × String) := none
  /-- The definition that was asked about. -/
  about : List String := []
  groups : List Graded := []
  /-- What belongs to the list and is no part of it. -/
  more : List String := []
  /-- Each reason over HTTP. With `--all` they are the last lines. -/
  late : List String := []
  /-- What the line "missing" says of the part over HTTP (`openOver`). -/
  over : String := ""
  /-- Where a value is called, which the question left out, since it is about names. -/
  values : List String := []
  basis : List String := []
  /-- Shorter questions, if the answer is very long. -/
  shorter : List String := []

/-- Each once with how often it is there, the most frequent first. -/
def counted (xs : List String) : List (String × Nat) :=
  let sizes := xs.foldl (init := (∅ : Std.HashMap String Nat)) fun m x => m.insert x (m.getD x 0 + 1)
  ((unique xs).map fun x => (x, sizes.getD x 0)).mergeSort fun a b => a.2 ≥ b.2

/-- What stands above the names. -/
def Graded.word (g : Graded) : String := if g.tests then "in tests" else g.grade.word

/-- At most so many lines, and then how many are left. -/
def cutTo (most : Nat) (xs : List String) (pad : String := "  ") : List String :=
  xs.take most ++ if xs.length > most then [s!"{pad}… and {xs.length - most} more (--all)"] else []

/-- **Each line is there, or the last one says how many are not.** -/
theorem cutTo_says {most : Nat} {xs : List String} {pad : String} : (cutTo most xs pad = xs ∧ xs.length ≤ most) ∨
    cutTo most xs pad = xs.take most ++ [s!"{pad}… and {xs.length - most} more (--all)"] ∧ (xs.take most).length + (xs.length - most) = xs.length := by
  unfold cutTo
  split
  · exact .inr ⟨rfl, by simp only [List.length_take]; omega⟩
  · next h => exact .inl ⟨by simp only [List.append_nil]; exact List.take_of_length_le (by omega), by omega⟩

/-- A reason of a compiler can have a page of text. Its first line says what it is about. -/
private def brief (all : Bool) (why : String) : String :=
  if all then why else
    let l := (why.splitOn "\n").headD ""
    if l.length > 200 then (l.take 200).copy ++ " …" else if l == why then l else l ++ " …"

/-- With more places than these nobody reads each one. -/
def manyPlaces : Nat := 5

/-- Why the search of a walk ended before it was through, if it did, and how many other reasons there are. -/
def Report.cut (r : Report) : Option (String × Nat) := do
  guard ([.reaches, .reachedFrom].contains r.asks)
  let all := (← (r.alone.map (·.lacks)).or r.lacks).opens.flatMap (·.reasons)
  return (← all.find? fun h => (h.splitOn Book.tooMany).length > 1, all.length - 1)

/-- What to do next, from the rules that the answer cites. A long list with many open places is no answer by itself, and a question about one name of it is. -/
def Report.next (r : Report) : List String :=
  let lacks := (r.alone.map (·.lacks)).or r.lacks
  let rules := (unique ((lacks.map fun l => (l.opens ++ l.cites).map (·.rule.next)).getD [])).filter (· != "")
  let places := ((lacks.map fun l => l.opens.flatMap (·.reasons)).getD []).length
  -- Where a part was too large, a question without values has its whole answer.
  if r.cut.isSome then s!"`{if r.asks == .reaches then s!"mitos ask {r.name} --direct" else s!"mitos uses {r.name}"}` needs no values, so this limit does not cut it. Or let this go on for longer with MITOS_FACTS=<number>, if there is memory for it" ::
    rules.filter (· != (Book.ofReason Book.tooMany).next) else
  rules ++ if !r.shorter.isEmpty then [s!"shorter: {"; ".intercalate r.shorter}"] else if [.reaches, .reachedFrom].contains r.asks && places > manyPlaces then [s!"if it is about one other name, `mitos ask {if r.asks == .reaches then "<this> --to <other>" else "<other> --to <this>"}` says yes, no or unknown, and shows the way"] else []

/-- A line that is not longer than this. -/
private def cutLine (all : Bool) (l : String) : String :=
  let most := if all then 2000 else 600
  if l.length ≤ most then l else (l.take most).copy ++ s!" … ({if all then "--json" else "--all"})"

/-- Where the lines are that are cut. `--all` has the same limit, so it is of no use here. -/
def cutHint : String := "ask about one of the names, with --in a folder or with --to. --json has all"

/-- The first of these lines that have room, at most `most`, and how many are left. -/
def fit : (room : Nat) → List String → (most : Nat := 200) → List String
  | _, [], _ => []
  | room, l :: ls, most => if l.length < room && most > 0 then l :: fit (room - l.length - 1) ls (most - 1) else [s!"… and {ls.length + 1} more lines ({cutHint})"]

/-- How many characters these lines have, each with its end. -/
def size (ls : List String) : Nat := (ls.map (·.length + 1)).sum

/-- **What is left out is said, and no answer is longer than its room.** Either each line is there, or the first ones and then the number of all others. -/
theorem fit_says (room most : Nat) (ls : List String) : (fit room ls most = ls ∧ ls.length ≤ most ∧ size ls ≤ room) ∨
    ∃ k < ls.length, k ≤ most ∧ size (ls.take k) ≤ room ∧ fit room ls most = ls.take k ++ [s!"… and {ls.length - k} more lines ({cutHint})"] := by
  induction ls generalizing room most with
  | nil => exact .inl ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | cons l ls ih =>
    unfold fit
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih (room - l.length - 1) (most - 1) with ⟨h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩
      · exact .inl ⟨by rw [h1], by simp; omega, by simp only [size, List.map_cons, List.sum_cons] at h3 ⊢; omega⟩
      · refine .inr ⟨k + 1, by simpa using hk, by omega, ?_, by simp [h3]⟩
        simp only [size, List.take_succ_cons, List.map_cons, List.sum_cons] at h2 ⊢; omega
    · exact .inr ⟨0, by simp, by simp, by simp [size], by simp⟩

/-- So many characters are an answer that somebody reads. One with 209,000 has happened. -/
def mostRead : Nat := 20000

/-- These lines if they have room, or the first of them. Then the second line says how many are left, and so does the last one: somebody may see only the top. -/
def topped (room : Nat) (ls : List String) : List String :=
  if ls.length ≤ 200 && size ls ≤ room then ls else
    let out := fit (room - 200) ls 199
    if out.length ≤ 1 then out else out.take 1 ++ out.getLast?.toList ++ out.drop 1

/-- **An answer has each line, or it says at the top and at the end how many it has not.** -/
theorem topped_says (room : Nat) (ls : List String) : topped room ls = ls ∨ ∃ k < ls.length, k ≤ 199 ∧ size (ls.take k) ≤ room - 200 ∧
    let note := s!"… and {ls.length - k} more lines ({cutHint})"
    topped room ls = if k = 0 then [note] else (ls.take k).take 1 ++ [note] ++ (ls.take k).drop 1 ++ [note] := by
  unfold topped
  split
  · exact .inl rfl
  · next h =>
    rcases fit_says (room - 200) 199 ls with ⟨_, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩
    · exact absurd (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) h
    · refine .inr ⟨k, hk, h1, h2, ?_⟩
      have hl : (ls.take k).length = k := by simp; omega
      simp only [h3]
      by_cases h0 : k = 0
      · simp [h0]
      · have : 1 ≤ (ls.take k).length := by omega
        simp only [List.length_append, hl, List.length_singleton, h0, ite_false, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.toList_some]
        rw [ite_eq_right (by omega), List.take_append_of_le_length this, List.drop_append_of_le_length this]
        simp [List.append_assoc]

/-- The lines of an answer for people. `share` is for how many answers there is room. -/
def readable (all : Bool) (share : Nat) (ls : List String) : List String := topped (max 2000 (mostRead / share)) (ls.map (cutLine all))

/-- In how many places these reasons are. One place can have two of them. -/
private def placesIn (reasons : List String) : Nat := (unique (reasons.map fun r => (r.splitOn " ").headD "")).length

/-- How much is open over HTTP: reasons, and places that only are not resolved. -/
def openOver (hard soft : Nat) : String :=
  if hard > 0 then s!"over HTTP can be, for {many hard "reason"} (below)" else if soft > 0 then s!"over HTTP {many soft "place"} not resolved (below)" else ""

/-- The line "missing". It stands right below the calls over HTTP, so a "none" says that it is about the code, if over HTTP something can be missing. -/
def missingLine (l : Lacks) (over : String) : String :=
  let t := l.text
  if over == "" || l.word == .canBe then t else
    if l.word == .resolved then match t.splitOn ". Not resolved" with
      | [a, b] => s!"{a}; {over}. Not resolved{b}"
      | _ => s!"{t}; {over}"
    else s!"{t.replace "missing: none" "missing: none in the code"}; {over}"

#guard missingLine { word := .none } "" == "missing: none" && missingLine { word := .none } (openOver 78 3) == "missing: none in the code; over HTTP can be, for 78 reasons (below)" &&
  missingLine { word := .none } (openOver 0 1) == "missing: none in the code; over HTTP 1 place not resolved (below)" && openOver 0 0 == ""

/-- What the lines are about that the reader looks at first. -/
def Report.first (r : Report) : Option Lacks := (r.alone.map (·.lacks)).or r.lacks

/-- A "none" about names does not speak of who runs at a call of a value, so the line says what it is about. -/
def byNameLine (line : String) (values : List String) : String := match values with
  | [] => line
  | v :: vs =>
    let (first, rest) := match line.splitOn "\n" with | [] => ("", []) | l :: ls => (l, ls)
    "\n".intercalate (s!"{first.replace "missing: none" "missing: none by name"}; what is called as a value at {if vs.isEmpty then v else s!"{vs.length + 1} places, such as {v},"} is not looked at, and --signature asks it" :: rest)

#guard byNameLine "missing: none" [] == "missing: none" && byNameLine "missing: none" ["a.go:3"] == "missing: none by name; what is called as a value at a.go:3 is not looked at, and --signature asks it" &&
  byNameLine "missing: can be, for 2 reasons\nunless x" ["a.go:3", "a.go:4"] == "missing: can be, for 2 reasons; what is called as a value at 2 places, such as a.go:3, is not looked at, and --signature asks it\nunless x"

/-- What the line "missing" adds if the code by itself lacks less than all of the answer. A "none" says what it is about, so nobody looks on for what only a library leads to. -/
def aloneLine (back : Bool) (line : String) (opens rest : Nat) : String :=
  let none_ := "missing: none"
  let read := " in the code that was read"
  let all := s!"or what only a library leads to: {if opens > 0 then s!"can be, for {many opens "more reason"}" else s!"none, unless {many rest "more place"} {if rest == 1 then "has" else "have"} another one"} (--all)"
  if line.startsWith none_ then
    let rest := (line.drop none_.length).copy
    let rest := if rest.startsWith " in the code;" then (rest.drop 12).copy else if rest.startsWith read then (rest.drop read.length).copy else rest
    s!"{none_} for what {if back then "comes here" else "the code reaches"} by itself{rest}\nf{all}"
  else s!"{line}\nf{all}"

#guard aloneLine false "missing: none" 31 4 == "missing: none for what the code reaches by itself\nfor what only a library leads to: can be, for 31 more reasons (--all)" &&
  aloneLine true "missing: none in the code; over HTTP can be" 1 0 == "missing: none for what comes here by itself; over HTTP can be\nfor what only a library leads to: can be, for 1 more reason (--all)" &&
  aloneLine false "missing: none in the code that was read\nunless x" 0 2 == "missing: none for what the code reaches by itself\nunless x\nfor what only a library leads to: none, unless 2 more places have another one (--all)"

/-- All but the last lines, `next` and `basis`. -/
def Report.body (r : Report) (all : Bool) : List String :=
  -- That the search ended before it was through is a word about all that is here, so it stands in front of the places.
  let of_ (l : Lacks) := let (cut, others) := (l.opens.flatMap (·.reasons)).partition fun h => (h.splitOn Book.tooMany).length > 1; cut ++ others
  let reasons (all : Bool) := match r.first with
    | none => []
    | some l => if r.sorts && !all then cutTo 5 ((bySort (of_ l)).map ("  ? " ++ sortLine ·)) else cutTo (if all then 100000 else 5) (((if all then id else alike) (of_ l)).map ("  ? " ++ brief all ·))
  -- One line for each kind, with its nearest place. `--all` has all of them.
  let kind := fun (all : Bool) (d : Book.Doubt) => match d.reasons with
    | [] => [s!"  ? {d.rule.says}"]
    | r :: rs => if all then s!"  ? {d.rule.says}:" :: (r :: rs).map ("    " ++ ·) else
      [s!"  ? {d.rule.says}{let n := placesIn (r :: rs); if n < 2 then "" else s!" ({n} places)"}: {brief all r}"]
  let isWalk := match r.asks with | .reaches | .reachedFrom | .leads _ => true | _ => false
  let places (all : Bool) := match r.first with
    | some l =>
      if l.word == .resolved || !l.by_.isEmpty && !isWalk then l.cites.flatMap (kind all)
      else if l.by_.isEmpty || l.cites.isEmpty then [] else
        let n := placesIn (l.cites.flatMap (·.reasons))
        [s!"  ? and {n} {if n == 1 then "place" else "places"} that {" or ".intercalate l.by_} does not resolve"]
    | none => []
  let back := match r.asks with | .reachedFrom | .leads true => true | _ => false
  let alone (line : String) := (r.alone.map fun a => aloneLine back line a.opens.length a.rest.length).getD line
  let doubt := if r.first.any (fun l => l.word != .canBe && !l.free) && (match r.asks with | .leads _ => true | _ => false) then [] else (r.first.map fun l => byNameLine (alone (missingLine l r.over)) r.values).toList
  let besides (g : Graded) := g.grade == .given && g.lines.isEmpty
  let groups := (r.groups.filter (!besides ·)).flatMap fun g =>
    (if g.grade == .given then s!"  {g.through}" else s!"  {g.word}{if g.through == "" then "" else s!", {g.through}"}") :: g.lines.map ("  " ++ ·)
  -- It comes first: "none" is about the names that the walk can come to.
  let ends := if r.ends.isEmpty then [] else
    let line := fun ((n, l) : String × String) => s!"{n}  {l}"
    let first := if all then r.ends else r.ends.take 1
    s!"ends at HTTP, which is not followed. {if r.ends.length == 1 then "One name sends" else s!"{r.ends.length} names send"} a request: {line (r.ends.headD ("", ""))}" :: (first.drop 1).map ("  " ++ line ·) ++
      if r.ends.length > first.length then [s!"  … and {r.ends.length - first.length} more (--all)"] else []
  -- There can be a thousand reasons, and the limit of an answer must not cut a name for one. So with `--all` each of them stands at the end, if they are more than ten.
  let whole := reasons true ++ places true
  let first := if all && whole.length ≤ 10 then whole else reasons false ++ places false
  let top := if all then first.map fun l => if l.startsWith "  … and" then l.replace "(--all)" "(at the end)" else l else first
  let only := match r.alone with | some a => "  For what only a library leads to:" :: (a.opens ++ a.rest).map ("  ? " ++ ·) | none => []
  let late := if all then (if whole == first then [] else whole) ++ r.late ++ only else []
  -- Of a part that is too large there can be hundreds of names and thousands of reasons, which say little. What the code writes is true all the same.
  if let (some (why, others), false) := (r.cut, all) then
    let (sure, rest) := r.groups.partition (·.grade == .written)
    let less := (rest.map (·.names.length)).sum
    r.head :: r.same ++ ends ++ [s!"missing: can be: {why}{if others == 0 then "" else s!". There {if others == 1 then "is 1 more reason" else s!"are {others} more reasons"} (--all)"}"] ++ r.about ++
      sure.flatMap (fun g => s!"  {g.word}{if g.through == "" then "" else s!", {g.through}"}" :: g.lines.map ("  " ++ ·)) ++
      (if less == 0 then [] else [s!"  less sure: {many less "name"}, not shown (--all)"]) ++ r.more
  else
  -- The count of what only a library leads to is a part of the first line. Below the lists nobody saw it.
  r.head :: (r.groups.filter besides).map (·.through) ++ r.same ++ ends ++ doubt ++ top ++ (r.weak.map (·.2)).toList ++ r.about ++ groups ++ r.more ++ if late.isEmpty then [] else "Each place where a link can be missing:" :: late

def Report.nextLines (r : Report) : List String := (r.next.take 3).map ("next: " ++ ·)
def Report.basisLines (r : Report) : List String := if r.basis.isEmpty then [] else ["basis: " ++ "; ".intercalate r.basis]

def Report.text (r : Report) (all : Bool) : String := "\n".intercalate (readable all 1 (r.body all) ++ r.nextLines ++ r.basisLines)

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
    | .ok r => "\n".intercalate (readable all rs.length (r.body all) ++ (if next.isSome then [] else r.nextLines) ++ if basis.isSome then [] else r.basisLines)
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
    ("missing_by_itself", r.alone.elim .null fun ⟨l, _, _⟩ => .mkObj [("word", l.word.text), ("opens", doubts l.opens), ("unless", doubts l.cites)]),
    ("ends_at_http", .arr (r.ends.map fun (n, l) => .mkObj [("name", n), ("at", (l.splitOn "  ").headD "")]).toArray),
    ("wrong", r.weak.elim .null fun (w, _) => .mkObj [("of", w.of_), ("fits", w.fits), ("wide", w.wide)]),
    ("groups", .arr (r.groups.map fun g => .mkObj [("grade", g.word), ("through", g.through), ("count", g.names.length), ("names", strs g.names)]).toArray),
    ("next", strs r.next), ("basis", strs r.basis)]

end Cli
