module

public import Cli.Ask
public import Mitos.Leads

public section

/-!
# `mitos ask A --to B`: whether one thing leads to another, and how
-/

namespace Cli
open Mitos

structure Led where
  asked : String
  goal : String
  result : Leads
  start : State
  back : Bool
  /-- What a `NO` is not about. -/
  limits : List String
  /-- The sentences that a "no" needs. -/
  cites : List Book.Rule := []
  /-- See `Wired.unresolved` and `Wired.resolvers`. -/
  aside : String → Bool := fun _ => false
  resolves : List String := []
  /-- What is general on the way, or nothing. -/
  through : String := ""
  /-- The rule for each reason. -/
  ruleOf : String → Book.Rule := Book.ofReason
  /-- How sure each step is. -/
  grade : Link → Book.Grade := fun _ => .written

/-- The holes that can have a link of a name that fits a pattern and that nobody listed. -/
def Wired.more (w : Wired) (asked : String) (q : Query) : List Hole := if asked.contains '*' then w.unlisted q else []

/-- What is said, before it has its words. `Cli/Proofs/Lead.lean` proves that a `NO` is one in the code. -/
def Wired.decide (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : Option Leads :=
  let q := w.query back
  let a := w.asks A B back (asked.contains '*')
  leads w.graph a.query a.starts a.goals (w.more asked q).isEmpty (w.more goal q.flip).isEmpty

/-- What the readers say of names that somebody can use without a trace. It belongs to a `NO` about them, as it does to the list of their users. -/
def Wired.notes (w : Wired) (used : List State) : List String :=
  let all := unique (used.filterMap fun s => w.note s true true)
  all.take 3 ++ if all.length > 3 then [s!"The same holds for {all.length - 3} more of these names."] else []

/-- The first step says where a way to `t` begins. -/
def begins (q : Query) (starts : List State) (t : State) (steps : List (State × Link)) : State := match steps.head? with
  | some (u, l) => (starts.find? fun s => q.wires.any fun x =>
      x.rel == l.rel && x.source == s.point && x.target == u.point && l.near (if x.back then .dst else .src) == s.name).getD t
  | none => t

/-- Two pages can send one operation, and there is a link to the route for each place. A way shows the one of its own page. -/
def ownPlaces (steps : List (State × Link)) : List (State × Link) :=
  let sends := steps.filter (·.2.rel == "sends")
  steps.map fun (s, l) => if l.rel != meets then (s, l) else match sends.find? (·.2.dst == l.src) with
    | some (_, k) => (s, { l with at_ := k.at_ })
    | none => (s, l)

/-- How one of `A` leads to one of `B`, or to a part of it (`Wired.ends`). A name with a `*` stands for all that it fits, also for names that nobody listed. -/
def Wired.lead (w : Wired) (asked goal : String) (A₀ B₀ : List State) (back : Bool) : IO Led := do
  let (A, B) := w.ends A₀ B₀ back
  let q := w.query back
  let ⟨own, starts, _⟩ := w.asks A B back (asked.contains '*')
  let some r := w.decide asked goal A B back | throw (.userError "the search did not pass its check")
  let r : Leads := match r with | .unknown near far => .unknown (near ++ w.more asked q) (far ++ w.more goal q.flip) | r => r
  let start := match r with
    | .way t steps => begins own starts t steps
    | _ => A.headD ⟨"", asked⟩
  -- The end of a name is enough in a question, so the answer says what it was.
  let whole (name : String) : List State → String
    | [s] => if name.contains '*' then name else s!"{s.point} {s.name}"
    | _ => name
  let r : Leads := match r with | .way t steps => .way (shownState t) ((ownPlaces steps).map fun (s, l) => (shownState s, l)) | r => r
  -- Both ends count, and each name that the search came to.
  let met := match r with | .way .. => [] | _ => ((ask w.graph q starts).elim [] (·.states)) ++ ((ask w.graph q.flip (w.asks A B back (asked.contains '*')).goals).elim [] (·.states)) ++ A₀ ++ B₀
  return { asked := whole asked A₀, goal := whole goal B₀, result := r, start := shownState start, back, limits := w.config.notFollowed.toList ++ w.notes (if back then A₀ else B₀)
           cites := (if w.config.notFollowed.isSome then [Book.data w.config.http] else []) ++ if (w.notes (if back then A₀ else B₀)).isEmpty then [] else [Book.noTrace]
           ruleOf := w.ruleOf, aside := w.unresolved, resolves := if met.isEmpty then [] else w.resolvers start.name (met.map (·.name))
           through := match r with | .way _ steps => w.general (steps.map (·.1)) | _ => "" }

/-- The surest way in place of the shortest one: one of links that the code writes if there is any, else one without a step to one of many. `Mitos.Answer.strong_way`
says that each step of it is a known link of this kind. It never changes a "yes" or a "no". -/
def Led.sure (l : Led) (w : Wired) (root : String) (A B : List State) : IO Led := do
  let .way _ steps := l.result | return l
  let (A, B) := w.ends A B l.back
  let ⟨q, starts, goals⟩ := w.asks A B l.back (l.asked.contains '*')
  let some a := ask w.graph q starts | return l
  let links := a.hops.map (·.2.1)
  let code ← codeOf root w.spans (links.map (·.place.path))
  let grades := w.grades l.start links code.writes
  let grade (l : Link) := grades.getD l .wide
  let try_ (ok : Book.Grade → Bool) : Option (State × List (State × Link)) := do
    let b ← ask (a.strong (ok ∘ grade)) q starts
    let t ← goals.find? (· ∈ b.states)
    return (b.first goals t, b.way (b.first goals t))
  match try_ (· == .written) <|> try_ (· != .wide) with
  | none => return { l with grade }
  | some (u, way) =>
    let shown := (ownPlaces way).map fun (s, k) => (shownState s, k)
    if way.length == steps.length && way.all fun (_, k) => steps.any (·.2 == k) then return { l with grade }
    return { l with grade, result := .way (shownState u) shown, start := shownState (begins q starts u way), through := w.general (shown.map (·.1)) }

def Led.code (l : Led) (w : Wired) (root : String) : IO Code := match l.result with
  | .way _ steps => codeOf root w.spans (steps.map (·.2.place.path))
  | _ => pure {}

/-- What a "no" needs, or where one end is not known. One end that has only sentences is enough for a "no, unless" (`Mitos.leads_unless`). -/
def Led.lacks (l : Led) : Book.Lacks :=
  let also := l.cites
  let lacks (hs : List Hole) (also : List Book.Rule := []) := walkLacks l.ruleOf l.aside hs also l.resolves
  match l.result with
  | .unknown near far => if (lacks near).word != .canBe then lacks near also else if (lacks far).word != .canBe then lacks far also else lacks (near ++ far) also
  | _ => lacks [] also

/-- Whether it is a "no", also one that needs a sentence. -/
def Led.sureNo (l : Led) : Bool := match l.result with | .way .. => false | _ => l.lacks.word != .canBe

def Led.report (l : Led) (conf : Config) (c : Code) : Report :=
  let asks : Book.Asks := .leads l.back
  let ask := s!"Does {l.asked} {if l.back then "come from" else "lead to"} {l.goal}? "
  match l.result with
  | .way t steps =>
    let of (g : Book.Grade) := steps.countP fun (_, k) => l.grade k == g
    let weak : Book.Weak := { by_ := Book.sureBy conf.readers, of_ := steps.length, fits := of .fits, wide := of .wide, routes := steps.any fun (_, k) => k.rel == meets && l.grade k == .fits }
    let line : State × Link → List String := fun (s, k) =>
      let mark := match l.grade k with | .written => "  " | .fits => "~ " | .wide => "≈ "
      s!"{mark}{s.name}  {k.place.text}" :: ((c.line k.place).map ("      " ++ ·)).toList
    { asks, head := s!"{ask}yes, in {many steps.length "step"}{if l.back then ", backwards" else ""}"
      weak := some (weak, weak.text "steps" ++ Book.conditions)
      more := (if l.through == "" then [] else [s!"This way goes through {l.through}."]) ++ s!"  {l.start.point} {l.start.name}" :: steps.flatMap line ++
        (if t.point == l.start.point then [] else [s!"The end is {t.point} {t.name}."]) ++
        if weak.fits + weak.wide == 0 then [] else ["~ only fits, ≈ is one of many that fit or behind something general"] }
  | .no given =>
    let lacks := l.lacks
    { asks, head := s!"{ask}no{lacks.cited}", lacks := some lacks, basis := Book.basis (unique (given.flatMap (·.who))) false }
  | .unknown near far =>
    let lacks := l.lacks
    if lacks.word != .canBe then { asks, head := s!"{ask}no{lacks.cited}", lacks := some lacks } else
    let count (hs : List Hole) := (unique (hs.map (·.why))).length
    { asks, head := s!"{ask}not known. No way is found, and there can be one", lacks := some lacks
      more := [s!"One end without a reason is enough for a \"no\". After the start are {count near}, and before the end {count far}."] }

def Led.json (l : Led) (r : Report) : Lean.Json :=
  let s (s : State) : Lean.Json := .mkObj [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr ((unique xs).map Lean.Json.str).toArray
  .mkObj <| r.json ++ match l.result with
    | .way t steps => [("complete", true), ("leads", "yes"), ("through", if l.through == "" then .null else l.through), ("start", s l.start), ("end", s t),
        ("way", .arr (steps.map fun (u, k) => .mkObj [("rel", k.rel), ("to", s u), ("at", k.at_), ("grade", (l.grade k).word)]).toArray)]
    -- A program that reads this may not take it for a "no".
    | .no given => [("complete", l.resolves.isEmpty), ("leads", if l.resolves.isEmpty then "no" else "unknown"), ("given", strs (given.flatMap (·.who))), ("not_followed", strs l.limits)]
    | .unknown near far => [("complete", false), ("leads", "unknown"), ("open_because", strs ((near ++ far).map (·.why)))]

end Cli
