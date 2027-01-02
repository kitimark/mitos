module

public import Cli.Ask
public import Mitos.Leads

public section

/-!
# `mitos ask A --to B`: whether one thing leads to another, and how
-/

namespace Cli
open Mitos

/-- What the search met from one end. -/
structure Side where
  holes : List Hole := []
  /-- Who resolved a name that it came to, if nobody can know more than that (`Wired.resolvers`). -/
  by_ : List String := []

/-- Whether this end alone settles a "no": the search met no hole, and no name of a reader that only resolves. -/
def Side.settled (s : Side) : Bool := s.holes.isEmpty && s.by_.isEmpty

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
  /-- See `Wired.unresolved`. -/
  aside : String → Bool := fun _ => false
  /-- What is known after the start, and before the end. -/
  near : Side := {}
  far : Side := {}
  /-- What is general on the way, or nothing. -/
  through : String := ""
  /-- The rule for each reason. -/
  ruleOf : String → Book.Rule := Book.ofReason
  /-- How sure each step is. -/
  grade : Link → Book.Grade := fun _ => .written
  /-- The same question without a step that only a library can take (`Wired.butLibrary`), if that is another answer. -/
  alone : Option ByItself := none

/-- The same code without each step that only a library can take (`ofLibrary`). The holes stay. -/
def Wired.butLibrary (w : Wired) : Wired :=
  let ledger := { w.graph.ledger with parts := w.graph.ledger.parts.map fun p => { p with links := p.links.filter (!ofLibrary ·) } }
  { w with graph := { w.graph with ledger, idx := index ledger.links, idx_ok := mem_look } }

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

/-- What a search from these states meets. `asked` are the names of the question: one of them can be a name that only a link has. -/
def Wired.side (w : Wired) (q : Query) (from_ asked : List State) (more : List Hole) : Side := match ask w.graph q from_ with
  -- That is a bug of the search, and it settles nothing.
  | none => { holes := [{ rel := "", why := "the search did not pass its check" }] }
  | some a => { holes := a.holes ++ more, by_ := unique (w.resolvers "" (a.states.map (·.name)) ++ asked.flatMap fun s => w.resolvers s.name []) }

/-- How one of `A` leads to one of `B`, or to a part of it (`Wired.ends`). A name with a `*` stands for all that it fits, also for names that nobody listed. -/
def Wired.lead (w : Wired) (asked goal : String) (A₀ B₀ : List State) (back : Bool) : IO Led := do
  let (A, B) := w.ends A₀ B₀ back
  let q := w.query back
  let ⟨own, starts, goals⟩ := w.asks A B back (asked.contains '*')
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
  let (near, far) : Side × Side := match r with
    | .way .. => ({}, {})
    -- With the query of the decision itself (`lead_unknown`). Another one can start at points that no wire has, and then it meets nothing.
    | _ => (w.side own starts A₀ (w.more asked q), w.side own.flip goals B₀ (w.more goal q.flip))
  return { asked := whole asked A₀, goal := whole goal B₀, result := r, start := shownState start, back, limits := w.config.notFollowed.toList ++ w.notes (if back then A₀ else B₀)
           cites := (if w.config.notFollowed.isSome then [Book.data w.config.http] else []) ++ if (w.notes (if back then A₀ else B₀)).isEmpty then [] else [Book.noTrace]
           ruleOf := w.ruleOf, aside := w.unresolved, near, far
           through := match r with | .way _ steps => w.general (steps.map (·.1)) | _ => "" }

/-- What a library got is a thing of its own for a walk, and no step that a person knows. So a way through some of these is one step, as unsure as the weakest of them, and its
place is where the library gets something. -/
def Led.plain (l : Led) : Led := match l.result with
  | .way t steps =>
    let worse (a b : Link) : Link := let rank (k : Link) : Nat := (l.grade k).rank
      if rank b > rank a || rank b == rank a && a.at_ == "" then b else a
    let (out, last, _) := steps.foldl (init := (([] : List (State × Link)), (none : Option Link), "")) fun (out, open_, got) (s, l) =>
      let k := (open_.map (worse · l)).getD l
      let got := if l.rel == "gives" && l.at_ != "" then l.at_ else got
      if s.point == library then (out, some k, got) else ((s, if ofLibrary k && got != "" then { k with at_ := got } else k) :: out, none, "")
    -- The end itself can be a function of a library.
    { l with result := .way t ((last.map fun k => (t, k)).toList ++ out).reverse }
  | _ => l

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
  let grade (l : Link) := if ofLibrary l then .given else grades.getD l .wide
  let try_ (ok : Book.Grade → Bool) : Option (State × List (State × Link)) := do
    let b ← ask (a.strong (ok ∘ grade)) q starts
    let t ← goals.find? (· ∈ b.states)
    return (b.first goals t, b.way (b.first goals t))
  match try_ (· == .written) <|> try_ (·.rank ≤ Book.Grade.fits.rank) <|> try_ (· != .given) with
  | none => return { l with grade }.plain
  | some (u, way) =>
    let shown := (ownPlaces way).map fun (s, k) => (shownState s, k)
    if way.length == steps.length && way.all fun (_, k) => steps.any (·.2 == k) then return { l with grade }.plain
    return Led.plain { l with grade, result := .way (shownState u) shown, start := shownState (begins q starts u way), through := w.general (shown.map (·.1)) }

def Led.code (l : Led) (w : Wired) (root : String) : IO Code := match l.result with
  | .way _ steps => codeOf root w.spans (steps.map (·.2.place.path))
  | _ => pure {}

/-- The line of a "no" from what both ends met. **One end is enough**, so the surest one speaks: first one without a reader that only resolves and without a hole that opens (it can need
written sentences, `Mitos.leads_unless`), then one "as far as" a reader resolves. If both ends are open, the line has the holes of both. -/
def settle (ruleOf : String → Book.Rule) (aside : String → Bool) (near far : Side) (also : List Book.Rule) : Book.Lacks :=
  let of (s : Side) := walkLacks ruleOf aside s.holes also s.by_
  let sides := (if near.settled then [near, far] else if far.settled then [far, near] else [near, far]).map of
  -- Of two that settle it the one without a place counts first: then no sentence of the other one has to be true.
  let sure := sides.filter fun l => l.word == .none || l.word == .unless
  match (sure.find? fun l => l.within.cites.all (·.reasons.isEmpty)).or sure.head? with
  | some l => l
  | none => match sides.find? (·.word == .resolved) with
    | some l => l
    | none => { walkLacks ruleOf aside (near.holes ++ far.holes) also (unique (near.by_ ++ far.by_)) with word := .canBe }

/-- What a "no" needs, or where one end is not known. -/
def Led.lacks (l : Led) : Book.Lacks := match l.result with
  | .way .. => walkLacks l.ruleOf l.aside [] l.cites []
  | _ => (settle l.ruleOf l.aside l.near l.far l.cites).within

/-- Whether one end alone settles the "no". -/
def Led.settled (l : Led) : Bool := l.near.settled || l.far.settled

/-- Whether it is a "no", also one that needs a sentence. -/
def Led.sureNo (l : Led) : Bool := match l.result with | .way .. => false | _ => l.lacks.word != .canBe && !l.lacks.free

/-- The answer with what it is for the code by itself. That is asked only if a library has a part in it: if it is no way without one, or if it is not known. -/
def Led.withAlone (l : Led) (w : Wired) (asked goal : String) (A B : List State) : IO Led := do
  let open_ := match l.result with | .way _ steps => steps.any fun (_, k) => l.grade k == .given | _ => !l.sureNo
  if !open_ || !w.graph.ledger.parts.any (·.links.any ofLibrary) then return l
  let own ← w.butLibrary.lead asked goal A B l.back
  if own.result matches .way .. then return l
  -- After a "yes" there is nothing that it lacks, and then only the word counts.
  return { l with alone := if l.result matches .way .. then some ⟨own.lacks, [], []⟩ else (ByItself.of own.lacks l.lacks).or (if own.sureNo then some ⟨own.lacks, [], []⟩ else none) }

/-- Whether the code by itself does not lead there. -/
def Led.aloneNo (l : Led) : Bool := l.alone.any fun a => a.lacks.word != .canBe && !a.lacks.free

def Led.report (l : Led) (conf : Config) (c : Code) : Report :=
  let asks : Book.Asks := .leads l.back
  let ask := s!"Does {l.asked} {if l.back then "come from" else "lead to"} {l.goal}? "
  match l.result with
  | .way t steps =>
    let of (g : Book.Grade) := steps.countP fun (_, k) => l.grade k == g
    let given := steps.filter fun (_, k) => l.grade k == .given
    let weak : Book.Weak := { by_ := Book.sureBy conf.readers, of_ := steps.length, fits := of .fits, wide := of .wide, given := given.length, routes := steps.any fun (_, k) => k.rel == meets && l.grade k == .fits }
    let line : State × Link → List String := fun (s, k) =>
      let mark := match l.grade k with | .written => "  " | .fits => "~ " | .wide => "≈ " | .given => "? "
      s!"{mark}{s.name}  {k.place.text}" :: ((c.line k.place).map ("      " ++ ·)).toList
    { asks, head := s!"{ask}yes{if given.isEmpty then "" else Book.onlyByLibrary}, in {many steps.length "step"}{if l.back then ", backwards" else ""}"
      weak := some (weak, weak.text "steps" ++ Book.conditions)
      more := (match l.alone with
          | none => []
          | some a => [if l.aloneNo then s!"By the code itself no{a.lacks.cited}." else "By the code itself it is not known (--json)."]) ++ (if l.through == "" then [] else [s!"This way goes through {l.through}."]) ++ s!"  {l.start.point} {l.start.name}" :: steps.flatMap line ++
        (if t.point == l.start.point then [] else [s!"The end is {t.point} {t.name}."]) ++
        (if weak.fits + weak.wide == 0 then [] else ["~ only fits, ≈ is one of many that fit or behind something general"]) ++
        if given.isEmpty then [] else ["? a library gets it there. Nobody read whether it runs that"] }
  | .no given =>
    let lacks := l.lacks
    { asks, head := s!"{ask}no{lacks.cited}", lacks := some lacks, basis := Book.basis (unique (given.flatMap (·.who))) false }
  | .unknown near far =>
    let lacks := l.lacks
    if lacks.word != .canBe && !lacks.free then { asks, head := s!"{ask}no{lacks.cited}", lacks := some lacks } else
    let count (hs : List Hole) := (unique (hs.map (·.why))).length
    if l.aloneNo then
      let own := l.alone.getD ⟨lacks, [], []⟩
      { asks, head := s!"{ask}no by the code itself{own.lacks.cited}. If a library runs what it was given, it is not known", lacks := some lacks, alone := some own
        more := [s!"Of a library it is not known, for {many (own.opens ++ own.rest).length "reason"} (--json)."] } else
    { asks, head := s!"{ask}not known. No way is found, and there can be one", lacks := some lacks
      more := [s!"One end without a reason is enough for a \"no\". After the start are {count near}, and before the end {count far}."] }

def Led.json (l : Led) (r : Report) : Lean.Json :=
  let s (s : State) : Lean.Json := .mkObj [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr ((unique xs).map Lean.Json.str).toArray
  .mkObj <| r.json ++ match l.result with
    | .way t steps => [("complete", true), ("leads", "yes"), ("leads_by_itself", if !steps.any (fun (_, k) => l.grade k == .given) then "yes" else if l.aloneNo then "no" else "unknown"), ("only_by_a_library", steps.any fun (_, k) => l.grade k == .given), ("through", if l.through == "" then .null else l.through), ("start", s l.start), ("end", s t),
        ("way", .arr (steps.map fun (u, k) => .mkObj [("rel", k.rel), ("to", s u), ("at", k.at_), ("grade", (l.grade k).word)]).toArray)]
    -- A program that reads this may not take it for a "no".
    | .no given => [("complete", l.settled), ("leads", if l.settled then "no" else "unknown"), ("given", strs (given.flatMap (·.who))), ("not_followed", strs l.limits)]
    | .unknown near far => [("complete", false), ("leads", "unknown"), ("leads_by_itself", if l.aloneNo then "no" else "unknown"), ("open_because", strs ((near ++ far).map (·.why)))]

end Cli
