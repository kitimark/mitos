module

public import Cli.Apart
public import Cli.Code
public import Cli.Report

public section

/-!
# The answer of `mitos ask`: what it says and how it is shown
-/

namespace Cli
open Mitos

/-- The last hop of a shortest way to each state. -/
def Seen.into (a : Seen) : Std.HashMap State Hop :=
  a.marks.fold (init := ∅) fun m t k => (k.parent.map fun (s, l) => (⟨s, l, t⟩ : Hop)).elim m (m.insert t)

/-- Reached states without the start, nearest first. For who leads to a generic name, its parts are the start too. -/
def Walked.reached (w : Walked) : List State :=
  (w.answer.nearest.map (·.1)).filter fun s => s.point != library && s != w.start && !(w.back && isPart w.start s) && w.within s.name

/-- The nearest of `shown` whose ways fit into `room` lines, at least one, and the others. -/
private def nearest (ways : List (State × List State)) (room : Nat) : List State × List State := Id.run do
  let mut lines : Std.HashSet State := {}
  let mut near := #[]
  let mut rest := ways
  for (s, steps) in ways do
    lines := lines.insertMany steps
    if lines.size > room && !near.isEmpty then break
    near := near.push s
    rest := rest.tail
  return (near.toList, rest.map (·.1))

/-- At most so many names have a line, and then comes a count. `--all` lists each, up to the limit of the whole answer (`fit`). -/
def rowsShown : Nat := 25

/-- The surest names come first. They leave a few lines for the others, and take what these do not need. -/
def roomOf (fits wide : Nat) (rows : Nat := rowsShown) : Nat := rows - min fits 5 - min wide 3
def roomLeft (written wide : Nat) (rows : Nat := rowsShown) : Nat := rows - min wide 3 - min written (rows - 5 - min wide 3)

#guard roomOf 0 0 == 25 && roomOf 100 100 + roomLeft 100 100 + 3 == 25 && roomOf 2 0 == 23 && roomLeft 4 0 == 21

/-- The names of one group. `seen` is the surest walk that has them, and `ok` its links. -/
private def Walked.lines (w : Walked) (code : Code) (seen : Seen) (ok : Link → Bool) (names : List State) (room : Nat) (all : Bool) : List String :=
  let start := w.start
  let into := seen.into
  let hops := w.hops.filter fun h => ok h.link
  let (shown, rest) := names.partition fun s => w.main.contains s.point
  let count (ss : List State) := ", ".intercalate <| (unique (ss.map (·.point))).map fun p => many (ss.filter (·.point == p)).length (if p == "code" then "name" else p)
  let at_ (h : Hop) := s!"{h.after.name}  {h.link.at_}"
  -- The ways to what is shown have most of their steps in common, so they are printed as one tree.
  let ways := shown.map fun s => (s, (seen.way s).filterMap (into[·.1]?))
  let (near, far) := if all then (shown, []) else nearest (ways.map fun (s, hs) => (s, hs.map (·.after))) (max 3 (room / 2))
  let onWay := (ways.take near.length).flatMap fun (_, hs) => hs.map (·.after)
  let nodes := Std.HashSet.ofList onWay
  let below := (unique onWay).foldl (init := (∅ : Std.HashMap State (List State))) fun m s =>
    match into[s]? with
    | some h => m.insert h.before (m.getD h.before [] ++ [s])
    | none => m
  let next (s : State) := unique ((hops.filter fun h => h.before == s && !nodes.contains h.after).map at_)
  let rec tree : Nat → String → State → List String
    | 0, _, _ => []
    | n + 1, pad, s => (below.getD s []).flatMap fun t =>
      let line := (into[t]?).elim t.name at_
      let after := if w.main.contains t.point then next t else []
      s!"{pad}{if w.main.contains t.point then t.point ++ " " else ""}{line}" ::
        after.map (s!"{pad}  => " ++ ·) ++ tree n (pad ++ "  ") t
  -- Those further away are told by the first step to them, because that is where to ask on.
  let first := (ways.drop near.length).filterMap fun (_, hs) => hs.head?
  let gates := first.foldl (init := (∅ : Std.HashMap State Nat)) fun m h => m.insert h.after (m.getD h.after 0 + 1)
  let gates := (((unique (first.map (·.after))).map fun s => (s, gates.getD s 0)).mergeSort fun a b => a.2 ≥ b.2)
  let gates := cutTo 4 (gates.map fun (s, n) => s!"  {n} through {(into[s]?).elim s.name at_}")
  let further := if far.isEmpty then [] else s!"Further away, not shown (--all): {count far}. The first steps to them:" :: gates
  let tree := tree (nodes.size + 1) "  " start
  let rest := rest.filter (!nodes.contains ·)
  -- Who uses a field of a structure uses the structure.
  let whole (s : State) : State := { s with name := code.whole s.name }
  let first := hops.foldl (init := (∅ : Std.HashMap State Hop)) fun m h =>
    let to := whole h.after
    if (h.before == start || whole h.before == start) && !m.contains to then m.insert to h else m
  let (direct, through) := rest.partition first.contains
  let kinds := unique (names.map (·.point))
  let kind (s : State) := if kinds.length > 1 then s.point ++ " " else ""
  let line (s : State) (h : Hop) :=
    let p := code.place start.name h.after.name h.link.place
    s!"  {kind s}{s.name}  {p.text}" ++ (code.line p).elim "" ("   " ++ short · 100)
  let left := if all then rest.length else max 3 (room - tree.length)
  let more := through.take (left - direct.length)
  let hidden := rest.length - (direct.take left).length - more.length
  tree ++ further ++ (direct.take left).map (fun s => (first[s]?).elim s!"  {kind s}{s.name}" (line s)) ++
    (if more.isEmpty then [] else (if direct.isEmpty then [] else ["  Through them:"]) ++ more.map fun s => s!"  {kind s}{(into[s]?).elim s.name at_}") ++
    if hidden == 0 then [] else [s!"  … and {hidden} more{if more.isEmpty && direct.length ≤ left then " through them" else ""} (--all)"]

/-- The names that the code comes to without a step that only a library can take, and the others. `Cli.ask_apart` says what these two are. -/
def Walked.byItself (w : Walked) : List State := w.reached.filter fun s => w.itself.any (·.marks.contains s)
def Walked.byLibrary (w : Walked) : List State := w.reached.filter fun s => !w.itself.any (·.marks.contains s)

/-- So many names that only a library leads to are listed, and of more there is the count. -/
def givenShown : Nat := 10

/-- Where the last step to this is in the code. What a library runs is where it got something. -/
def Walked.reachedAt (w : Walked) (s : State) : String :=
  match ((w.answer.way s).map (·.2)).reverse with
  | [] => ""
  | l :: ls => if ofLibrary l then ((ls.find? fun k => k.rel == "gives" && k.at_ != "").map (·.at_)).getD l.at_ else l.at_

/-- The names that are listed, each with how sure it is. A part, such as a function after `where`, is used by the one around it. -/
def Walked.graded (w : Walked) (code : Code) : List (State × Book.Grade) :=
  let whole (s : State) : State := if w.main.contains s.point then s else { s with name := code.whole s.name }
  let own := (w.reached.map fun s => (whole s, (w.best s).1)).filter (·.1 != w.start)
  let best := own.foldl (init := (∅ : Std.HashMap State Book.Grade)) fun m (s, g) => m.insert s (match m[s]? with | some h => if g.rank < h.rank then g else h | none => g)
  (unique (own.map (·.1))).map fun s => (s, best.getD s .wide)

/-- Operations that lead nowhere. A server of HTTP can be in a language that nobody reads, so of these it only says what was read. -/
def deadEnds (back : Bool) (stuck : List State) (all : Bool) : List String :=
  let (http, others) := stuck.partition (overHttp ·.name)
  let part (head : String) (ss : List State) := if ss.isEmpty then [] else s!"DEAD END, {head}:" :: cutTo (if all then 100000 else 10) (ss.map fun s => s!"  ! {s.point} {s.name}")
  part s!"nothing here {if back then "leads to" else "follows"}" others ++ part "no code that was read serves it" http

/-- Each reason of the walk with HTTP that the one without has not. -/
def Walked.doubtsOver (w near : Walked) : List String := let old := Std.HashSet.ofList near.doubts; w.doubts.filter (!old.contains ·)

def Walked.openOver (w near : Walked) : String := let (soft, hard) := (w.doubtsOver near).partition w.aside; Cli.openOver hard.length soft.length

/-- What the walk with HTTP has besides `near`, the one without. The start's own operations are shown with what is next to them, and the rest is a count. An answer that was
whole without HTTP stays as it was, and this stands under it. `told` are operations of the first lines (`chainLines`), which need no second line here. -/
def Walked.overHttp (w near : Walked) (code : Code) (all : Bool) (told : List Name := []) : List String :=
  let known := Std.HashSet.ofList near.reached
  -- What only a library leads to is a count here too.
  let (full, w) := (w, if all then w else w.alone)
  let new := w.reached.filter (!known.contains ·)
  let doubts := w.doubtsOver near
  let others := (full.reached.length - w.reached.length) - (near.reached.length - near.alone.reached.length)
  let others := if others == 0 then [] else [s!"over HTTP, and only if a library runs what it was given: {many others "name"} (--all)"]
  if new.isEmpty && doubts.isEmpty then others else
    let count (ss : List State) := ", ".intercalate <| (unique (ss.map (·.point))).map fun p => many (ss.filter (·.point == p)).length (if p == "code" then "name" else p)
    let (soft, hard) := doubts.partition w.aside
    let open_ := if !hard.isEmpty then s!". Links can be missing there, for {many hard.length "reason"}"
      else if !soft.isEmpty then s!". Not resolved there: {many soft.length "place"}" else ""
    -- Each thing once, with the first place and how sure that step is.
    let step (hops : List Hop) : List Hop := let first := hops.foldl (init := (∅ : Std.HashMap State Hop)) fun m h => m.insertIfNew h.after h
      ((unique (hops.map (·.after))).filterMap (first[·]?)).mergeSort fun a b => (w.grade a.link).rank ≤ (w.grade b.link).rank
    let next (s : State) := step (w.hops.filter fun h => h.before == s && h.after != w.start)
    let show_ (most : Nat) (pad : String) (hops : List Hop) (more : Hop → List String) : List String :=
      cutTo most (hops.map fun h => let g := w.grade h.link
        "\n".intercalate (s!"{pad}{if h.after.point == "code" then "=> " else h.after.point ++ " "}{h.after.name}  {h.link.at_}{if g == .written then "" else s!" [{g.word}]"}" :: more h)) pad
    -- What a page sends is often sent by a function that it calls, so there the nearest operations are shown. A function of a server has none of its own then.
    let own := (next w.start).filter (Cli.overHttp ·.after.name)
    let own := if !own.isEmpty || w.back then own else
      let first := step (w.hops.filter fun h => Cli.overHttp h.after.name && !Cli.overHttp h.before.name)
      let far := Std.HashMap.ofList w.answer.nearest
      first.mergeSort fun a b => far.getD a.after 0 ≤ far.getD b.after 0
    let near2 := show_ 3 "  " (own.filter fun h => !told.contains h.after.name) fun h => show_ 4 "    " (next h.after) fun t => if Cli.overHttp t.after.name then show_ 5 "      " ((next t.after).filter (·.after != h.after)) fun _ => [] else []
    let stuck := own.map (·.after) |>.filter w.stuck.contains
    -- What a page sends is a place that a person can read, and there can be a thousand of them. So each sort has a line.
    let sorts := cutTo 4 ((bySort hard ++ bySort soft).map ("  ? " ++ sortLine ·))
    s!"over HTTP: {if new.isEmpty then "nothing more" else count new ++ " more"}{open_}{if all then "" else " (--all)"}" ::
      (if all then w.lines code w.answer (fun _ => true) new new.length true ++ sorts ++ deadEnds w.back (w.stuck.filter fun s => !near.stuck.contains s) true
       else sorts ++ near2 ++ deadEnds w.back stuck false) ++ others

/-- The line "missing", with the nearest places first: those that say the word that was asked for, and then those after few steps. -/
def Walked.lacks (w : Walked) : Book.Lacks :=
  let l := walkLacks w.ruleOf w.aside w.answer.holes (if w.note.isSome then [Book.noTrace] else []) w.resolves
  if l.word != .resolved then l else
    let steps := Std.HashMap.ofList (w.answer.nearest.map fun (s, d) => (s.name, d)).reverse
    let far := w.answer.holes.foldl (init := (∅ : Std.HashMap String Nat)) fun m h =>
      let d := ((h.src.name?.bind (steps[·]?)).or (h.dst.name?.bind (steps[·]?))).getD 1000000
      m.insert h.why (min d (m.getD h.why d))
    let x := lastPart w.start.name
    l.sorted fun why => if w.back && hasWord x why then 0 else far.getD why 1000000 + 1

/-- Whether nothing can be missing. -/
def Walked.complete (w : Walked) : Bool := w.resolves.isEmpty && w.answer.holes.all fun h => w.ruleOf h.why == Book.told Book.strangers

/-- What code outside of the project can add. -/
def Walked.unless (w : Walked) : List String := unique (w.answer.holes.filterMap fun h => if w.ruleOf h.why == Book.told Book.strangers then some h.why else none)

/-- `same` are the lines of the calls with the path of the route, if there are some. They are what is looked for, so the others have fewer lines. -/
def Walked.report (w : Walked) (c : Config) (code : Code) (all : Bool) (same : List String := []) : Report :=
  let rows := if same.isEmpty || !Cli.overHttp w.start.name then rowsShown else 12
  let start := w.start
  let graded := w.graded code
  let count (ss : List State) := ", ".intercalate <| (unique (ss.map (·.point))).map fun p => many (ss.filter (·.point == p)).length (if p == "code" then "name" else p)
  let of (g : Book.Grade) := (graded.filter (·.2 == g)).map (·.1)
  let (sure, likely, wide, given) := (of .written, of .fits, of .wide, of .given)
  let main := w.main
  -- What is shown comes first in the count.
  let (shown, rest) := (graded.map (·.1)).partition fun s => main.contains s.point
  let place := (code.spans[start.name]?).elim "" fun s => s!" ({s.file}:{((code.head start.name 1).headD "").splitOn ":" |>.getLastD ""})"
  let asks : Book.Asks := if w.back then .reachedFrom else .reaches
  let head := s!"{start.point} {start.name}{place}, {asks.text}{if w.folder == "" then "" else s!" in {w.folder}"}: " ++
    if graded.isEmpty then "nothing" else
      let shownFirst (ss : List State) := let (a, b) := ss.partition fun s => main.contains s.point; count (a ++ b)
      if !same.isEmpty && Cli.overHttp start.name then s!"{count (shown ++ rest)}, the calls with the same path first" else Book.counts rowsShown sure.length (likely.length + wide.length + given.length) (count (shown ++ rest)) (shownFirst sure) (shownFirst (likely ++ wide ++ given))
  let part (g : Book.Grade) (seen : Option Seen) (names : List State) (room : Nat) : List Graded :=
    if names.isEmpty then [] else [{ grade := g, names := names.map (·.name), lines := w.lines code (seen.getD w.answer) (fun l => (w.grade l).rank ≤ g.rank) names room all }]
  -- Of many that fit few are meant, so they have a count, where they come from and three names.
  let (apart, crowd) := match w.apart wide with
    | some (why, ss) => (some (why, ss), wide.filter (!(Std.HashSet.ofList ss).contains ·))
    | none => (none, wide)
  let hubs := counted ((w.hops.filter fun h => w.grade h.link == .wide && [oneSignature, meets].contains h.link.rel).map (·.link.src))
  let few (names : List State) := if all then w.lines code w.answer (fun _ => true) names names.length true else
    cutTo 3 ((names.partition fun s => main.contains s.point) |> fun (a, b) => (a ++ b).map fun s => s!"  {s.point} {s.name}")
  let crowd := if crowd.isEmpty then [] else
    let from_ := ", ".intercalate ((hubs.take 3).map fun (n, k) => s!"{n} ({k})")
    [({ grade := .wide, names := crowd.map (·.name), lines := few crowd, through := s!"{count crowd} of these only through one of many that fit: {from_}" } : Graded)]
  let apart := match apart with
    | none => []
    | some (why, ss) => [({ grade := .wide, through := s!"{count ss} of these only through {why}", names := ss.map (·.name), lines := few ss } : Graded)]
  -- Nobody read what a library does with what it gets. A few of these names are shown, and of many the count says enough.
  let apartNames := given.length
  let given := if given.isEmpty then [] else
    if all || given.length ≤ givenShown then
      let line (s : State) :=
        let p := (Place.all (w.reachedAt s)).head?.filter (·.path != "")
        s!"  {if s.point == "code" then "" else s.point ++ " "}{s.name}" ++ p.elim "" fun p => s!"  {p.text}" ++ (code.line p).elim "" ("   " ++ short · 100)
      [({ grade := .given, names := given.map (·.name), lines := given.map line, through := (Book.onlyByLibrary.drop 2).copy } : Graded)]
    else
      -- A name says more here than an operation that it stands behind.
      let (a, b) := given.partition fun s => s.point == "code"
      let (head, more) := if graded.length == given.length then ("", "") else ("and ", " more")
      [({ grade := .given, names := given.map (·.name), lines := []
          through := s!"{head}{count (a ++ b)}{more}{Book.onlyByLibrary}, such as {", ".intercalate (((a ++ b).take 3).map (·.name))} (--all)" } : Graded)]
  let first := if all then w else w.alone
  let stuck := deadEnds w.back first.stuck all
  let text := match code.text with
    | none => []
    | some [] => if word start.name == "" then [] else [s!"No file that opens the answer has the word `{word start.name}` in another place of its text."]
    | some ps => s!"Found as text in files that open the answer:" :: cutTo (if all then 100000 else 5) (ps.map fun (p, line) => s!"  {p.text}  {line}")
  -- A reader that knows the operation of a request has a link `sends` from the same place, and then the walk goes on.
  let sent := Std.HashSet.ofList ((first.hops.filter (·.link.rel == "sends")).map fun h => (h.before, h.link.at_))
  let ends := if w.back then [] else unique <| (first.hops.filter fun h => Book.sendsHttp h.after.name && !sent.contains (h.before, h.link.at_)).map fun h =>
    let p := h.link.place
    (h.before.name, p.text ++ (code.line p).elim "" ("   " ++ short · 100))
  let weak : Book.Weak := { by_ := Book.sureBy c.readers, of_ := sure.length + likely.length + wide.length, fits := likely.length, wide := wide.length, apart := apartNames, routes := w.hops.any fun h => h.link.rel == meets && w.grade h.link == .fits }
  let lacks := w.lacks
  { asks, name := start.name, head, ends, lacks := some lacks, alone := ByItself.of w.alone.lacks lacks, same, sorts := Cli.overHttp start.name
    weak := if (sure ++ likely ++ wide).isEmpty then none else some (weak, weak.text), about := (code.head start.name).drop 1
    groups := part .written w.written sure (roomOf likely.length wide.length rows) ++ part .fits w.fits likely (roomLeft sure.length wide.length rows) ++ apart ++ crowd ++ given
    more := stuck ++ text ++ (if lacks.word == .resolved && !lacks.cites.isEmpty then [s!"The places of one name: `mitos uses {start.name}`"] else []), basis := Book.basis (said w.given (w.answer.nearest.map (·.1.point)) (w.hops.flatMap (Place.all ·.link.at_)) (w.doubts.map placeOf)) c.notFollowed.isSome c.http }

/-- `more` is the walk with HTTP, if the answer itself is the one without. -/
def Walked.json (w : Walked) (r : Report) (more : Option Walked := none) (same : Lean.Json := .arr #[]) : Lean.Json :=
  let s (s : State) (more : List (String × Lean.Json) := []) : Lean.Json := .mkObj ([("kind", (s.point : Lean.Json)), ("name", s.name)] ++ more)
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  .mkObj (r.json ++ ([("complete", w.complete), ("unless", strs w.unless), ("open_because", strs (w.doubts.filter (!w.unless.contains ·))), ("given", strs w.given), ("not_followed", strs w.note.toList),
    ("start", s w.start), ("back", w.back), ("same_path", same),
    ("apart", match w.apart (w.reached.filter (w.main.contains ·.point)) with
      | none => .null
      | some (why, ss) => .mkObj [("through", why), ("names", .arr (ss.map (s ·)).toArray)]), ("dead_ends", .arr (w.stuck.map (s ·)).toArray),
    ("only_by_a_library", .arr (w.byLibrary.map (s ·)).toArray),
    ("reached", .arr (w.reached.map fun x => s x [("grade", (w.best x).1.word)]).toArray),
    ("hops", .arr (w.hops.map fun h => .mkObj [("from", s h.before), ("rel", h.link.rel), ("to", s h.after), ("at", h.link.at_), ("grade", (w.grade h.link).word)]).toArray)] : List (String × Lean.Json)) ++
    match more with
    | none => []
    | some m => let known := Std.HashSet.ofList w.reached
      [("over_http", .mkObj [("complete", m.complete), ("missing", m.lacks.word.text), ("open_because", strs m.doubts), ("dead_ends", .arr (m.stuck.map (s ·)).toArray),
        ("reached", .arr ((m.reached.filter (!known.contains ·)).map fun x => s x [("grade", (m.best x).1.word)]).toArray),
        ("hops", .arr (m.hops.map fun h => .mkObj [("from", s h.before), ("rel", h.link.rel), ("to", s h.after), ("at", h.link.at_), ("grade", (m.grade h.link).word)]).toArray)])])

end Cli
