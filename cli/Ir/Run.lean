module

public import Ir.Facts
public import Ir.Solved
public import Ir.Symbol
public import Ir.Rows.All
public import Ir.Rows.Protocol
public import Ir.Operations
public import Ir.Solve

public section

/-! # Run the readers that speak the contract, and solve what they say, as one program -/

namespace Ir
open Std
open Cli.Codec (encode decode writeNat)

structure Pipe where
  send : Ask → IO Say
  stop : IO _root_.Unit

private def recv (h : IO.FS.Stream) : IO Say := do
  let rec size (n k : Nat) : Nat → IO Nat
    | 0 => throw (.userError "the reader sent no size")
    | f + 1 => do
      let b ← h.read 1
      if b.size == 0 then throw (.userError "the reader stopped")
      let x := b[0]!.toNat
      if x < 128 then return n + x * k else size (n + (x - 128) * k) (k * 128) f
  let n ← size 0 1 10
  let mut b := ByteArray.emptyWithCapacity n
  while b.size < n do
    let c ← h.read (n - b.size).toUSize
    if c.size == 0 then throw (.userError "the reader stopped")
    b := b ++ c
  match decode say b with
  | some (.failed why) => throw (.userError why)
  | some s => return s
  | none => throw (.userError "what the reader sent is not of the contract")

/-- What it writes to the other output is the reason if it stops, so that goes to a person. -/
def start (prog : String) (args : List String) (root : String) : IO Pipe := do
  let c ← IO.Process.spawn { cmd := prog, args := args.toArray, cwd := some root, stdin := .piped, stdout := .piped, stderr := .inherit }
  let put (a : Ask) : IO _root_.Unit := do
    let b := encode ask a
    c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  return { send := fun a => do put a; recv (.ofHandle c.stdout), stop := do put .stop; discard <| c.wait }

/-- Code outside that imports one of these was generated for a protocol, so it is read too. -/
def through : List String := Rows.grpcFacts.packages ++ Rows.httpFacts.packages

/-- The names of all units, also of code outside that was generated for a protocol, and what the reader asked the disk for them. -/
def Pipe.index (p : Pipe) : IO (List String × List Cli.Question) := do
  let .units names asked ← p.send (.index through) | throw (.userError "the reader gave no index")
  return (names, asked)
def Pipe.having (p : Pipe) (ws : List String) : IO (List (String × List String)) := do
  let .having rows ← p.send (.having ws) | throw (.userError "the reader did not look for words")
  return rows
def Pipe.read (p : Pipe) (names : List String) : IO (List Unit) := do
  let .read us ← p.send (.read names) | throw (.userError "the reader gave no units")
  let got := HashSet.ofList (us.map (·.name))
  if let some n := names.find? (!got.contains ·) then throw (.userError s!"the reader did not say what is in {n}")
  return us
/-- All units of a project. -/
def Pipe.all (p : Pipe) : IO (List String × List Unit) := do
  let (names, _) ← p.index
  return (names, ← p.read names)

/-! ### Why a place is open, and where a way is. Only people read this. -/

/-- From each place that a reader does not know, along the ways that values take. -/
def reasons (us : List Unit) (S : Only.Ans) : HashMap Nat String := Id.run do
  let some any := S.valId[Val.any]? | return ∅
  let open' (i : Nat) := (Only.at' S.vals i).has any
  let mut why : HashMap Nat String := ∅
  for u in us do for s in u.steps do
    let (d, w) ← match s with | .dark d w => pure (d, w) | .is d .any => pure (d, "the reader does not know it") | _ => continue
    let some i := S.place[d]? | continue
    if why.contains i then continue
    why := why.insert i w
    let mut todo := [i]
    repeat
      let j :: rest := todo | break
      todo := rest
      for k in (Only.at' S.to j).list do
        if !why.contains k && open' k then
          why := why.insert k w
          todo := k :: todo
  return why

/-- The cause of each open way, and the place of each way. -/
def told (us : List Unit) (S : Only.Ans) : (String → String → Option String) × (String → String → String) := Id.run do
  let all := reasons us S
  let why (p : Name) := (S.place[p]?).bind (all[·]?)
  let mut cause : HashMap (String × String) String := ∅
  let mut place : HashMap (String × String) String := ∅
  let mut boxes : HashMap String String := ∅
  let mut first : HashMap String String := .ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.line))
  let mut some' : HashSet String := ∅
  for u in us do for s in u.steps do
    let .call c := s | continue
    let (a, at_) := (c.site.word, c.site.text)
    for p in (match c.callee with | .value p | .method p _ => [p] | _ => []) do
      if let some w := why p then
        for e in [" calls something that is not known", " calls a function that the library gives"] do cause := cause.insertIfNew (a, at_ ++ e) w
    let box := (Only.box c).text
    place := place.insertIfNew (a, box) at_
    boxes := boxes.insertIfNew box at_
    for p in c.args do if let some r := why p then cause := cause.insertIfNew (box, "gives a library something that is not known") s!"{r}, at {at_}"
    match c.callee with
    | .known f => place := place.insertIfNew (a, f.text) at_
    | .method _ m => place := place.insertIfNew (a, m.text) at_
    | .value _ => pure ()
    -- Where a function calls something that only the values say, its first such call is a place to begin.
    unless c.callee matches .known _ || some'.contains a do some' := some'.insert a; first := first.insert a at_
  let (cause', place', first', boxes') := (cause, place, first, boxes)
  return (fun a w => cause'[(a, w)]?, fun a b => ((place'[(a, b)]?).or (boxes'[a]?)).getD (first'.getD a ""))

/-! ### Who sends and who serves -/

/-- Operations of HTTP. A hole that leads only there opens nothing else. -/
def httpGroup : String := "operations of HTTP"

/-- The functions that a box leads to, or the other way round, through other boxes. -/
partial def beyond (next : HashMap String (List (String × String × String))) (pick : String × String × String → String) (todo : List String) (seen : HashSet String) (out : List String) : List String :=
  match todo with
  | [] => out.eraseDups
  | t :: todo => if seen.contains t then beyond next pick todo seen out else
    if Program.isBox t then beyond next pick ((next.getD t []).map pick ++ todo) (seen.insert t) out else beyond next pick todo (seen.insert t) (t :: out)

/-- The places that the name of an operation of HTTP can need. -/
private def wantHttp (us : List Call) : M _root_.Unit := do
  let rec router (n : Nat) (r : Name) : M _root_.Unit := do
    let n + 1 := n | return
    for f in [" at", " root", " up"] do want (r.sub f)
    for v in ← has (r.sub " up") do if let .obj o _ := v then router n o
  for c in us do
    if c.callee.static == some "sends HTTP" then
      for a in c.args do want a
      for o in c.args[3]?.toList do for v in ← has o do if let .obj o _ := v then want (o.sub Rows.Web.has)
    if c.callee.static == some "serves HTTP" then
      for a in c.args do want a
      for r in c.args[4]?.toList do for v in ← has r do if let .obj o _ := v then router 12 o

/-- What can run around each operation of this call, by the fields of its first argument. -/
private def aroundOf (T : Protocol) (c : Call) : List String :=
  (T.sends.filter (c.callee.static == some ·.callee)).flatMap (·.around) ++ (T.serves.filter (c.callee.static == some ·.callee)).flatMap (·.around)
private def wantAround (T : Protocol) (cs : List Call) : M _root_.Unit := do
  for c in cs do
    let fs := aroundOf T c
    unless fs.isEmpty do for a in c.args[0]?.toList do
      want a
      for v in ← has a do if let .obj o _ := v then for f in fs do want (o.sub f)

/-- Each operation that somebody sends or serves. The rows say it with a call of a function that has the name of the fact. Texts are followed by the older
meaning, and only if there is such a call. -/
def operations (shown : String → String) (S : Only.Ans) (us : List Unit) : IO (List Cli.Fact × Bool) := do
  let names := us.map (·.name)
  let factsOf (u : Unit) := u.steps.filterMap fun | .call c => if (c.callee.static.any fun f => ["sends HTTP", "serves HTTP", "sends gRPC", "serves gRPC", "serves one gRPC"].contains f) then some (u.name, c) else none | _ => none
  let on := group (·.1) S.goes.toList
  let to := group (·.2.1) S.goes.toList
  -- A method of a library behind an interface has its row once for the whole program. Nobody knows there which call gave what, so it is open if somebody comes to it.
  let (shared, us) := us.partition (·.name == Rows.factUnit)
  let lost := (shared.flatMap factsOf).filter fun (_, c) => !(beyond to (·.1) [c.site.word] ∅ []).isEmpty
  let us := us ++ shared.map fun u => { u with steps := [], fns := u.fns.filter fun f => (Rows.fact f.name.text) == f.name }
  let calls := us.flatMap factsOf
  if calls.isEmpty && lost.isEmpty then return ([], true)
  let T := Rows.grpcFacts
  let own := HashSet.ofList names
  let E : Ends := { having := fun _ => pure [], read := fun _ => pure [] }
  let (_, s) ← (solve T E (do wantHttp (calls.map (·.2)); wantAround T (calls.map (·.2)))).run { units := us.toArray, names, seen := own, project := own }
  let R : Read := { units := us, names, having := fun _ => names }
  let sol := s.sol
  let ok := check T R.tables sol s.need.toList
  -- An argument that is not there has no text.
  let V : Name → List Val := fun p => if p.text == "" then [] else if s.need.contains p then sol.vals p else [.any]
  -- A handler can be a function that a row made. Then it is all that this one runs.
  let run (h : String) : List String := (beyond on (·.2.1) [h] ∅ []).filter (· != Program.dark)
  let who (c : Call) : List String := beyond to (·.1) [c.site.word] ∅ []
  let P : Operations.Program := { protocol := T, read := R, sol, shown := id }
  let grpc := (Operations.facts P).flatMap fun
    | .link u l =>
      let op := (Rows.grpcName l.dst).getD l.dst
      if l.rel == "serves" then (run l.src).map fun h => .link u { l with src := shown h, dst := op }
      else (beyond to (·.1) [l.src] ∅ []).map fun a => .link u { l with src := shown a, dst := op }
    | .hole u h => match h.src with
      | .name a => (beyond to (·.1) [a] ∅ []).map fun a => .hole u { h with src := .name (shown a) }
      | _ => [.hole u h]
    | f => [f]
  let http := calls.flatMap fun (u, c) =>
    let known (os : List (Option Cli.Route.Op)) := (os.filterMap id).map Rows.Web.name
    if c.callee.static == some "sends HTTP" then
      let os := Rows.Web.sends V c
      (who c).flatMap fun a => (known os).map (Told.link u "sends" (shown a) · c.site.text) ++
        if os.contains none then [Told.hole u "sends" (.name (shown a)) (.group httpGroup) s!"{c.site.text} sends a request to an address that is not known"] else []
    else if c.callee.static == some "serves HTTP" then
      let os := Rows.Web.serves V c
      let hs := c.args[3]?.toList.flatMap V
      let fs := (hs.flatMap fun | .func f => run f.text | _ => []).eraseDups
      fs.flatMap (fun f => (known os).map (Told.link u "serves" (shown f) · c.site.text)) ++
        (if os.contains none then fs.map fun f => Told.hole u "serves" (.name (shown f)) (.group httpGroup) s!"{c.site.text} serves a path that is not known" else []) ++
        if hs.contains .any then [Told.hole u "serves" .any (.group httpGroup) s!"{c.site.text} has a handler that is not known"] else []
    else []
  -- An interceptor of a server serves each of its operations, and one of a client runs for each call.
  let ofType := group (·.type) (us.flatMap (·.impls))
  let grpc := grpc ++ calls.flatMap fun (u, c) =>
    let fs := aroundOf T c
    let os := c.args[0]?.toList.flatMap V
    let vs := os.flatMap fun | .obj o _ => fs.flatMap fun f => V (o.sub f) | _ => []
    let runs := (vs.flatMap fun | .func f => run f.text | .inst t => (ofType.getD t []).map (·.fn.text) | _ => []).eraseDups
    let dark := !fs.isEmpty && (os.contains .any || vs.contains .any)
    let sends := c.callee.static == some "sends gRPC"
    if sends then (who c).flatMap fun a => runs.map (fun f => Told.link u "uses" (shown a) (shown f) c.site.text) ++
      if dark then [Told.hole u "uses" (.name (shown a)) (.group Told.byHand) s!"{c.site.text} sends, and it is not known what the client runs around it"] else []
    else
      let ops := ((T.serves.filter (c.callee.static == some ·.callee)).flatMap fun r => (rows sol r c).map fun (op, _) => (Rows.grpcName op).getD op).eraseDups
      runs.flatMap (fun f => ops.map fun op => Told.link u "serves" (shown f) op c.site.text) ++
        if dark then ops.map fun op => Told.hole u "serves" (.group Told.byHand) (.name op) s!"{c.site.text} serves it, and it is not known what the server runs around it" else []
  let grpc := grpc ++ lost.flatMap fun (u, c) =>
    let to := if (c.callee.static.getD "").endsWith "HTTP" then Mitos.Region.group httpGroup else .any
    [Told.hole u (if (c.callee.static.getD "").startsWith "sends" then "sends" else "serves") .any to s!"{c.site.word.drop 6} is called through an interface"]
  let group : Cli.Fact := .group { name := httpGroup, under := some ["GET ", "HEAD ", "POST ", "PUT ", "PATCH ", "DELETE ", "OPTIONS ", "CONNECT ", "TRACE ", "QUERY ", "* "] }
  return (group :: grpc.eraseDups ++ http.eraseDups, ok)

/-! ### The answer -/

structure Solved where
  facts : List Cli.Fact
  ok : Bool

/-- With `MITOS_TIMES` each part says how long it took. -/
def timed {α : Type} (what : String) (say : α → String) (act : _root_.Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure act
  let s := say x
  if (← IO.getEnv "MITOS_TIMES").isSome then IO.eprintln s!"{what}: {(← IO.monoMsNow) - t} ms  {s}"
  return x

def solved (L : Only.Rules) (wild : String → Bool) (shown : String → String) (rels : List String) (who : String) (refs : String → Option String) (us : List Unit) : IO Solved := do
  let own := HashSet.ofList (us.map (·.name))
  let sym := bySymbol us
  let asked := us.flatMap fun u => u.asked.filter (· matches .file _)
  let grown ← timed "rows" (fun us => s!"{us.length} units, {us.foldl (fun n u => n + u.steps.length) 0} steps") fun _ =>
    let us := Rows.grown us own.contains
    -- What only the core made rests on all that was read.
    (if sym.fns.isEmpty then us else us ++ [sym]).map fun u => if u.asked.isEmpty && !own.contains u.name then { u with asked := asked.take 1 } else u
  let us := grown.map (·.quiet)
  let K := Only.Code.of us
  let (S, _) ← timed "solve" (fun (S, n) => s!"{n} facts, {S.goes.size} ways") fun _ => Only.solved L K us 1000000000
  let ok ← timed "check" toString fun _ => Only.closed L K S us
  let (cause, place) ← timed "places" (fun _ => "") fun _ => told us S
  let P : Program := { rules := L, units := us, ans := S, shown, place, cause, wild, rels, who, refs }
  let facts ← timed "facts" (fun fs => s!"{fs.length}") fun _ => P.facts
  let (ops, sure) ← operations shown S grown
  if (← IO.getEnv "MITOS_TIMES").isSome then IO.eprintln s!"operations: {ops.length}, {sure}"
  return { facts := facts ++ ops, ok := ok && sure }

/-- The facts for a question about who names a thing. Nothing runs in it, so nothing is solved. `by_` resolved the names, if nobody can know more than that. -/
def named (shown : String → String) (rels : List String) (who : String) (refs : String → Option String) (by_ : Option String) (us : List Unit) : List Cli.Fact :=
  let P : Program := { rules := {}, units := us, ans := default, shown, rels, who, refs }
  P.facts ++ (by_.map Cli.Fact.resolves).toList

end Ir
