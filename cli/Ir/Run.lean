module

public import Cli.RuleBook
public import Cli.Repo
public import Ir.Fits
public import Ir.Facts
public import Ir.Carry
public import Ir.Handed
public import Ir.Blind
public import Ir.Solved
public import Ir.Symbol
public import Ir.Shared
public import Ir.Rows.All
public import Ir.Rows.Protocol
public import Ir.Rows.Operations
public import Ir.Rows.Rules

public section

/-! # Run the readers that speak the contract, and solve what they say, as one program -/

namespace Ir
open Std
open Cli.Codec (encode decode writeNat)
open Carry (ours relayed dropped fromLibrary byTag onlyOurs aimed onePerBox placedAt unlisted)

structure Pipe where
  send : Ask → IO Say
  stop : IO _root_.Unit

/-- What is said of a reader whose output ends too early. -/
private def stopped : String := "the reader stopped"

/-- The same with its exit code. Of a process that a signal ended, the code is 128 and the number of the signal. -/
def stoppedBy (code : UInt32) : String :=
  if code > 128 && code < 160 then s!"{stopped}: it was stopped by signal {code - 128}{if code == 137 then ". The system does that when memory runs out" else ""}"
  else s!"{stopped} in the middle of its answer, with exit code {code}"

#guard stoppedBy 137 == "the reader stopped: it was stopped by signal 9. The system does that when memory runs out" && stoppedBy 2 == "the reader stopped in the middle of its answer, with exit code 2"

private def recv (h : IO.FS.Stream) : IO Say := do
  let rec size (n k : Nat) : Nat → IO Nat
    | 0 => throw (.userError "the reader sent no size")
    | f + 1 => do
      let b ← h.read 1
      if b.size == 0 then throw (.userError stopped)
      let x := b[0]!.toNat
      if x < 128 then return n + x * k else size (n + (x - 128) * k) (k * 128) f
  let n ← size 0 1 10
  let mut b := ByteArray.emptyWithCapacity n
  while b.size < n do
    let c ← h.read (n - b.size).toUSize
    if c.size == 0 then throw (.userError stopped)
    b := b ++ c
  match decode say b with
  | some (.failed why) => throw (.userError why)
  | some s => return s
  | none => throw (.userError "what the reader sent is not of the contract")

/-- Starts a reader, and ends it with all that it started itself if `mitos` is gone. While it computes, a reader does not see that nobody listens any more, and somebody who cuts off a
question would leave one at work for a long time. It is a group of processes of its own (`setsid`), so the end of `mitos` does not reach it. -/
def guarded : String :=
  "p=$PPID; (PATH=$PATH:/bin:/usr/bin; while kill -0 $p; do sleep 1 || exit; done; kill -9 -$$) </dev/null >/dev/null 2>&1 & w=$!; \"$@\"; c=$?; kill $w 2>/dev/null; exit $c"

/-- What it writes to the other output goes to a person. One that says something else than the contract can wait for ever, so it is stopped. -/
def start (prog : String) (args : List String) (root : String) : IO Pipe := do
  let c ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", guarded, "sh", prog] ++ args, cwd := some root, stdin := .piped, stdout := .piped, stderr := .inherit, setsid := true }
  let good ← IO.mkRef true
  -- A process is waited for once.
  let ended ← IO.mkRef (none : Option UInt32)
  let wait : IO UInt32 := do
    if let some code := ← ended.get then return code
    let code ← c.wait
    ended.set (some code)
    return code
  -- One that is gone says nothing of itself, so its exit code has to.
  let gone (e : IO.Error) : IO Say := do
    let t := toString e
    unless t == stopped || (t.splitOn "pipe").length > 1 do throw e
    throw (.userError (stoppedBy (← wait)))
  let put (a : Ask) : IO _root_.Unit := do
    let b := encode ask a
    c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  return {
    send := fun a => do
      good.set false
      let x ← try put a; recv (.ofHandle c.stdout) catch e => gone e
      good.set true
      return x
    stop := do
      if ← good.get then try put .stop catch _ => pure () else c.kill
      discard wait }

/-- Code outside that imports one of these was generated for a protocol, so it is read too. -/
def through : List String := Rows.grpcPackages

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

/-- What can be at a place. -/
def valsOf (S : Only.Ans) (p : Name) : List Val := ((S.place[p]?).map fun i => (Only.at' S.vals i).list.filterMap (S.val[·]?)).getD []

/-- The cause of each open way, and the place of each way. -/
def told (us : List Unit) (S : Only.Ans) : (String → String → Option String) × (String → String → String) := Id.run do
  let all := reasons us S
  let why (p : Name) := (S.place[p]?).bind (all[·]?)
  let mut cause : HashMap (String × String) String := ∅
  let mut place : HashMap (String × String) String := ∅
  let mut boxes : HashMap String String := ∅
  let mut first : HashMap String String := .ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.line))
  let mut some' : HashSet String := ∅
  let impls : HashMap (String × String) (List Name) := us.foldl (init := ∅) fun m u => u.impls.foldl (init := m) fun m i => m.insert (i.type, i.word) (i.fn :: m.getD (i.type, i.word) [])
  for u in us do for s in u.steps do
    let .call c := s | continue
    let (a, at_) := (c.site.word, c.site.text)
    for p in (match c.callee with | .value p | .method p _ => [p] | _ => []) do
      if let some w := why p then
        for e in [" calls something that is not known", " calls a function that the library gives"] do cause := cause.insertIfNew (a, at_ ++ e) w
    let box := (Only.box c).text
    place := place.insertIfNew (a, box) at_
    boxes := boxes.insertIfNew box at_
    for p in c.args do if let some r := why p then for b in [box, (Only.ref p).text] do cause := cause.insertIfNew (b, "gives a library something that is not known") s!"{r}, at {at_}"
    match c.callee with
    | .known f => place := place.insertIfNew (a, f.text) at_
    | .method p m =>
      place := place.insertIfNew (a, m.text) at_
      for v in valsOf S p do if let .inst t := v then for f in impls.getD (t, m.word) [] do place := place.insertIfNew (a, f.text) at_
    -- The values say which functions this call runs, so each of them has the line of its own call.
    | .value p => for v in valsOf S p do if let .func f := v then place := place.insertIfNew (a, f.text) at_
    -- Where a function calls something that only the values say, its first such call is a place to begin.
    unless c.callee matches .known _ || some'.contains a do some' := some'.insert a; first := first.insert a at_
  let (cause', place', first', boxes') := (cause, place, first, boxes)
  return (fun a w => cause'[(a, w)]?, fun a b => ((place'[(a, b)]?).or (boxes'[a]?)).getD (first'.getD a ""))

structure Fewer where
  rep : String → String
  few : List (String × String)
  via : HashMap (String × String) String
  rank : String → Nat

/-- Boxes that lead to each other get one name, and of the ways between the others those stay that no two others say. -/
def fewer (S : Only.Ans) : Fewer := Id.run do
  let mut ids : HashMap String Nat := ∅
  let mut names : Array String := #[]
  let mut next : Array (Array Nat) := #[]
  for (a, b, _) in S.goes do if Program.isLib a && Program.isLib b && a != b then
    for x in [a, b] do unless ids.contains x do ids := ids.insert x names.size; names := names.push x; next := next.push #[]
    next := next.modify ids[a]! (·.push ids[b]!)
  let n := names.size
  let mut back : Array (Array Nat) := .replicate n #[]
  for i in [0:n] do for j in next[i]! do back := back.modify j (·.push i)
  -- First the order in which each one is done, and then from the last one backward: what is met together is a ring.
  let mut seen : Array Bool := .replicate n false
  let mut done : Array Nat := #[]
  for i in [0:n] do
    let mut todo := [(i, false)]
    repeat
      let (x, left) :: rest := todo | break
      todo := rest
      if left then done := done.push x else unless seen[x]! do
        seen := seen.set! x true
        todo := next[x]!.foldl (fun t y => if seen[y]! then t else (y, false) :: t) ((x, true) :: todo)
  let mut ring : Array Nat := .replicate n n
  let mut rank : Array Nat := .replicate n 0
  let mut left := n
  for i in done.reverse do
    -- A ring is found before all that it leads to.
    left := left - 1
    rank := rank.set! i left
    let mut todo := [i]
    repeat
      let x :: rest := todo | break
      todo := rest
      if ring[x]! == n then
        ring := ring.set! x i
        todo := back[x]!.foldl (fun t y => if ring[y]! == n then y :: t else t) todo
  let mut less : Array (HashSet Nat) := .replicate n ∅
  for i in [0:n] do for j in next[i]! do if ring[i]! != ring[j]! then less := less.modify ring[i]! (·.insert ring[j]!)
  let mut out := []
  let mut via : HashMap (String × String) String := ∅
  for i in [0:n] do
    let mut covered : HashSet Nat := ∅
    for j in less[i]!.toList.mergeSort fun x y => less[x]!.size ≥ less[y]!.size do unless covered.contains j do
      out := (names[i]!, names[j]!) :: out
      for k in less[j]! do if less[i]!.contains k && !covered.contains k then
        covered := covered.insert k
        via := via.insert (names[i]!, names[k]!) names[j]!
  let (at', named, rings, ranks) := (ids, names, ring, rank)
  return { rep := fun a => match at'[a]? with | some i => named[rings[i]!]! | none => a, few := out, via, rank := fun a => match at'[a]? with | some i => ranks[i]! | none => 0 }

/-! ### Who sends and who serves -/

/-- Operations of HTTP. A hole that leads only there opens nothing else. -/
def httpGroup : String := "operations of HTTP"

/-- The functions that a box leads to, or the other way round, through other boxes. -/
partial def beyond (next : HashMap String (List String)) (todo : List String) (seen : HashSet String) (out : List String) : List String :=
  match todo with
  | [] => out
  | t :: todo => if seen.contains t then beyond next todo seen out else
    if Program.isBox t then beyond next (next.getD t [] ++ todo) (seen.insert t) out else beyond next todo (seen.insert t) (t :: out)

/-- From code to a function of a library that it calls. -/
def callsOut : String := "calls out"

/-- A handler that nobody here makes. -/
def givenOutside : String := "what code outside of the project gives"

/-- The end of what `Ir/Only.lean` says of a call of something that came from a library. -/
def libraryGives : String := " calls a function that the library gives"

/-- An operation that goes through middleware leads to all that this runs, without the handlers of other operations. -/
structure Passed where
  op : String
  middleware : String
  /-- The handlers that it hands its requests to. -/
  handed : List String

/-- Interceptors of gRPC. `relays`: what each of them calls is only for a question that starts there, since each operation leads to its own handler. `keeps`: these have the handlers of all. -/
structure Around where
  relays : HashMap String (List String) := ∅
  keeps : List String := []

/-- Each operation that somebody sends or serves, as the rows say it, the functions that one leads to, and the middleware between the two. A function that a row made stands for those that it runs, and for those that lead to it. -/
def operations (out : HashSet String) (shown : String → String) (S : Only.Ans) (less : Fewer) (us : List Unit) : List Cli.Fact × List String × List Passed × Around :=
  let P := Rows.Project.of us S
  let D := P.ways
  let (sent, served) := (P.sent D, P.served D)
  if sent.isEmpty && served.isEmpty then ([], [], [], {}) else
  let ways := less.few ++ (S.goes.fold (init := (∅ : HashSet (String × String))) fun m (a, b, _) =>
    if (Program.isBox a || Program.isBox b) && !(Program.isLib a && Program.isLib b) && b != Program.dark then m.insert (less.rep a, less.rep b) else m).toList
  let on := (group (·.1) ways).map fun _ xs => xs.map (·.2)
  let to := (group (·.2) ways).map fun _ xs => xs.map (·.1)
  let home := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, u.name))
  let top := (us.map (·.name)).headD ""
  -- Of a request without an address the method can be known all the same.
  let ofMethod (m : String) := s!"{m} {httpGroup}"
  let methods := Told.once (sent.flatMap (·.methods))
  -- And of a route with a computed path the last part, as in `"/" + name + "/late"`. A request can have any text there.
  let ofLast (w : String) := s!"{httpGroup} that end with {w}"
  let ends (t : Rows.Told) : List Mitos.Region := if !t.http then [.any] else if !t.lasts.isEmpty then t.lasts.map fun w => .group (ofLast w) else if t.methods.isEmpty then [.group httpGroup] else t.methods.map fun m => .group (ofMethod m)
  let fact (rel : String) (who : List String) (t : Rows.Told) : List Cli.Fact := who.flatMap fun a => match t.op with
    | some op => [Told.link (home.getD a top) rel (shown a) op t.at']
    | none => (ends t).map (Told.hole (home.getD a top) rel (.name (shown a)) · (t.reason (rel == "sends")))
  let all (next : HashMap String (List String)) (ts : List Rows.Told) := HashMap.ofList ((Told.once (ts.map (·.who))).map fun t => (t, beyond next [less.rep t] ∅ []))
  let (who, runs) := (all to sent, all on served)
  let bound := group (·.1) (S.goes.fold (init := []) fun m (a, b, _) => if a.endsWith " bound" && b != Program.dark then (a, b) :: m else m)
  -- A method that is a value stands for the methods that it runs.
  let run (t : Rows.Told) (handler : Bool := true) :=
    -- A handler that a library made, as in `gin.WrapF(h)`, stands for those that it runs.
    let hs := t.handlers.flatMap fun h => if Program.isBox h then beyond on [less.rep h] ∅ [] else [h]
    ((runs.getD t.who []).filter fun f => !f.endsWith (Rows.ofProject "") && !Program.isBox f && !t.not.contains f && (hs.isEmpty || hs.contains f) == handler).flatMap fun f =>
    if f.endsWith " bound" then (bound.getD f []).map (·.2) else [f]
  -- What a route runs besides its handler. What a library gets there is one thing, and it leads on by itself.
  let direct := group (·.1) (S.goes.fold (init := []) fun m (a, b, _) => if Program.isBox a && b != Program.dark then (a, b) :: m else m)
  let first (t : Rows.Told) (op : String) : List Cli.Fact :=
    let hs := t.handlers.flatMap fun h => if Program.isBox h then beyond on [less.rep h] ∅ [] else [h]
    (Told.once ((direct.getD t.who []).map (·.2))).flatMap fun f => if t.not.contains f || t.steps.contains f || t.handlers.contains f then [] else
      if f.endsWith " bound" then ((bound.getD f []).filter fun (_, g) => home.contains g).map fun (_, g) => Told.link (home.getD g top) "runs first" op (shown g) t.at'
      else if f.endsWith (Rows.ofProject "") then []
      else if Program.isBox f then
        -- In one thing with the route there is its middleware too, and no walk may go on from that. With very much in it the walk comes there anyway.
        let gs := if less.rep f != less.rep t.who then [] else (runs.getD t.who []).filter fun g => home.contains g && !Program.isBox g && !t.not.contains g && !hs.contains g && !t.steps.contains g
        if less.rep f == less.rep t.who && gs.length ≤ Cli.Book.many then gs.map fun g => Told.link (home.getD g top) "runs first" op (shown g) t.at'
        else [Told.link top "gives first" op (Program.boxName (less.rep f)) t.at']
      else if home.contains f && !hs.contains f then [Told.link (home.getD f top) "runs first" op (shown f) t.at'] else []
  -- What a helper sends for its callers is at its parameter, `get(…)`. A question about `get` has it, and one about a caller only what this one asks for.
  let between (t : Rows.Told) : List Cli.Fact := (t.through.filter fun f => !Program.isBox f).flatMap fun f =>
    let at' := s!"{shown f}(…)"
    Told.link (home.getD f top) "takes" (shown f) at' t.at' :: match t.op with
      | some op => [Told.link (home.getD f top) "sends" at' op t.at']
      | none => (ends t).map (Told.hole (home.getD f top) "sends" (.name at') · (t.reason true))
  -- `protoc` makes a function that registers any server. If nobody calls it, nobody here serves the operation, also if the project has a type that fits.
  let words := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.name.word))
  let made := group (·.1) (us.flatMap fun u => u.fns.filterMap fun F => match F.line.splitOn ":" with
    | [f, n] => if (f.endsWith ".pb.go" || f.endsWith ".connect.go") && !Program.isBox F.name.text && (F.name.text.splitOn ".func").length == 1 then some (f, n.toNat?.getD 0, F.name.text) else none
    | _ => none)
  let nobody (at' : String) : Bool := match at'.splitOn ":" with
    | [f, n] => let n := n.toNat?.getD 0
      match (made.getD f []).foldl (init := (none : Option (Nat × String))) fun m (_, k, g) => if k ≤ n && m.all (·.1 ≤ k) then some (k, g) else m with
      | some (_, g) => out.contains g
      | none => false
    | _ => false
  -- A handler that only comes from outside has no name here, and then the line has to say so.
  let dark := S.goes.fold (init := (∅ : HashMap String String)) fun m (a, b, w) => if b == Program.dark then m.insert a w else m
  let unseen (t : Rows.Told) (who : List String) : List Cli.Fact := match t.op, dark[t.who]? with
    | some op, some w => if who.isEmpty then [Told.hole top "serves" .any (.name op) s!"{t.at'} serves it with {if w.endsWith libraryGives then givenOutside else "something that is not known"}"] else []
    | _, _ => []
  let asked := us.foldl (init := (∅ : HashSet String)) fun m u => u.steps.foldl (init := m) fun m s => match s with
    | .call { callee := .method _ f, site, .. } => if site.word.contains "_Handler" && (shown site.word).contains s!"_{f.word}_Handler" then m.insert ((site.word.splitOn "_Handler").headD "" ++ "_Handler") else m
    | _ => m
  -- People know the method that somebody wrote, and not the function that `protoc` made in front of it. So the operation leads to that one too.
  let lines := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.line))
  let real := S.goes.fold (init := (∅ : HashMap String (List String))) fun m (a, b, w) =>
    if w != Program.lent && a.contains "_Handler" && (words.getD b "") != "" && (lines.getD b "").contains ':' && (shown a).contains s!"_{words.getD b ""}_Handler" then
      m.alter ((a.splitOn "_Handler").headD "" ++ "_Handler") fun o => some (b :: o.getD []) else m
  let wrote (t : Rows.Told) (who : List String) : List Cli.Fact := match t.op with
    | some op => if t.http then [] else (Told.once (who.flatMap fun h => if asked.contains h then real.getD h [] else [])).map fun f => Told.link (home.getD f top) "serves" (shown f) op (lines.getD f "")
    | none => []
  -- One operation can be said many times, such as once for each way to it.
  let one (ts : List Rows.Told) : List Rows.Told := (ts.foldl (init := (([] : List Rows.Told), (∅ : HashSet (String × Option String × String × Bool × List String)))) fun (out, seen) t =>
    let k := (t.who, t.op, t.at', t.http, t.through ++ "" :: t.not ++ "" :: t.makers ++ "" :: t.methods ++ "" :: t.lasts ++ "" :: t.handlers); if seen.contains k then (out, seen) else (t :: out, seen.insert k)).1.reverse
  let http := some ["GET ", "HEAD ", "POST ", "PUT ", "PATCH ", "DELETE ", "OPTIONS ", "CONNECT ", "TRACE ", "QUERY ", "* "]
  let group : Cli.Fact := .group { name := httpGroup, under := http }
  (group :: methods.map (fun m => .group { name := ofMethod m, under := some [m ++ " ", "* "] }) ++ (Told.once (served.flatMap (·.lasts))).map (fun w => .group { name := ofLast w, under := http, words := some [w, "{}", "{**}"] }) ++ ((one sent).flatMap (fun t => fact "sends" (who.getD t.who []) t ++ between t) ++ (one served).flatMap fun t =>
    if t.who == "" then match t.op with
      -- Somebody serves this one, and it is not known who.
      | some op => [Told.hole top "serves" .any (.name op) t.why]
      | none => [Told.hole top "serves" .any (if t.http then .group httpGroup else .any) s!"{t.at'} serves operations that are not known"]
    else
      -- The code at the route calls `newHandler(s)`, and that is the name that people ask about.
      let who := run t
      -- The handler inside its middleware is not run by the route itself.
      let who := who ++ t.handlers.flatMap fun f => if f.endsWith " bound" then (bound.getD f []).map (·.2) else if home.contains f && !Program.isBox f then [f] else []
      if !t.http && nobody t.at' then [] else unseen t who ++ wrote t who ++ fact "serves" (Told.once (who ++ t.makers.filter (home.contains ·))) t ++
        -- Middleware runs before the handler. It is a step on the way, and serves nothing.
        (t.op.elim [] fun op => first t op ++
          t.steps.map fun f => Told.link (home.getD f top) "goes through" op (shown f) t.at')),
    served.flatMap run,
    let inside := P.inside D
    let handed := HashMap.ofList ((Told.once (served.flatMap (·.steps))).map fun f => (f, (inside.handed f).map shown))
    (served.foldl (init := (∅ : HashMap (String × String) Passed)) fun m t => t.op.elim m fun op => t.steps.foldl (init := m) fun m f => m.insertIfNew (op, f) ⟨op, shown f, handed.getD f []⟩).values,
    let (relays, keeps) := (P.interceptors D).partition (·.2)
    { relays := HashMap.ofList (relays.map fun (f, _) => (shown f, ((P.inside D).handed f true).map shown)), keeps := keeps.map (shown ·.1) })

/-- All that middleware leads to besides the handlers, for each operation that goes through it. That one can stand around another one of its kind says nothing new, and as a step
of its own a walk would go on from there to the handlers of all. -/
def beside (ps : List Passed) (facts : List Cli.Fact) : List Cli.Fact :=
  let by_ := group (·.middleware) ps
  let rel (r : String) : String := if r == "can-be" then "can run first" else if r == "gives" then "gives first" else "runs first"
  if ps.isEmpty then [] else facts.flatMap fun
    | .link u l => if l.rel == "takes" then [] else ((by_.getD l.src []).filter fun p => l.dst != l.src && !p.handed.contains l.dst).map fun p => .link u { l with src := p.op, rel := rel l.rel }
    | .hole u h => if h.rel == "takes" then [] else ((h.src.name?.map (by_.getD · [])).getD []).map fun p => .hole u { h with src := .name p.op, rel := rel h.rel }
    | _ => []

/-- **A method of something that nobody knows can send the operation with this name**, such as `client.listApiKeys()` if `client` has no type. Who calls it or hands it on is
said to send one that is not known, of those with this word. -/
def unknownClients (shown : String → String) (S : Only.Ans) (us : List Unit) : List Cli.Fact :=
  let asked := us.flatMap fun u => u.steps.filterMap fun
    | .load d p f => if f.startsWith "." && f.length > 1 && !(f.drop 1).contains '.' && (valsOf S p).any (fun | .any => true | .obj o _ => o.text == "a value without a type" | _ => false) then some (d.text, (f.drop 1).copy) else none
    | _ => none
  if asked.isEmpty then [] else
  let copies := group (·.1) (us.flatMap fun u => u.steps.filterMap fun | .copy d s => some (s.text, d.text) | _ => none)
  let has := asked.foldl (init := (∅ : HashMap String (List String))) fun m (d, w) =>
    let rec go (todo : List String) (seen : List String) : Nat → List String
      | 0 => seen
      | n + 1 => match todo with
        | [] => seen
        | x :: todo => if seen.contains x then go todo seen n else go (((copies.getD x []).map (·.2)) ++ todo) (x :: seen) n
    (go [d] [] 100).foldl (init := m) fun m x => m.alter x fun o => let ws := o.getD []; some (if ws.contains w then ws else w :: ws)
  let holes := us.flatMap fun u => u.steps.flatMap fun
    | .call c => if Program.isBox c.site.word then [] else
      let of (verb : String) (p : Name) := (has.getD p.text []).map fun w => (w, Told.hole u.name "sends" (.name (shown c.site.word)) (.group (named w)) s!"{c.site.text} {verb} {w} of a value that nobody knows")
      (match c.callee with | .value p => of "calls" p | _ => []) ++ c.args.flatMap (of "takes")
    | _ => []
  (Told.once (holes.map (·.1))).map (fun w => .group { name := named w, words := some [w], loosely := true }) ++ holes.map (·.2)
where named (w : String) : String := s!"operations with the name {w}"

/-! ### The answer -/

/-- What can be in one program. Go links a package only if the one with `main` imports it, also through others. A program with a unit that is not read whole
can have more, so nothing is said of it. `rels` never lead from one program to another. -/
def programs (shown : String → String) (rels : List String) (us : List Unit) : List Cli.Fact := Id.run do
  -- The names of a unit begin with its folder.
  let front (u : Unit) : Option String := (u.fns.find? fun F => F.name.text == s!"{u.name}.{F.name.word}" && F.name.word != "").bind fun F =>
    ((shown F.name.text).dropSuffix? s!".{F.name.word}").map (·.copy)
  let fronts := us.filterMap fun u => (front u).map (u, ·)
  let by' := HashMap.ofList (us.map fun u => (u.name, u))
  let plugs := HashSet.ofList ((us.filter fun u => u.steps.any fun | .call { callee := .known f, .. } => f.unit == "plugin" || f.text.startsWith "plugin." | _ => false).map (·.name))
  -- `go build ./...` wants a `main` in a plugin too, and nobody runs it, so it is empty. A program that loads plugins can have each of these.
  let mains := fronts.filter fun (u, _) => u.fns.any (·.name.text == s!"{u.name}.main")
  let (plugins, mains) := mains.partition fun (u, _) => !u.steps.any fun | .call c => c.site.word == s!"{u.name}.main" && !(c.callee matches .known _ && (c.callee.static.getD "") == s!"{u.name}.init") | _ => false
  let mut out := []
  for (u, at_) in mains do
    let mut seen : HashSet String := {u.name}
    let mut todo := [u]
    let mut whole := true
    repeat
      let v :: rest := todo | break
      todo := rest
      if v.gaps.any (·.src.text == "") then whole := false
      for w in v.imports ++ (if plugs.contains v.name then plugins.map (·.1.name) else []) do unless seen.contains w do
        seen := seen.insert w
        if let some w := by'[w]? then todo := w :: todo
    if whole then
      -- `v1.beta.Get` is in the package `v1.beta`, or a method of the type `beta` in `v1`.
      let plain (f : String) := !((f.splitOn "/").getLastD "").contains '.'
      out := .program at_ rels ((fronts.filter fun (v, f) => !seen.contains v.name && f != at_ && plain f).map (·.2)) :: out
  return out

/-- **The functions that code outside of the project can call**: those that nothing in the project gets to, such as the ones that a library is for. Of a ring that nothing
else gets to it is the first one. `S` is an answer in which nobody outside calls anything. -/
def outer (mine : String → Bool) (S : Only.Ans) (us : List Unit) : HashSet String := Id.run do
  let called := Rows.called S
  let nobodys := Rows.nobodys called
  let goes := S.goes.toList.filter fun (a, _, _) => a.startsWith "‹" || !nobodys a
  let next := group (·.1) goes
  let into := goes.foldl (init := (∅ : HashSet String)) fun m (a, b, _) => if a == b then m else m.insert b
  let (fns, others) := (us.flatMap (·.fns)).partition fun F => mine ((F.line.splitOn ":").headD "")
  let fns := fns.map (·.name)
  let others' := HashSet.ofList (others.map (·.name.text))
  -- To load a file runs it.
  let files := HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if d.kind == "module" then some d.name.text else none)
  let starts (n : Name) : Bool := files.contains n.text || n.word == "main" || ((n.text.splitOn ".").getLastD "").startsWith "init"
  let mut out : HashSet String := ∅
  let mut live : HashSet String := ∅
  for (n, first) in others.map (·.name, true) ++ (fns.filter fun n => !into.contains n.text).map (·, true) ++ fns.map (·, false) do
    if live.contains n.text && !first then continue
    unless starts n || others'.contains n.text || nobodys n.text do out := out.insert n.text
    let mut todo := [n.text]
    repeat
      let x :: rest := todo | break
      todo := rest
      unless live.contains x do
        live := live.insert x
        todo := (next.getD x []).map (·.2.1) ++ todo
  return out

/-- **The names that only tests have**: those of a test, and those of a unit that a test imports and nothing else does but more such units. No answer rests on it: a program
elsewhere can import such a unit too. `others` are what the files import that nobody read, such as those for another system. -/
def forTests (shown : String → String) (others : HashSet String) (us : List Unit) : List Cli.Fact := Id.run do
  let (tests, code) := us.partition (·.test)
  let by' := code.foldl (init := (∅ : HashMap String (List String))) fun m u => u.imports.foldl (init := m) fun m w => if w == u.name then m else m.alter w fun o => some (u.name :: o.getD [])
  let mains := code.filter fun u => u.fns.any (·.name.text == s!"{u.name}.main")
  let imports := HashMap.ofList (code.map fun u => (u.name, u.imports))
  let mut live : HashSet String := ∅
  let mut todo := mains.map (·.name)
  repeat
    let x :: rest := todo | break
    todo := rest
    unless live.contains x do
      live := live.insert x
      todo := imports.getD x [] ++ todo
  -- Without a program here all of it is a library.
  -- So it is for a package that no program here has, and for what its tests import.
  let tested (t : String) : Bool := live.toList.any fun w => match t.dropPrefix? w with | some r => !(r.any fun c => c == '/' || c.isAlphanum) || r.startsWith "_test" || r.startsWith " " | none => false
  let mut only : HashSet String := if mains.isEmpty then ∅ else .ofList (((tests.filter (tested ·.name)).flatMap fun u => u.imports.filter fun w => !u.name.startsWith w).filter fun w => imports.contains w && !live.contains w && !others.contains w)
  repeat
    let out := only.toList.filter fun w => (by'.getD w []).any (!only.contains ·)
    if out.isEmpty then break
    only := out.foldl (·.erase ·) only
  let names := us.flatMap fun u => if u.test || only.contains u.name then u.decls.map (shown ·.name.text) else (u.decls.filter (·.test)).map (shown ·.name.text)
  return if names.isEmpty then [] else [.apart Cli.onlyTests (Told.once names)]

/-- Functions that only the compiler has, with what each of them calls: a method with its object, `b.Publish` as a value, and a method that a type has by a field. -/
def wrappers (us : List Unit) : HashMap String Callee := us.foldl (init := ∅) fun m u => u.steps.foldl (init := m) fun m s => match s with
  | .call c => if (c.site.word.endsWith " bound" || c.site.word.endsWith " (by its field)") && c.site.text == "" then m.insert c.site.word c.callee else m
  | _ => m

/-- The calls that an extension asked for. `vals` says which functions a value can be, so a call through a field or an interface is there too. A function without a name
belongs to the one around it. Where a call goes to something that is not known, or a package is not read, one of these can be missing. `lent`: who gives this function to a
library, and where. Nobody sees with what it is called there. `fits`: what this function can call of an object that code outside gives. -/
def callsFor (wanted : List String) (shown : String → String) (vals : Name → List Val) (lent : String → List (String × String)) (fits : String → List Name) (us : List Unit) : List Cli.Fact :=
  if wanted.isEmpty then [] else
  let inner := HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if d.kind == "inner" then some d.name.text else none)
  let named (t : String) : String := if inner.contains t then ((shown t).splitOn ".func").headD "" else shown t
  let isOne (w n : String) : Bool := n == w || n.endsWith ("." ++ w) || n.endsWith ("/" ++ w)
  let asked (f : Name) : Bool := let n := shown f.text; wanted.any (isOne · n)
  let made := wrappers us
  let behind (f : Name) : Name := match made[f.text]? with | some (.known g) | some (.method _ g) => g | _ => f
  -- A package that is not read whole can have a call of what it imports, also through others. What no unit here has can be of any library.
  let by' := HashMap.ofList (us.map fun u => (u.name, u))
  let homes := wanted.map fun w => (w, (us.filter fun u => u.decls.any fun (d : Decl) => isOne w (shown d.name.text)).map fun (u : Unit) => u.name)
  let below (u : Unit) : HashSet String := Id.run do
    let mut (seen, todo) := ((∅ : HashSet String), [u.name])
    repeat
      let x :: rest := todo | break
      todo := rest
      unless seen.contains x do
        seen := seen.insert x
        todo := ((by'[x]?).map (·.imports)).getD [] ++ todo
    return seen
  (us.flatMap fun u => match u.test, u.gaps.find? (·.src.text == "") with
    | false, some g =>
      let has := below u
      homes.filterMap fun (w, hs) => if hs.isEmpty || hs.any has.contains || u.fns.isEmpty && u.decls.isEmpty then some (.lostCall w (if g.at' == "" then g.why else s!"{g.at'} {g.why}")) else none
    | _, _ => []) ++
  let impls := group (fun i : Impl => (i.type, i.word)) (us.flatMap (·.impls))
  us.flatMap fun u => if u.test then [] else
    let text := Rows.textOf u
    -- In JavaScript each call hands `this` on, and it comes first.
    let script := [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".vue", ".svelte", ".astro", ".mdx", ".html"].any (u.name.endsWith ·)
    u.steps.flatMap fun
      | .call c => if let some callee := made[c.site.word]? then
          match callee with
          | .known f | .method _ f => if !asked f then [] else (lent c.site.word).map fun (a, at') =>
            let (path, line) := match at'.splitOn ":" with | [p, n] => (p, n.toNat?.getD 0) | _ => (at', 0)
            .call (Lean.Json.mkObj [("unit", u.name), ("call", true), ("from", named a), ("to", shown f.text), ("args", .arr ((c.args.drop 1).map fun _ => .mkObj []).toArray), ("path", path), ("line", line)]).compress
          | .value _ => [] else
        let on : List Val := match c.callee with | .known _ => [] | .value p | .method p _ => vals p
        -- With the number of arguments that no person writes: the object of a method.
        let to : List (Name × Nat) := (match c.callee with
          | .known f => [(f, if f.text.startsWith "(" then 1 else 0)]
          | .value _ => on.filterMap (fun (v : Val) => match v with | .func f => some (if made.contains f.text then (behind f, 0) else (f, if f.text.startsWith "(" then 1 else 0)) | _ => none)
          | .method _ m => ((m :: on.flatMap (fun (v : Val) => match v with | .inst t => (impls.getD (t, m.word) []).map (fun (i : Impl) => behind i.fn) | _ => [])) ++
              ((fits c.site.word).filter fun (x : Name) => x.word == m.word).map behind).map (·, 1)).filter fun (f, _) => asked f
        let (path, line) := match c.site.text.splitOn ":" with | [p, n] => (p, n.toNat?.getD 0) | _ => (c.site.text, 0)
        let arg (a : Name) : Lean.Json := match text.ask a, (vals a).filterMap fun | .func g => some g | _ => none with
          | some t, _ => .mkObj [("text", t)]
          | none, [g] => .mkObj [("name", named (behind g).text)]
          | _, _ => .mkObj []
        to.eraseDups.map (fun (f, more) =>
          let given := c.args.drop (if script then 1 else more)
          .call (Lean.Json.mkObj [("unit", u.name), ("call", true), ("from", named c.site.word), ("to", shown f.text), ("args", .arr (given.map arg).toArray), ("path", path), ("line", line)]).compress) ++
        if on.contains .any then wanted.map (Cli.Fact.lostCall · s!"{c.site.text} calls something that is not known") else []
      | _ => []

/-- It is a name of nobody in the project, so only a question that goes backward comes to it. -/
def strangers : String := "code outside of the project"

structure Solved where
  facts : List Cli.Fact
  /-- What can be at a place. -/
  vals : Name → List Val
  /-- Who gives this function to a library that runs it, and where. -/
  lent : String → List (String × String)
  /-- What this function can call of an object that code outside gives. -/
  fits : String → List Name
  ok : Bool
  /-- The values are too many, and it stopped after so many facts. Then this is a part of the answer, and `Ir.cut` says so. -/
  cut : Option Nat := none

/-- A set of a unit: what its file exports, and the public members of that. Nobody outside can name the rest. -/
def importable : String := "what others can import"

/-- The functions in files of a script. -/
def anyScript : String := "functions of JavaScript and TypeScript"

/-- What a gap says, with its place. -/
def saysGap (g : Gap) : String := if g.at' == "" then g.why else s!"{g.at'} {g.why}"

/-- With `MITOS_TIMES` each part says how long it took. -/
def timed {α : Type} (what : String) (say : α → String) (act : _root_.Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure act
  let s := say x
  if (← IO.getEnv "MITOS_TIMES").isSome then IO.eprintln s!"{what}: {(← IO.monoMsNow) - t} ms  {s}"
  return x

/-- **What a person reads for one of these**: the method and where it becomes a value, or the type that has it and the method. Each leads somewhere else, so it does not get the name
of the method that it calls: then what one of them gets would be there for all. -/
def wrapped (shown : String → String) (ws : HashMap String Callee) (t : String) : String := match ws[t]? with
  | none => shown t
  | some c =>
    let front (s : String) := ".".intercalate (s.splitOn ".").dropLast
    if t.endsWith " bound" then s!"{match c with | .known f | .method _ f => shown f.text | .value _ => ""} (as a value in {shown (front t)})" else
      let t := (t.dropEnd " (by its field)".length).copy
      let type := front t
      s!"{shown (if type.startsWith "*" then (type.drop 1).copy else type)}.{(t.splitOn ".").getLastD ""}"

/-- `textOf`: the text of a unit that could not be read, if its files are known. `lost`: a package with this path is of a module of the project that could not be read. `mine` says which files are of the project. Generated code of a library is read too, and who calls that is no question. `last`: a part of an answer is of use. -/
def solved (most : Nat) (last : Bool) (alone : Bool) (mine : String → Bool) (textOf : String → Option (String × List String × List String)) (lost : String → Bool) (shown : String → String) (rels : List String) (who : String → String) (refs : String → Option String) (us : List Unit) : IO Solved := do
  let defined := HashSet.ofList (us.flatMap fun u => u.fns.map (·.name.text))
  let made := wrappers us
  let shown := wrapped shown made
  -- No line has the call in such a function, so its name stands for the place.
  let us := if made.isEmpty then us else us.map fun u => { u with steps := u.steps.map fun
    | .call c => if c.site.text == "" && made.contains c.site.word then .call { c with site := { c.site with text := shown c.site.word } } else .call c
    | s => s }
  let shared := us.flatMap fun u => u.decls.filter fun d => d.outside && !["type", "field", "method"].contains d.kind && !defined.contains d.name.text
  let script (f : String) : Bool := [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".vue", ".svelte", ".astro", ".mdx", ".html"].any (f.endsWith ·)
  -- In a script a class is an object with its methods in it, and who can name the class can make one.
  let classes := HashMap.ofList (us.map fun u => (u.name, (u.decls.filter fun d => d.kind == "type" && script d.file).map fun d => (⟨d.name.unit, d.name.word, d.name.text ++ " object"⟩ : Name)))
  -- Nothing runs in a type, and in Go and C nothing runs in a field or a constant either, so a walk has none. In a script one often holds the functions that people ask about, and
  -- in Lean each declaration is a step.
  let us := us.map fun u => { u with
    decls := u.decls.filter fun d => defined.contains d.name.text || d.file.endsWith ".lean" || d.kind != "type" && (script d.file || !["field", "const", "var"].contains d.kind) }
  -- Who reads such a value leads to it, and what its own text names is only for a question that starts there.
  let held := HashMap.ofList (us.flatMap fun u => (u.decls.filter fun d => script d.file && ["field", "const", "var"].contains d.kind && !defined.contains d.name.text).map fun d => (d.name.text, ()))
  -- What is named in a function inside of such a value is named in the value.
  let around := HashMap.ofList (us.flatMap fun u => u.refs.filterMap fun r => if r.how == Cli.encloses || r.how == Cli.enclosesNameless then some (r.dst.text, r.src) else none)
  let rec holder (fuel : Nat) (n : Name) : Name := if held.contains n.text then n else match fuel, around[n.text]? with | k + 1, some m => holder k m | _, _ => n
  let reads := us.flatMap fun u => u.refs.filterMap fun r =>
    let r := match holder 20 r.src with | h => if held.contains h.text then { r with src := h } else r
    if r.how != "uses" then none else if held.contains r.src.text then some (Told.link u.name "takes" (shown r.src.text) (shown r.dst.text) r.at')
    else if held.contains r.dst.text && defined.contains r.src.text then some (Told.link u.name "uses" (shown r.src.text) (shown r.dst.text) r.at') else none
  let sent := HashMap.ofList (us.filterMap fun u => (u.sets.lookup importable).map fun ns => (u.name, ns))
  let canName := HashMap.ofList (sent.toList.map fun (u, ns) => (u, HashSet.ofList (ns.map (·.text))))
  /- Code outside can name this of the unit, or its reader does not say so. The part of a class that is no object of it is named with it. -/
  let nameable (u t : String) : Bool := (canName[u]?).all fun ns => ns.contains t || ns.contains (t.dropEnd " static".length).copy && t.endsWith " static"
  -- What others can import gets outside with all that it leads to, and so does what such a function gives back. That counts in the second answer only.
  let us := us.map fun u => match sent[u.name]? with
    | none => u
    | some ns =>
      let fns := HashMap.ofList (u.fns.map fun F => (F.name.text, F))
      { u with sets := u.sets.filter (·.1 != importable)
               steps := ns.flatMap (fun n => match fns[n.text]? with | some F => F.outs.map (.copy Only.outside ·) | none => [.copy Only.outside { n with word := "" }]) ++
                 -- Who calls one can catch what it throws. The reader writes the first place, and `fails` of the rows the second one.
                 (if ns.isEmpty then [] else [.copy Only.outside ⟨"", "throw", "far thrown"⟩, .copy Only.outside ⟨"", "", "‹shared› thrown.it"⟩]) ++ u.steps }
  let source := us
  let own := HashSet.ofList (us.map (·.name))
  let sym := bySymbol us
  let asked := us.flatMap fun u => u.asked.filter (· matches .file _)
  let grown ← timed "rows" (fun us => s!"{us.length} units, {us.foldl (fun n u => n + u.steps.length) 0} steps") fun _ =>
    let us := Rows.grown us own.contains
    -- What only the core made rests on all that was read.
    (if sym.fns.isEmpty then us else us ++ [sym]).map fun u => (if u.asked.isEmpty && !own.contains u.name then { u with asked := asked.take 1 } else u).shared
  let us := Rows.heard grown
  let L := (Rows.Rules.of own.toList).with' us
  let solve (L : Only.Rules) (us : List Unit) := timed "solve" (fun (S, n) => s!"{n} facts, {S.goes.size} ways") fun _ => Only.solved L (Only.Code.of us) us most
  -- The first answer is about the project alone. The reader for Go has a step for what other packages do with the exported types.
  -- What nobody could read is said apart, below.
  let (S, n) ← solve L (us.map fun u => { u with steps := u.steps.filter fun | .is d _ | .copy d _ => d != Only.outside | _ => true })
  -- What is called there without anybody outside. All else that is not known comes from them.
  let here := S.goes.fold (init := (∅ : HashSet String)) fun m (_, b, w) => if b == Program.dark then m.insert w else m
  let methods := group (·.type) (us.flatMap (·.impls))
  let has (S : Only.Ans) (not : String → Bool) (p : Name) : List String := (valsOf S p).flatMap fun
    | .func f => if not f.text then [] else [f.text]
    | .inst t => (methods.getD t []).map (·.fn.text)
    | .obj o _ => if o == Only.outside then [] else (valsOf S (o.sub "{*}")).filterMap fun | .func f => some f.text | _ => none
    | _ => []
  -- What a library has of the project, if nobody else is there.
  let lent := Told.once (has S (fun _ => false) Only.outside)
  let uncalled ← timed "outer" (fun o => s!"{o.size}") fun _ => outer mine S (us.filter (own.contains ·.name))
  -- **Nobody outside can call a function that no file exports and that the project gives to nobody.** What gets outside with one that is exported is seen in the second answer.
  let homeOf := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, u.name))
  let out := if sent.isEmpty then uncalled else uncalled.filter fun f => (homeOf[f]?).all (nameable · f)
  -- The first answer has no calls from outside yet, so what is outside there was given away by the project.
  -- And what stands somewhere as a value: a function that nobody calls yet can give it to who calls it from outside, as `With` gives an option.
  let gave := HashSet.ofList (((valsOf S Only.outside).filterMap fun | .func f => some f.text | _ => none) ++
    us.flatMap fun u => u.steps.filterMap fun | .is d (.func f) => if d == Only.outside then none else some f.text | _ => none)
  let L := { L with api := fun F => L.api F || out.contains F.name.text }
  -- Functions that the project uses as a value, such as one that `Update` gives back. Outside can have these without a name.
  let types := HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if d.kind == "type" then some d.name.text else none)
  let taken := HashSet.ofList (us.flatMap fun u => u.steps.filterMap fun | .is p (.func f) => if p.text == "left out of the build" || types.contains f.text then none else some f.text | _ => none)
  -- Who calls it from outside can give it each of these functions, and an object of each type of the project. The reader for Go says itself which types it can make.
  let named : Name := ⟨"", "", "what code outside of the project names"⟩
  -- A library can find each function by its name.
  let all := us.any fun u => u.steps.any fun | .dark _ w => w == Rows.byItsName | _ => false
  -- What a function gives back that others can name is known outside too: `NewClient` gives a type that has no name there.
  let open' := HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if d.outside then some d.name.text else none)
  let us := us.map fun u => if !own.contains u.name then u else
    let free := u.fns.filter fun F => out.contains F.name.text
    { u with steps := (if all then u.fns else u.fns.filter fun F => !out.isEmpty && (open'.contains F.name.text || out.contains F.name.text && !F.line.contains ".go:")).map (fun F => .is named (.func F.name)) ++
        (Told.once ((if out.isEmpty then [] else u.fns.filter (open'.contains ·.name.text)).flatMap fun F => F.outs.flatMap fun p => (valsOf S p).filterMap fun | .inst t => some t | _ => none)).map (fun t => .is Only.outside (.inst t)) ++
        free.flatMap (fun F => (F.params.filter (·.text != "")).map (.is · Only.lib)) ++
        (if out.isEmpty then [] else ((classes.getD u.name []).filter fun o => nameable u.name (o.text.dropEnd " object".length).copy).map fun o => .is Only.outside (.obj o 0)) ++

        (if out.isEmpty || u.decls.any (·.file.endsWith ".go") then [] else ((Told.once (u.impls.map (·.type))).filter (nameable u.name)).map fun t => .is Only.outside (.inst t)) ++ u.steps }
  -- What is too much without anybody outside is so with them too.
  let (S, n) ← if n > most then pure (S, n) else solve L us
  let cut := if n > most then some most else none
  if cut.isSome && !last then return { facts := [], vals := fun _ => [], lent := fun _ => [], fits := fun _ => [], ok := false, cut }
  let got := HashSet.ofList (has S (fun _ => false) Only.outside)
  -- A function that a library made, as `f.bind(x)` does, is no function of the project. If it gets outside, so does what only such ones call.
  let onlyMade := if sent.isEmpty then [] else
    let real := HashSet.ofList (source.flatMap fun u => u.fns.map (·.name.text))
    let (made, called) := S.goes.fold (init := ((∅ : HashSet String), (∅ : HashSet String))) fun (made, called) (a, b, _) =>
      if !real.contains b || a == b then (made, called) else if real.contains a || !got.contains a then (made, called.insert b) else (made.insert b, called)
    made.toList.filter (!called.contains ·)
  let out := if sent.isEmpty then out else (uncalled.filter fun f => out.contains f || got.contains f).insertMany onlyMade
  -- A part of an answer is not closed, and it does not say that it is.
  let ok ← if cut.isSome then pure false else timed "check" toString fun _ => Only.closed L (Only.Code.of us) S us
  let (cause, place) ← timed "places" (fun _ => "") fun _ => told us S
  let less ← timed "boxes" (fun f => s!"{f.few.length} ways") fun _ => fewer S
  let (ops, starts, passed, around) ← timed "operations" (fun (fs, _) => s!"{fs.length}") fun _ => operations out shown S less grown
  -- Not every language sends and serves here. A fact of a relation that nobody asked this reader for would refuse the whole answer.
  let ops := ops.filter fun | .link _ l => rels.contains l.rel | .hole _ h => rels.contains h.rel | _ => true
  let vals := valsOf S
  let hands ← timed "handed" (fun h => s!"{h.only.size} ways, and {h.own.size} of callers") fun _ =>
    -- It makes ways finer, and that takes longer than all else if there are many. The answer is open anyway.
    if cut.isSome then {} else Handed.of L S vals starts us
  -- A variable that others can read has a place with its own name only in Go. Where it has none, nobody knows what is in it.
  let given := if all || shared.any (fun d => !(S.place.contains d.name || d.file.endsWith ".go")) then none else
    some (Told.once (open'.toList.filter defined.contains ++ (Only.outside :: shared.map (·.name)).flatMap (has S fun f => out.contains f && !gave.contains f && !taken.contains f)))
  -- Nobody calls those of `out`, and nobody gave away those that are not in `gave`. So each is there as one that can be called, and not as one that somebody gave away.
  let P : Program := { rules := L, units := us, ans := S, only := hands.only, own := hands.own, giver := hands.giver, starts := hands.starts, rep := less.rep, few := less.few, via := less.via, rank := less.rank, shown, place, cause, wild := Rows.Rules.wild, rels, who, refs, given }
  let facts ← timed "facts" (fun fs => s!"{fs.length}") fun _ => P.facts
  let facts := (if around.keeps.isEmpty then [] else [.apart "an interceptor of gRPC" around.keeps]) ++ beside passed facts ++ relayed around.relays facts
  -- What a library got is no name of a source. But a name without a file could be in any group, so each open place would stand behind it.
  -- It is a name of what the library keeps, and no code. So a question never means it.
  let boxed := facts.foldl (init := (∅ : HashSet String)) fun m f => match f with
    | .link _ l => [l.src, l.dst].foldl (fun m n => if n.startsWith Program.boxHead then m.insert n else m) m
    | _ => m
  let facts := boxed.toList.map (fun n => .name P.home "keeps" n (some P.home) none false none) ++ facts
  -- A row says what a library does with words of its own. No way goes on from there, so nobody has to see them.
  let bare (t : String) := !t.contains '.' && !t.contains '/' && !Program.isBox t
  let words := us.flatMap fun u => (if own.contains u.name then [] else (u.fns.map (·.name.text)).filter bare) ++ u.steps.filterMap fun
    | .call { callee := .method _ f, .. } => if f.unit == "" && bare f.text then some f.text else none
    | _ => none
  -- A symbol that somebody gives is the way from one language to another one.
  let ends := us.foldl (init := us.foldl (fun m u => u.symbols.foldl (fun m (s, _) => m.erase s) m) (HashSet.ofList words)) fun m u =>
    if own.contains u.name then u.fns.foldl (fun m F => m.erase F.name.text) m else m
  -- But what is not known behind a name stays, such as a symbol without code.
  let facts := dropped ends (Rows.textAsks us) facts
  -- **A library that calls something has it from the project, or from outside.** The first is a place that nobody knows. The second can only be if somebody is there, so it is a hole of its own.
  let theirs := S.goes.fold (init := (∅ : HashMap String (String × Bool))) fun m (a, b, w) =>
    if b == Program.dark && w.endsWith libraryGives then m.insert (P.says a w) ((w.dropEnd libraryGives.length).copy ++ " calls a function that code outside of the project gives", here.contains w) else m
  let fitters := Program.Fitters.of P.sizes lent
  let byLibrary := HashMap.ofList (P.counts.map fun n => (Program.away n, ((Program.away n).replace "code outside of the project can have" "a library has from the project", fitters.get n)))
  let facts := if out.isEmpty || given.isNone then facts else fromLibrary theirs byLibrary shown (if rels.contains "can-be" then "can-be" else "uses") facts
  -- A file that the build leaves out by a tag of the project can put only what it names into such a place, or a method. A person can say whether the build uses the tag.
  let tagged := (facts.foldl (init := (∅ : HashMap String String)) fun m f => match f with
    | .hole _ h => if m.contains h.why then m else match h.why.splitOn Program.leftOut with
      | [a, b] => m.insert h.why s!"the build uses the tag {b}, for {(a.splitOn ": ").getLastD a}"
      | _ => m
    | _ => m)
  let named' := "what a file names that the build leaves out, and methods"
  let facts := if tagged.isEmpty then facts else
    let fs := us.flatMap fun u => valsOf S ⟨u.name, "", "left out of the build"⟩ ++ (u.fns.filter (·.method)).map fun F => .func F.name
    Told.set named' (fs.filterMap fun | .func f => some (shown f.text) | _ => none) ::
      (group (·.2) tagged.toList).toList.map (fun (says, ws) => .unless says (ws.map (·.1)) false false) ++
      byTag tagged.contains named' facts
  -- Of a unit that could not be read at all nobody knows the names, so what is asked can be one of these.
  let unread := us.flatMap fun u => if !own.contains u.name || !u.fns.isEmpty || !u.decls.isEmpty then [] else
    (u.gaps.filter fun g => g.src.text == "" && g.dst.isEmpty).flatMap fun g =>
      let folder := ("/".intercalate (((g.at'.splitOn ":").headD "").splitOn "/").dropLast)
      let names := s!"names in {folder}/"
      .group { name := names, under := some (if folder == "" then [""] else [folder ++ "/", folder ++ "."]) } :: rels.map fun rel => Told.hole u.name rel (.group names) .any (saysGap g)
  -- Two such files can be in one folder, and a group is described once.
  let unread := (unread.foldl (init := ((∅ : HashSet String), #[])) fun (seen, fs) f => match f with
    | .group g => if seen.contains g.name then (seen, fs) else (seen.insert g.name, fs.push f)
    | f => (seen, fs.push f)).2.toList
  let facts := facts ++ unread
  -- What is not known here is no name that only another language has. An operation can be one, so those stay as they are.
  let facts := if alone then facts else onlyOurs facts
  -- The other way round, who leads to one of these is not all.
  let why (F : Fn) := s!"{F.line} {Cli.Book.uncalled}"
  let calls := (us.filter (own.contains ·.name)).flatMap fun u => u.fns.filterMap fun F => if out.contains F.name.text then
    some (F, Told.hole u.name "uses" (.name strangers) (.name (shown F.name.text)) (why F)) else none
  -- One that somebody calls here too gets only what these give it. For a question that starts there others can give it more.
  let (counts, forms) := (HashSet.ofList P.counts, Program.formsOf us)
  let more := (us.filter (own.contains ·.name)).flatMap fun u => u.fns.flatMap fun F =>
    if open'.contains F.name.text && !out.contains F.name.text then
      (hands.needs.getD F.name.text []).eraseDups.flatMap fun ask =>
        let g := match ask with | .run n => if counts.contains n then Program.away n else Told.byHand | .method m => Told.byName m.word
        [Told.hole u.name "takes" (.name (shown F.name.text)) (.group g) s!"{F.line} {Cli.Book.given}"]
    else []
  -- **Where the project puts nothing, only code outside can put something**, such as into a field that others can name. Else the call would go nowhere without a word.
  -- What a library gives back is its own, and a row does not always say that it gives something.
  let given' := us.foldl (init := (∅ : HashSet String)) fun m u => u.steps.foldl (init := m) fun m s => match s with | .call c => c.outs.foldl (fun m o => m.insert o.text) m | _ => m
  let comes := us.foldl (init := (∅ : HashMap String (List String))) fun m u => u.steps.foldl (init := m) fun m s => match s with
    | .copy d s => m.alter d.text fun o => some (s.text :: o.getD []) | .load d p _ => m.alter d.text fun o => some (p.text :: o.getD []) | _ => m
  let byCall (p : Name) : Bool :=
    let rec go (todo seen : List String) : Nat → Bool
      | 0 => true
      | n + 1 => match todo with
        | [] => false
        | x :: todo => if seen.contains x then go todo seen n else given'.contains x || go (comes.getD x [] ++ todo) (x :: seen) n
    go [p.text] [] 200
  let wordOf := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.name.word))
  let fitting := S.goes.fold (init := (∅ : HashSet (String × String))) fun m (a, b, w) => if w == Program.lent then m.insert (a, wordOf.getD b "") else m
  -- `x.map(f)` without a type is a call of each type of the language that has `map`, too. Then the part that the code would have to put there is not the only one.
  let spoken := HashSet.ofList (source.flatMap fun u => u.steps.filterMap fun
    | .call { callee := .known f, site, args := x :: _, .. } => if f.unit == "library" && f.text.startsWith "library js." then some (site.word, site.text, x.text) else none
    | _ => none)
  -- But nobody can have put anything into a part of an object that never left the project, such as the `toString` that a text asks each object for.
  let froms := us.foldl (init := (∅ : HashMap String (List (Name × Bool)))) fun m u => u.steps.foldl (init := m) fun m s => match s with
    | .copy d s => m.alter d.text fun o => some ((s, false) :: o.getD []) | .load d p _ => m.alter d.text fun o => some ((p, true) :: o.getD [])
    | .is d _ | .dark d _ | .join d _ _ => m.alter d.text fun o => some ((d, false) :: o.getD []) | _ => m
  let kept (p : Name) : Bool := (valsOf S p).all fun | .obj o _ => o != Only.outside && !Only.Name.isBox o && (valsOf S (Only.gone o)).isEmpty | .any => false | _ => true
  let closed (p : Name) : Bool :=
    let rec back (p : Name) : Nat → Bool
      | 0 => false
      | n + 1 => !given'.contains p.text && match froms[p.text]? with
        | some fs => fs.all fun (q, isLoad) => if (valsOf S q).isEmpty then q != p && back q n else isLoad && kept q
        | none => false
    back p 8
  let empty := source.flatMap fun u => u.steps.filterMap fun
    | .call c => if made.contains c.site.word || Program.isBox c.site.word || !c.site.text.contains ':' then none else
      let (p, dst) := match c.callee with
        | .value p => let s := Program.shape forms p c.args; (some p, if given.isSome && counts.contains s then Program.away s else Told.byHand)
        | .method p m => (if own.contains m.unit then some p else none, Told.byName m.word)
        | .known _ => (none, "")
      -- Nor does a type of the project fit, if all that is there comes from outside.
      let alien (p : Name) : Bool := match c.callee with
        | .method _ m => (valsOf S p).all (fun | .obj o _ => o == Only.outside | _ => false) && !fitting.contains (c.site.word, m.word)
        | _ => false
      if p.any fun p => p.text != "" && ((valsOf S p).isEmpty && !byCall p && !closed p || !(valsOf S p).isEmpty && alien p) && !spoken.contains (c.site.word, c.site.text, ((c.args.head?).map (·.text)).getD "") then some (Told.hole u.name "uses" (.name (shown c.site.word)) (.group dst) s!"{c.site.text} calls what only code outside of the project can put there") else none
    | _ => none
  -- A file of a script that is no library can be imported all the same, such as by a test, and its reader does not say what it exports. So each function there can come back from
  -- outside. The ones that the project itself gave away are links, and the others stand behind the line.
  let scripted := us.filter fun u => own.contains u.name && u.decls.any (script ·.file)
  let homes := HashMap.ofList (scripted.flatMap fun u => u.fns.map fun F => (F.name.text, u.name))
  let had := given.map HashSet.ofList
  let handed := scripted.flatMap fun u =>
    let named := HashSet.ofList (u.decls.filterMap fun d => if d.kind == "func" || d.kind == "method" then some d.name.text else none)
    u.fns.filterMap fun F => if named.contains F.name.text && had.all (·.contains F.name.text) && !out.contains F.name.text && !(hands.needs.getD F.name.text []).isEmpty then
      some (Told.hole u.name "takes" (.name (shown F.name.text)) (.group anyScript) s!"{F.line} {Cli.Book.given}") else none
  -- `b.cmp()` names the method, so each `cmp` of a class here fits, however many other functions there are.
  let byMember := group (·.1) (scripted.flatMap fun u => u.decls.filterMap fun d => if d.kind == "method" && defined.contains d.name.text then some (((d.shown.splitOn ".").getLastD ""), d.name.text) else none)
  let members := source.flatMap fun u => if homes.isEmpty then [] else
    let loads := HashMap.ofList (u.steps.filterMap fun | .load d _ f => if f.startsWith "." && !(f.drop 1).contains '.' then some (d.text, (f.drop 1).copy) else none | _ => none)
    u.steps.flatMap fun
      | .call { callee := .value p, site, .. } => match loads[p.text]? with
        | some m => if !homes.contains site.word || !(valsOf S p).any (fun | .obj o _ => o == Only.outside | _ => false) then [] else
            (Told.once ((byMember.getD m []).map (·.2))).filterMap fun f => if f == site.word then none else some (Told.link u.name (if rels.contains "can-be" then "can-be" else "uses") (shown site.word) (shown f) site.text)
        | none => []
      | _ => []
  let back := handed ++ S.goes.toList.filterMap fun (a, b, w) => if b != Program.dark || !w.endsWith libraryGives then none else
    homes[a]?.map fun u => Told.hole u "uses" (.name (shown a)) (.group anyScript) ((w.dropEnd libraryGives.length).copy ++ " calls a function that code outside of the project gives")
  let more := more ++ empty ++ (if back.isEmpty then [] else Told.set anyScript (homes.toList.map (shown ·.1)) :: back) ++ members
  let mine' := more
  -- **Code of the project that nobody could read is no code outside of it.** What only somebody else could give a function, that code can give it too. And who calls one of its
  -- functions comes to something that is not known, and not to a library.
  let blind := us.filter fun u => own.contains u.name && u.gaps.any fun g => g.src.text == ""
  let spells (u w : String) : Bool := (textOf u).all (·.1.contains w)
  let units := if blind.isEmpty then ∅ else HashMap.ofList (us.map fun u => (u.name, u))
  -- Who calls it with a number, or only reads what it has, hands it nothing that runs.
  let runs (x : Name) : Bool := (valsOf S x).any fun | .func _ | .obj .. | .inst _ | .any => true | _ => false
  let blinds := HashSet.ofList (blind.map (·.name))
  let into : HashMap String (List Name) := if blind.isEmpty then ∅ else us.foldl (init := ∅) fun m v => v.steps.foldl (init := m) fun m s =>
    let hand (u : String) (xs : List Name) := if u == v.name || !blinds.contains u then m else match xs.filter runs with | [] => m | xs => m.insert u (xs ++ m.getD u [])
    match s with
    | .call { callee := .known f, args, .. } => hand f.unit args
    | .copy d _ | .is d _ => hand d.unit [d]
    | _ => m
  let ofType := if blind.isEmpty then ∅ else us.foldl (init := (∅ : HashMap String (List String))) fun m u => u.impls.foldl (fun m i => m.alter i.type fun o => some (Told.once (i.fn.unit :: o.getD []))) m
  -- A function has its package, and so has a type with each of its methods. An object has what is in its parts.
  let parts (o : Name) : List Val := S.place.toList.flatMap fun (q, _) => if q != o && q.text.startsWith o.text then valsOf S q else []
  let handed (u : String) : Bool × List String := Id.run do
    let mut seen : HashSet String := ∅
    let mut wide := false
    let mut ps : List String := []
    let mut todo : List Val := ((into.getD u []).flatMap (valsOf S)).eraseDups
    repeat
      let x :: rest := todo | break
      todo := rest
      match x with
      | .func f => ps := f.unit :: ps
      | .inst t => ps := ofType.getD t [] ++ ps
      | .any => wide := true
      | .obj o _ =>
        if o == Only.outside || seen.contains o.text then continue
        seen := seen.insert o.text
        -- A few are followed. One with more in it can have anything.
        if seen.size > 20 then wide := true; break
        todo := (parts o ++ valsOf S o).eraseDups ++ todo
      | _ => pure ()
    return (wide, Told.once ps)
  let imported := HashMap.ofList (blind.filterMap fun u => (textOf u.name).map fun (t, _, _) => (u.name, Blind.importsOf t))
  let reaches := HashMap.ofList (blind.filterMap fun u => (Blind.reach imported textOf units handed u).map (u.name, ·))
  let homeOf := if blind.isEmpty then ∅ else HashMap.ofList (us.flatMap fun u => u.fns.flatMap fun F => [(F.name.text, F.name.unit), (shown F.name.text, F.name.unit)])
  let canCall (u : String) := s!"what {u} can call"
  let (blank, more') := if blind.isEmpty then ([], []) else
    let whys := HashMap.ofList (blind.map fun u => (u.name, (u.gaps.filter (·.src.text == "")).map saysGap))
    let called := source.flatMap fun u => u.steps.filterMap fun
      | .call { callee := .known f, site, .. } => if (whys.contains f.unit || !own.contains f.unit && lost f.unit) && !defined.contains f.text then some (u.name, site, f) else none
      | _ => none
    let ending (f : String) : String := (((f.splitOn " ").headD "").splitOn ".").getLastD ""
    let asked := Told.once (source.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, .. } => some m.word | _ => none)
    let given := (S.goes.toList.filterMap fun (a, b, w) => if Program.isBox a then none else
        if w == Program.lent then some (a, place a b, some (let w := wordOf.getD b ""; if w == "" then ending b else w)) else if b == Program.dark && w.endsWith libraryGives then some (a, (w.dropEnd libraryGives.length).copy, if wordOf.getD a "" != "" then none else some (ending a)) else none) ++
      empty.filterMap fun | .hole _ h => h.src.name?.map fun a => (a, (h.why.splitOn " ").headD "", (asked.find? fun m => h.dst == .group (Told.byName m)).or
          -- A method that a type has by a field is made by the compiler, and its name is that of the method that it calls.
          (if wordOf.getD a "" != "" then none else some (ending a))) | _ => none
    -- Code can only have a method that its text has the name of.
    -- It can also have an object of its own with the method, and somebody else hands that over.
    -- Many ask for the same name, and a text is long.
    let spelled := HashMap.ofList ((HashSet.ofList (given.filterMap (·.2.2))).toList.map fun m => (m, blind.filter (spells ·.name m)))
    let able (a : String) (m : Option String) : Option Unit := (m.elim blind (spelled.getD · [])).find? fun u =>
      (reaches[u.name]?).all fun r => r.wide || (homeOf[a]?).all r.packages.contains || m.any r.makes
    let names := "code that nobody could read"
    let bare := blind.any fun u => u.fns.isEmpty && u.decls.isEmpty
    (called.flatMap fun (u, site, f) => Told.link u "uses" (shown site.word) (shown f.text) site.text :: (match whys[f.unit]? with | some ws => ws.map (f.unit, ·) | none => whys.toList.flatMap fun (v, (ws : List String)) => ws.map (v, ·)).map fun (v, w) =>
        Told.hole u "uses" (.name (shown f.text)) (if reaches.contains v then .group (canCall v) else .any) w,
      Told.set names (blind.flatMap (fun u => u.decls.map (shown ·.name.text)) ++ called.map fun (_, _, f) => shown f.text) ::
        (HashSet.ofList (given.filterMap fun (a, at', m) => (able a m).map fun u => (a, at', m, u.name, ((whys.getD u.name []).head?).getD ""))).toList.flatMap fun (a, at', m, u, first) =>
          (match m with
            | some m => if asked.contains m then some [Mitos.Region.group (Told.byName m), .group names] else none
            | none => none).getD (if reaches.contains u then [.group (canCall u), .group names] else [if bare then .any else .group names]) |>.map fun dst =>
            Told.hole P.home "uses" (.name (if defined.contains a then shown a else a)) dst s!"{at'} can get something of code that is not read: {first}")
  let more := more ++ blank.map (fun | .hole u h => .hole u { h with dst := if alone then h.dst else .group ours } | f => f) ++
    more'.map (fun | .hole u h => .hole u { h with dst := if h.dst == .any && !alone then .group ours else h.dst } | f => f)
  -- And it calls only what it can name, or has as a value.
  -- An operation of gRPC has a service, and who serves or sends it writes that, or calls generated code with its name.
  let canServe (u : String) := s!"operations that {u} can serve or send"
  let operations := if reaches.isEmpty then [] else Told.once (ops.flatMap fun | .link _ l => if l.rel == "sends" then [l.dst] else if l.rel == "serves" then [l.src, l.dst] else [] | .hole _ h => (h.src.name?.toList ++ h.dst.name?.toList) | _ => []) |>.filter fun o => o.contains '/'
  let serves (r : Blind.Reach) (o : String) : Bool :=
    let service := (((o.splitOn "/").headD "").splitOn ".").getLastD ""
    o.contains ' ' || r.text.contains service || us.any fun v => r.packages.contains v.name && v.fns.any (·.name.word.contains service)
  -- The reader gives all that such a package imports to code outside, which is no value that the code has.
  let valued := if reaches.isEmpty then ∅ else HashSet.ofList (us.flatMap fun u => u.steps.filterMap fun
    | .is p (.func f) => if p == Only.outside || p == named || p.text == "left out of the build" then none else some f.text
    | _ => none)
  let shownHome := if reaches.isEmpty then ∅ else HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (shown F.name.text, u.name))
  -- Code behind a symbol knows the symbols that are given here, and what a call hands to it.
  let lostOf (w : String) : Bool := (w.splitOn Ir.noSymbol).length > 1
  let bySymbols := "what code behind a symbol can call"
  let symbols := HashSet.ofList (us.flatMap fun u => u.needs)
  let handedOver := if symbols.isEmpty then [] else us.flatMap fun u => u.steps.flatMap fun
    | .call { callee := .known f, args, .. } => if f.unit == "" && symbols.contains f.text then args.flatMap (valsOf S) else []
    | _ => []
  let plain := handedOver.all fun | .obj .. | .inst _ | .any => false | _ => true
  let to (u : String) (h : Mitos.Hole) : Option Mitos.Region := if plain && lostOf h.why then some (.group bySymbols) else match reaches[u]? with
    | none => some h.dst
    | some r => if h.dst != .any && h.dst != .group ours || h.src.name?.any (fun n => (shownHome[n]?).any (· != u)) then some h.dst else
      if h.rel == "serves" || h.rel == "sends" then (if r.wide then some h.dst else if r.net then some (.group (canServe u)) else none) else some (.group (canCall u))
  -- **Who calls a function of a library.** No way goes on from there, and a question can start or end at one.
  -- The reader for TypeScript writes `library util.inspect`. A literal of a struct stands as a call of `set T`, and that is no function.
  let bareName (f : String) : String := let t := shown f; ((t.dropPrefix? "library ").map (·.copy)).getD t
  -- A method of an interface from outside is code for a walk already, since a value of the project can be behind it. Then it stays that, and each call leads there.
  let (ends, had) := facts.foldl (init := ((∅ : HashSet String), (∅ : HashSet (String × String)))) fun (m, p) f => match f with
    | .link _ l => (m.insert l.dst, p.insert (l.src, l.dst)) | _ => (m, p)
  let outward := if !rels.contains callsOut then [] else source.flatMap fun u =>
    let calls := HashSet.ofList (u.steps.filterMap fun
      | .call { callee, site, .. } => match callee with
        | .known f | .method _ f => if f.text == "" || f.unit == "" || f.text.startsWith "set " || own.contains f.unit || defined.contains f.text || Program.isBox f.text || Program.isBox site.word then none else some (site.word, f.text, site.text)
        | .value _ => none
      | _ => none)
    -- Who has it as a value can call it without its name. Only a question about the function wants to hear of that, so the place at the other end is no name of the code.
    let values := HashSet.ofList (u.steps.filterMap fun
      | .is _ (.func f) => if f.text.contains '.' && f.unit != "" && !own.contains f.unit && !defined.contains f.text && !Program.isBox f.text then some f.text else none
      | _ => none)
    calls.toList.filterMap (fun (a, f, at') => if had.contains (shown a, bareName f) then none else
        some (Told.link u.name (if ends.contains (bareName f) then "uses" else callsOut) (shown a) (bareName f) at')) ++
      (values.toList.filter fun f => !ends.contains (bareName f)).map fun f => Told.hole u.name callsOut (.name s!"a value of {u.name}") (.name (bareName f)) s!"{u.name} has {bareName f} as a value"
  let called := outward.foldl (init := (∅ : HashSet String)) fun m f => match f with | .link _ l => if l.rel == callsOut then m.insert l.dst else m | _ => m
  let facts := if called.isEmpty then facts else unlisted called facts
  let sets := (if symbols.isEmpty then [] else [Told.set bySymbols (us.flatMap (fun u => u.symbols.map (shown ·.2.text)) ++ handedOver.filterMap fun | .func f => some (shown f.text) | _ => none)]) ++
    reaches.toList.map (fun (u, r) => Told.set (canServe u) (operations.filter (serves r))) ++ reaches.toList.map fun (u, r) => Told.set (canCall u) (us.flatMap fun v => (v.fns.map (fun F => (F.name, F.method)) ++ v.decls.filterMap fun d => if d.kind == "func" || d.kind == "method" then some (d.name, d.kind == "method") else none).filterMap fun (f, method) =>
        if r.has (valued.contains f.text) f method then some (shown f.text) else none)
  let calls := (if calls.isEmpty then [] else [Cli.Fact.unless Cli.Book.strangers (calls.map fun (F, _) => why F) false false]) ++ (match Told.once (theirs.toList.map (·.2.1) ++ (mine'.filterMap fun | .hole _ h => some h.why | _ => none) ++ ops.filterMap fun | .hole _ h => if h.why.endsWith givenOutside then some h.why else none | _ => none) with | [] => [] | whys => [Cli.Fact.unless Cli.Book.gives whys false false]) ++ more ++ calls.map (·.2)
  -- A question can start at a method of an interface that nobody here calls. What can stand behind it is what the types say.
  -- A reader says that of a parameter too, and that is no name to ask for.
  let asking := HashSet.ofList (us.flatMap fun u => u.decls.map (·.name.text))
  let behind := (Fits.join us).flatMap fun u => u.refs.filterMap fun r =>
    if r.how == "can-be" && asking.contains r.src.text && !defined.contains r.src.text && defined.contains r.dst.text then some (Told.link u.name "takes" (shown r.src.text) (shown r.dst.text) r.at') else none
  let unknown := unknownClients shown S (us.filter fun u => own.contains u.name && u.decls.any (script ·.file))
  let name := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.name))
  let maybe := (group (·.1) (S.goes.toList.filter (·.2.2 == Program.lent))).map fun _ xs => xs.filterMap (name[·.2.1]?)
  let into := if made.isEmpty then ∅ else group (·.2.1) (S.goes.toList)
  let lent (f : String) : List (String × String) := Id.run do
    let mut (seen, out, todo) := ((∅ : HashSet String), ([] : List (String × String)), ((into.getD f []).map (·.1)).filter Program.isBox)
    repeat
      let x :: rest := todo | break
      todo := rest
      unless seen.contains x do
        seen := seen.insert x
        for (a, b, _) in into.getD x [] do
          if Program.isBox a then todo := a :: todo else out := (a, place a b) :: out
    return out.eraseDups
  -- The name of a function that no line has is no place.
  let facts := onePerBox (if made.isEmpty then facts else placedAt facts)
  return { facts := sets ++ aimed to (facts ++ ops ++ calls ++ behind ++ reads ++ unknown ++ outward), vals, lent, fits := (maybe.getD · []), ok, cut }

/-- The names of a unit are in its files, so a gap of it says nothing of another folder. -/
def placed (us : List Unit) (facts : List Cli.Fact) : List Cli.Fact :=
  let files := HashMap.ofList (us.filterMap fun u =>
    let fs := Told.once ((u.decls.map (·.file)).filter (· != "") ++ (if u.decls.isEmpty then [] else u.gaps.filterMap fun g => match g.at'.splitOn ":" with | [f, _] => if f == "" then none else some f | _ => none))
    if fs.isEmpty then none else some (Told.inUnit u.name, fs))
  facts.map fun
    | .group g => .group { g with files := files[g.name]?.or g.files }
    | f => f

/-- **Who calls a parameter uses what is put there.** The parameter is a thing of its own, `Run(f)`, and it can be each function that a call writes there. The reader for Go says
that itself, with the name of the parameter. Elsewhere it has its number. -/
def callsParameter (us : List Unit) : List Unit :=
  let met := HashSet.ofList (us.flatMap fun u => u.refs.filterMap fun r => if r.how == "can-be" && r.src.text.endsWith ")" then some r.src.text else none)
  let fns := us.foldl (init := (∅ : HashMap String (Name × Nat × Bool))) fun m u => u.fns.foldl (init := m) fun m F =>
    F.params.zipIdx.foldl (fun m (p, i) => if p.text == "" then m else m.insert p.text (F.name, i, F.line.contains ".go:")) m
  let called (u : Unit) : List (Name × Nat × String × String) :=
    -- The first step of a function puts what it got into the variable with the name of the parameter.
    let vars := u.steps.foldl (init := (∅ : HashMap String (Name × Nat × String))) fun m s => match s with
      | .copy d s => match fns[s.text]? with
        | some (F, i, _) => if d.text.startsWith (F.text ++ ".") then m.insert d.text (F, i, s!"{F.text}({(d.text.splitOn ".").getLastD ""})") else m
        | none => m
      | _ => m
    u.steps.filterMap fun
      | .call { callee := .value p, site, .. } => match vars[p.text]?, fns[p.text]? with
        | some (F, i, t), _ => if met.contains t then some (F, i, t, site.text) else none
        | _, some (F, i, false) => some (F, i, s!"{F.text}(parameter {i})", site.text)
        | _, _ => none
      | _ => none
  let all := us.map called
  let names := HashMap.ofList (all.flatten.filterMap fun (F, i, t, _) => if met.contains t then none else some ((F.text, i), { F with text := t }))
  (us.zip all).map fun (u, mine) =>
    let values := if names.isEmpty then ∅ else u.steps.foldl (init := (∅ : HashMap String Name)) fun m s => match s with | .is p (.func f) => m.insert p.text f | _ => m
    { u with refs := u.refs ++ mine.map (fun (F, _, t, at') => { src := F, dst := { F with text := t }, how := "uses", at' }) ++
        if names.isEmpty then [] else u.steps.flatMap fun
          | .call { callee := .known f, args, site, .. } => args.zipIdx.filterMap fun (a, i) => do
            let p ← names[(f.text, i)]?
            return { src := p, dst := ← values[a.text]?, how := "can-be", at' := site.text }
          | _ => [] }

/-- Where a function calls a value, such as `c(1)` with `c` from a list. The line names nobody who runs there, so an answer about names says how many of these it left out. It is a link
from the function to itself with a relation of its own (`Cli.callsValue`), and no search goes along it. -/
def valueCalls (shown who : String → String) (reads : String → Bool) (us : List Unit) : List Cli.Fact := us.flatMap fun u =>
  let calls := u.steps.filterMap fun
    | .call { callee := .value _, site, .. } => if reads ((site.text.splitOn ":").headD "") then some (Told.link u.name Cli.callsValue (shown site.word) (shown site.word) site.text) else none
    | _ => none
  if calls.isEmpty then [] else .read u.name Cli.callsValue (who u.name) :: calls

/-- Which function is inside of which. A use belongs to the nearest one, so who asks for the outer one needs this. -/
def enclosing (shown who : String → String) (us : List Unit) : List Cli.Fact := us.flatMap fun u =>
  [Cli.encloses, Cli.enclosesNameless].flatMap fun rel =>
    match u.refs.filter (·.how == rel) with
    | [] => []
    | rs => .read u.name rel (who u.name) :: rs.map fun r => Told.link u.name rel (shown r.src.text) (shown r.dst.text) r.at'

/-- The facts for a question about who names a thing. Nothing runs in it, so nothing is solved. `by_` resolved the names, if nobody can know more than that. -/
def named (shown : String → String) (rels : List String) (who : String → String) (refs : String → Option String) (by_ : Option String) (us : List Unit) : List Cli.Fact :=
  let P : Program := { rules := {}, units := Fits.join (callsParameter us), ans := default, shown, rels, who, refs }
  -- A place that can name anything can name only what has the language of its reader.
  let facts := if by_.isNone then P.facts else .group { name := ours, own := true } :: P.facts.map fun
    | .hole u h => if h.dst == .any then .hole u { h with dst := .group ours } else .hole u h
    | f => f
  facts ++ (by_.map Cli.Fact.resolves).toList

end Ir
