module

public import Ir.Fits
public import Ir.Facts
public import Ir.Solved
public import Ir.Symbol
public import Ir.Rows.All
public import Ir.Rows.Protocol
public import Ir.Rows.Operations
public import Ir.Rows.Rules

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

/-- What it writes to the other output goes to a person. One that says something else than the contract can wait for ever, so it is stopped. -/
def start (prog : String) (args : List String) (root : String) : IO Pipe := do
  let c ← IO.Process.spawn { cmd := prog, args := args.toArray, cwd := some root, stdin := .piped, stdout := .piped, stderr := .inherit, setsid := true }
  let good ← IO.mkRef true
  let put (a : Ask) : IO _root_.Unit := do
    let b := encode ask a
    c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  return {
    send := fun a => do
      good.set false
      put a
      let x ← recv (.ofHandle c.stdout)
      good.set true
      return x
    stop := do
      if ← good.get then try put .stop catch _ => pure () else c.kill
      discard <| c.wait }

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
    for p in c.args do if let some r := why p then for b in [box, (Only.ref p).text] do cause := cause.insertIfNew (b, "gives a library something that is not known") s!"{r}, at {at_}"
    match c.callee with
    | .known f => place := place.insertIfNew (a, f.text) at_
    | .method _ m => place := place.insertIfNew (a, m.text) at_
    | .value _ => pure ()
    -- Where a function calls something that only the values say, its first such call is a place to begin.
    unless c.callee matches .known _ || some'.contains a do some' := some'.insert a; first := first.insert a at_
  let (cause', place', first', boxes') := (cause, place, first, boxes)
  return (fun a w => cause'[(a, w)]?, fun a b => ((place'[(a, b)]?).or (boxes'[a]?)).getD (first'.getD a ""))

/-- Boxes that lead to each other get one name, and of the ways between the others those stay that no two others say. -/
def fewer (S : Only.Ans) : (String → String) × List (String × String) := Id.run do
  let mut ids : HashMap String Nat := ∅
  let mut names : Array String := #[]
  let mut next : Array (Array Nat) := #[]
  for (a, b, _) in S.goes do if Program.isBox a && Program.isBox b && a != b then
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
  for i in done.reverse do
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
  for i in [0:n] do
    let mut covered : HashSet Nat := ∅
    for j in less[i]!.toList.mergeSort fun x y => less[x]!.size ≥ less[y]!.size do unless covered.contains j do
      out := (names[i]!, names[j]!) :: out
      covered := less[j]!.fold (·.insert ·) covered
  let (at', named, rings) := (ids, names, ring)
  return (fun a => match at'[a]? with | some i => named[rings[i]!]! | none => a, out)

/-! ### Who sends and who serves -/

/-- Operations of HTTP. A hole that leads only there opens nothing else. -/
def httpGroup : String := "operations of HTTP"

/-- The functions that a box leads to, or the other way round, through other boxes. -/
partial def beyond (next : HashMap String (List (String × String × String))) (pick : String × String × String → String) (todo : List String) (seen : HashSet String) (out : List String) : List String :=
  match todo with
  | [] => out.eraseDups
  | t :: todo => if seen.contains t then beyond next pick todo seen out else
    if Program.isBox t then beyond next pick ((next.getD t []).map pick ++ todo) (seen.insert t) out else beyond next pick todo (seen.insert t) (t :: out)

/-- Each operation that somebody sends or serves, as the rows say it. A function that a row made stands for those that it runs, and for those that lead to it. -/
def operations (shown : String → String) (S : Only.Ans) (us : List Unit) : List Cli.Fact :=
  let P := Rows.Project.of us S
  let D := P.ways
  let (sent, served) := (P.sent D, P.served D)
  if sent.isEmpty && served.isEmpty then [] else
  let on := group (·.1) S.goes.toList
  let to := group (·.2.1) S.goes.toList
  let home := HashMap.ofList (us.flatMap fun u => u.fns.map fun F => (F.name.text, u.name))
  let top := (us.map (·.name)).headD ""
  let fact (rel verb : String) (who : List String) (t : Rows.Told) : List Cli.Fact := who.map fun a => match t.op with
    | some op => Told.link (home.getD a top) rel (shown a) op t.at'
    | none => Told.hole (home.getD a top) rel (.name (shown a)) (if t.http then .group httpGroup else .any) s!"{t.at'} {verb} an operation that is not known"
  let who (t : Rows.Told) := beyond to (·.1) [t.who] ∅ []
  -- A method that is a value stands for the methods that it runs.
  let run (t : Rows.Told) := ((beyond on (·.2.1) [t.who] ∅ []).filter fun f => f != Program.dark && !f.endsWith (Rows.ofProject "") && !t.not.contains f).flatMap fun f =>
    if f.endsWith " bound" then ((on.getD f []).map (·.2.1)).filter (· != Program.dark) else [f]
  -- What a helper sends for its callers is at its parameter, `get(…)`. A question about `get` has it, and one about a caller only what this one asks for.
  let between (t : Rows.Told) : List Cli.Fact := (t.through.filter fun f => !Program.isBox f).flatMap fun f =>
    let at' := s!"{shown f}(…)"
    Told.link (home.getD f top) "takes" (shown f) at' t.at' :: match t.op with
      | some op => [Told.link (home.getD f top) "sends" at' op t.at']
      | none => [Told.hole (home.getD f top) "sends" (.name at') (if t.http then .group httpGroup else .any) s!"{t.at'} sends an operation that is not known"]
  let group : Cli.Fact := .group { name := httpGroup, under := some ["GET ", "HEAD ", "POST ", "PUT ", "PATCH ", "DELETE ", "OPTIONS ", "CONNECT ", "TRACE ", "QUERY ", "* "] }
  group :: (sent.flatMap (fun t => fact "sends" "sends" (who t) t ++ between t) ++ served.flatMap fun t =>
    if t.who == "" then [Told.hole top "serves" .any (if t.http then .group httpGroup else .any) s!"{t.at'} serves operations that are not known"] else
      -- The code at the route calls `newHandler(s)`, and that is the name that people ask about.
      fact "serves" "serves" (run t ++ t.makers.filter (home.contains ·)).eraseDups t).eraseDups

/-! ### The answer -/

/-- What can be in one program. Go links a package only if the one with `main` imports it, also through others. A program with a unit that is not read whole, or that
loads a plugin, can have more, so nothing is said of it. `rels` never lead from one program to another. -/
def programs (shown : String → String) (rels : List String) (us : List Unit) : List Cli.Fact := Id.run do
  -- The names of a unit begin with its folder.
  let front (u : Unit) : Option String := (u.fns.find? fun F => F.name.text == s!"{u.name}.{F.name.word}" && F.name.word != "").bind fun F =>
    ((shown F.name.text).dropSuffix? s!".{F.name.word}").map (·.copy)
  let fronts := us.filterMap fun u => (front u).map (u, ·)
  let by' := HashMap.ofList (us.map fun u => (u.name, u))
  let mut out := []
  for (u, at_) in fronts do
    unless u.fns.any (·.name.text == s!"{u.name}.main") do continue
    let mut seen : HashSet String := {u.name}
    let mut todo := [u]
    let mut whole := true
    repeat
      let v :: rest := todo | break
      todo := rest
      if v.imports.contains "plugin" || v.gaps.any (·.src.text == "") then whole := false
      for w in v.imports do unless seen.contains w do
        seen := seen.insert w
        if let some w := by'[w]? then todo := w :: todo
    if whole then
      -- `v1.beta.Get` is in the package `v1.beta`, or a method of the type `beta` in `v1`.
      let plain (f : String) := !((f.splitOn "/").getLastD "").contains '.'
      out := .program at_ rels ((fronts.filter fun (v, f) => !seen.contains v.name && f != at_ && plain f).map (·.2)) :: out
  return out

/-- **Code that no program of the project runs**, such as a library, or what nobody calls yet. Somebody else runs it, and can put something where the project puts nothing.
So a call through a place without any value is open there. In code that a program runs it is closed: then nothing is there. -/
def empty (shown : String → String) (S : Only.Ans) (vals : Name → List Val) (us : List Unit) : List Cli.Fact := Id.run do
  let next := group (·.1) S.goes.toList
  let tops := us.flatMap fun u => (u.decls.filter (·.kind == "module")).map (·.name.text) ++ (u.fns.filter fun F => F.name.word == "main" || ((F.name.text.splitOn ".").getLastD "").startsWith "init").map (·.name.text)
  let mut live : HashSet String := ∅
  let mut todo := tops
  repeat
    let x :: rest := todo | break
    todo := rest
    unless live.contains x do
      live := live.insert x
      todo := (next.getD x []).map (·.2.1) ++ todo
  let mut out := []
  for u in us do for s in u.steps do
    let .call c := s | continue
    if live.contains c.site.word || Program.isBox c.site.word then continue
    -- What asks a value for its text calls `toString` of it, and nobody who hands over a text means that one.
    if (match c.callee with | .value p => p.text.endsWith "› as text" | _ => false) then continue
    let (p, to) ← match c.callee with
      | .value p => pure (p, Mitos.Region.group Told.byHand)
      | .method p m => pure (p, .group (Told.byName m.word))
      | .known _ => continue
    if (vals p).isEmpty then
      out := Told.hole u.name "uses" (.name (shown c.site.word)) to s!"{c.site.text} calls something that code outside of this project puts there" :: out
  return out.eraseDups

/-- The calls that an extension asked for. `vals` says which functions a value can be, so a call through a field or an interface is there too. A function without a name
belongs to the one around it. Where a call goes to something that is not known, one of these can be missing. -/
def callsFor (wanted : List String) (shown : String → String) (vals : Name → List Val) (us : List Unit) : List Cli.Fact :=
  if wanted.isEmpty then [] else
  let inner := HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if d.kind == "inner" then some d.name.text else none)
  let named (t : String) : String := if inner.contains t then ((shown t).splitOn ".func").headD "" else shown t
  let asked (f : Name) : Bool := let n := shown f.text; wanted.any fun w => n == w || n.endsWith ("." ++ w) || n.endsWith ("/" ++ w)
  let impls := group (fun i : Impl => (i.type, i.word)) (us.flatMap (·.impls))
  us.flatMap fun u => if u.test then [] else
    let text := Rows.textOf u
    u.steps.flatMap fun
      | .call c =>
        let on : List Val := match c.callee with | .known _ => [] | .value p | .method p _ => vals p
        let to : List Name := (match c.callee with
          | .known f => [f]
          | .value _ => on.filterMap (fun (v : Val) => match v with | .func f => some f | _ => none)
          | .method _ m => m :: on.flatMap (fun (v : Val) => match v with | .inst t => (impls.getD (t, m.word) []).map Impl.fn | _ => [])).filter asked
        let (path, line) := match c.site.text.splitOn ":" with | [p, n] => (p, n.toNat?.getD 0) | _ => (c.site.text, 0)
        let arg (a : Name) : Lean.Json := match text.ask a, (vals a).filterMap fun | .func g => some g | _ => none with
          | some t, _ => .mkObj [("text", t)]
          | none, [g] => .mkObj [("name", named g.text)]
          | _, _ => .mkObj []
        to.eraseDups.map (fun (f : Name) =>
          -- The receiver is no argument for a person. A function that is called through a value can have it bound already.
          let given := if f.text.startsWith "(" && !(c.callee matches .value _) then c.args.drop 1 else c.args
          .call (Lean.Json.mkObj [("unit", u.name), ("call", true), ("from", named c.site.word), ("to", shown f.text), ("args", .arr (given.map arg).toArray), ("path", path), ("line", line)]).compress) ++
        if on.contains .any then wanted.map (Cli.Fact.lostCall · s!"{c.site.text} calls something that is not known") else []
      | _ => []

/-- Without the links to names that only a row has, such as `serves HTTP`, or the word of a method that a library calls. Nobody can ask for them, and nothing is behind them: what
runs there has links of its own. -/
def forPeople (us : List Unit) (facts : List Cli.Fact) : List Cli.Fact :=
  let inner := HashSet.ofList (us.flatMap fun u => (if u.name == Rows.factUnit then u.fns.map (·.name.text) else []) ++ u.steps.filterMap fun
    | .call c => (match c.callee with | .method _ m => if m.unit == "" && m.word == m.text then some m.text else none | _ => none)
    | _ => none)
  let leads := HashSet.ofList (facts.filterMap fun | .link _ l => if inner.contains l.src then some l.src else none | _ => none)
  facts.filter fun | .link _ l => !inner.contains l.dst || leads.contains l.dst | _ => true

structure Solved where
  facts : List Cli.Fact
  /-- What can be at a place. -/
  vals : Name → List Val
  ok : Bool

/-- With `MITOS_TIMES` each part says how long it took. -/
def timed {α : Type} (what : String) (say : α → String) (act : _root_.Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure act
  let s := say x
  if (← IO.getEnv "MITOS_TIMES").isSome then IO.eprintln s!"{what}: {(← IO.monoMsNow) - t} ms  {s}"
  return x

def solved (shown : String → String) (rels : List String) (who : String) (refs : String → Option String) (us : List Unit) : IO Solved := do
  let own := HashSet.ofList (us.map (·.name))
  let sym := bySymbol us
  let asked := us.flatMap fun u => u.asked.filter (· matches .file _)
  let grown ← timed "rows" (fun us => s!"{us.length} units, {us.foldl (fun n u => n + u.steps.length) 0} steps") fun _ =>
    let us := Rows.grown us own.contains
    -- What only the core made rests on all that was read.
    (if sym.fns.isEmpty then us else us ++ [sym]).map fun u => if u.asked.isEmpty && !own.contains u.name then { u with asked := asked.take 1 } else u
  let us := Rows.heard grown
  let L := Rows.Rules.of own.toList
  let K := Only.Code.of us
  let (S, _) ← timed "solve" (fun (S, n) => s!"{n} facts, {S.goes.size} ways") fun _ => Only.solved L K us 1000000000
  let ok ← timed "check" toString fun _ => Only.closed L K S us
  let (cause, place) ← timed "places" (fun _ => "") fun _ => told us S
  let (rep, few) ← timed "boxes" (fun (_, few) => s!"{few.length} ways") fun _ => fewer S
  let P : Program := { rules := L, units := us, ans := S, rep, few, shown, place, cause, wild := Rows.Rules.wild, rels, who, refs }
  let facts ← timed "facts" (fun fs => s!"{fs.length}") fun _ => forPeople us P.facts
  let ops ← timed "operations" (fun fs => s!"{fs.length}") fun _ => operations shown S grown
  let vals (p : Name) := ((S.place[p]?).map fun i => (Only.at' S.vals i).list.filterMap (S.val[·]?)).getD []
  let more ← timed "empty" (fun fs => s!"{fs.length}") fun _ => empty shown S vals us
  return { facts := facts ++ ops ++ more, vals, ok }

/-- The facts for a question about who names a thing. Nothing runs in it, so nothing is solved. `by_` resolved the names, if nobody can know more than that. -/
def named (shown : String → String) (rels : List String) (who : String) (refs : String → Option String) (by_ : Option String) (us : List Unit) : List Cli.Fact :=
  let P : Program := { rules := {}, units := Fits.join us, ans := default, shown, rels, who, refs }
  P.facts ++ (by_.map Cli.Fact.resolves).toList

end Ir
