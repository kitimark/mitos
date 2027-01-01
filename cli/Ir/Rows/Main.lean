module

import Ir.Rows.All
import Ir.Rows.Protocol
import Ir.Rows.Texts
import Ir.Symbol

/-!
# A small program for the rows

  mitos-rows ops <reader>,... <folder>,...            the operations that the project sends and serves
  mitos-rows ask <reader>,... <folder>,... <a> <b>    does `a` lead to `b`, also through an operation?
  mitos-rows questions <reader>,... <folder>,...      the same for each line `<a> tab <b>` of the input
  mitos-rows show <reader>,... <folder>,... <word>    the steps and the values of each place with this word in its name
  mitos-rows missing <reader>,... <folder>,...        the functions of libraries without a row that cause most open places
-/

open Ir Ir.Rows Std
open Cli.Codec (encode decode writeNat)

def recv (h : IO.FS.Stream) : IO Say := do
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
  | none => throw (.userError "what the reader sent is not of the schema")

/-- All units of a project, as the reader gives them. -/
def readAll (prog root : String) : IO (List Ir.Unit) := do
  let c ← IO.Process.spawn { cmd := prog, args := #[root], stdin := .piped, stdout := .piped, stderr := .inherit }
  let ask (q : Ask) : IO Say := do
    let b := encode ask q
    c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush; recv (.ofHandle c.stdout)
  let .units ns _ ← ask (.index (grpcFacts.packages)) | throw (.userError "no index")
  let .read us ← ask (.read ns) | throw (.userError "no units")
  let b := encode Ir.ask .stop
  c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  discard c.wait
  return us

structure Project where
  units : List Ir.Unit
  ans : Only.Ans
  words : Words

def rules : Only.Rules where
  typed := true
  inside f := f.unit == factUnit
  forgets f := ["fmt.", "log.Print", "log.Fatal", "log.Panic", "strings.", "bytes.", "strconv.", "errors.", "os.", "time.", "runtime", "io.", "encoding/binary."].any (f.startsWith ·)
  dark f := ["reflect.New", "reflect.NewAt", "reflect.Zero", "reflect.MakeFunc", "reflect.Copy"].contains f

def project (progs roots : String) : IO Project := do
  let us := (← ((progs.splitOn ",").zip (roots.splitOn ",")).mapM fun (p, r) => readAll p r).flatten
  let own := HashSet.ofList (us.map (·.name))
  let us := grown us own.contains
  let us := us ++ [bySymbol us]
  let quiet := us.map (·.quiet)
  let (X, _) := Only.solved rules (Only.Code.of quiet) quiet 1000000000
  return { units := us, ans := X, words := words X us }

def told (c : Call) (what : String) : Bool := c.callee == .known (fact what)
/-- A method of a library that nobody in the project calls through an interface tells nothing: the router, the connection or the address has no value then. -/
def Project.idle (P : Project) (c : Call) : Bool := c.site.unit == factUnit &&
  let at' := if c.callee == .known (fact "serves HTTP") then 4 else if c.callee == .known (fact "sends HTTP") then 1 else 0
  (c.args[at']?.map fun a => (P.words.others a).isEmpty && (P.words.at' [] 20 a).isEmpty).getD true


/-- An operation with who sends it, or what serves it. -/
structure Told where
  op : Option String
  who : String
  at' : String
  http : Bool
  deriving Inhabited

/-- Is this of a package of JavaScript, and not of the language or the browser? -/
def foreign (f : Name) : Bool := f.unit == "library" && !f.text.startsWith "library js."

def Project.calls (P : Project) : List Call := P.units.flatMap fun u => u.steps.filterMap fun | .call c => if P.idle c then none else some c | _ => none

def Project.sent (P : Project) : List Told := P.calls.flatMap fun c =>
  if told c "sends HTTP" then (Web.sends P.words.vals c).map fun o => ⟨o.map Web.name, c.site.word, c.site.text, true⟩
  else if told c "sends gRPC" then
    let vs := (c.args[1]?.map P.words.vals).getD []
    (if vs.isEmpty then [none] else vs.map fun | .text s => grpcName s | .mix ps => ps.getLast?.bind grpcName | _ => none).eraseDups.map fun o => ⟨o, c.site.word, c.site.text, false⟩
  else
    -- A package of somebody else that gets an address can ask for it, and so can what nobody knows.
    let other := match c.callee with
      | .known f => foreign f
      | .value p => (P.words.others p).any fun | .any => true | .func f => foreign f | _ => false
      | _ => false
    let addressed := c.args.any fun a => (P.words.vals a).any fun | .text s | .mix (s :: _) => s.startsWith "/" || s.startsWith "http" | _ => false
    if other && addressed then [⟨none, c.site.word, c.site.text, true⟩] else []

def Project.served (P : Project) : List Told :=
  let S : Sol := { vals := P.words.vals, need := fun _ => true, loose := false }
  P.calls.flatMap fun c =>
  if told c "serves HTTP" then
    let fs := ((c.args[3]?.map P.words.vals).getD []).filterMap fun | .func f => some f.text | _ => none
    (Web.serves P.words.vals c).flatMap fun o => fs.map fun f => ⟨o.map Web.name, f, c.site.text, true⟩
  else if told c "serves one gRPC" then
    let fs := ((c.args[1]?.map P.words.vals).getD []).filterMap fun | .func f => some f.text | _ => none
    ((c.args[0]?.map P.words.vals).getD []).flatMap fun v => fs.map fun f => ⟨match v with | .text s => grpcName s | _ => none, f, c.site.text, false⟩
  else if told c "serves gRPC" then
    -- What runs around each operation of this server runs for this one too.
    let ops := grpcFacts.serves.flatMap fun r => (rows S r c).map fun (o, h) => (r, o, h.text)
    let around (r : Serves) := r.around.flatMap fun f => ((c.args[0]?.map P.words.vals).getD []).flatMap fun
      | .obj o _ => (P.words.vals (o.sub f)).flatMap fun | .func f => [f.text] | .inst t => P.units.flatMap fun u => u.impls.filterMap fun i => if i.type == t then some i.fn.text else none | _ => []
      | _ => []
    if ops.isEmpty then [⟨none, "", c.site.text, false⟩] else ops.flatMap fun (r, o, h) => (h :: around r).map fun h => ⟨grpcName o, h, c.site.text, false⟩
  else []

def ops (P : Project) : IO _root_.Unit := do
  for f in P.sent do IO.println s!"sends\t{f.op.getD "?"}\t{f.who}\t{f.at'}"
  for f in P.served do IO.println s!"serves\t{f.op.getD "?"}\t{f.who}\t{f.at'}"

/-- The routes that a request of this client can come to. A narrower one takes it from a wider one. -/
def routesFor (o : String) (served : List Told) : List Told × Bool :=
  let all := (served.filterMap (·.op)).eraseDups.filterMap Cli.Route.Op.of?
  match Cli.Route.Op.of? o with
  | none => (served.filter (·.op == some o), false)
  | some c =>
    let hits := served.filter fun f => match f.op.bind Cli.Route.Op.of? with | some s => c.meets s != Cli.Route.Meets.no | none => false
    let clear := hits.filter fun f => match f.op.bind Cli.Route.Op.of? with | some s => c.clear s all | none => false
    (if clear.isEmpty then hits else clear, clear.isEmpty && !hits.isEmpty)

/-- Is this the name of an operation? -/
def isOp (n : String) : Bool := Cli.Route.isHttp n || n.contains '/' && (grpcName n).any (fun s => s == n || "/" ++ s == n) && !n.endsWith ".go"

/-- Where each function, box and operation leads, and what is open there. -/
def Project.links (P : Project) : HashMap String (List String) × HashMap String (List String) := Id.run do
  let sent := P.sent
  let served := P.served
  let mut next : HashMap String (List String) := ∅
  let mut holes : HashMap String (List String) := ∅
  for (x, y, w) in P.ans.goes do
    if y == "?" then holes := holes.insert x (w :: holes.getD x []) else next := next.insert x (y :: next.getD x [])
  for f in sent do
    match f.op with
    | some o =>
      next := next.insert f.who (o :: next.getD f.who [])
      if !next.contains o then
        next := next.insert o ((routesFor o (served.filter (·.http == f.http))).1.map (·.who))
        for s in (served.filter fun s => s.http == f.http && s.op.isNone).take 1 do holes := holes.insert o [s!"{s.at'} serves an operation that is not known"]
    | none => holes := holes.insert f.who (s!"{f.at'} sends an operation that is not known" :: holes.getD f.who [])
  for s in served do if let some o := s.op then
    next := next.insert o (s.who :: next.getD o [])
  return (next, holes)

def askOne (P : Project) (links : HashMap String (List String) × HashMap String (List String)) (a b : String) : IO UInt32 := do
  let (next, holes) := links
  -- An operation that nobody here sends comes to routes too.
  let next := if Cli.Route.isHttp a then next.insert a ((routesFor a (P.served.filter (·.http))).1.map (·.who) ++ next.getD a []) else next
  let all := P.units.flatMap fun u => u.fns.map (·.name.text)
  let abs := (P.calls.filterMap fun c => match c.callee with | .method _ m => some m.text | _ => none).eraseDups
  let bare (s : String) := String.join ((s.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let named (n : String) := if isOp n then [n] else (all ++ abs).filter fun t => t == n || t.endsWith s!".{n}" || t.endsWith s!"/{n}" || ((bare t).replace "(*" "" |>.replace "(" "" |>.replace ")" "").endsWith s!".{n}"
  let near (x y : String) := match Cli.Route.Op.of? x, Cli.Route.Op.of? y with | some x, some y => x.meets y != Cli.Route.Meets.no || y.meets x != Cli.Route.Meets.no | _, _ => false
  let wild := (P.calls.filterMap fun c => c.callee.static.bind fun f =>
    if ["(reflect.Value).Set", "(reflect.Value).SetPointer", "(reflect.Value).SetMapIndex", "(reflect.Value).Call"].contains f then some s!"{c.site.text} calls {f}, which can change each value" else none).take 1
  -- The language calls each init before main.
  let inits := if a == "main" then all.filter fun t => (t.splitOn ".init").length > 1 else []
  let as := named a; let bs := if Cli.Route.isHttp b then b :: next.keys.filter (near · b) else named b
  if as.isEmpty || bs.isEmpty then IO.println s!"NAME {a} {as.length} {b} {bs.length}"; return 2
  let mut seen : HashMap String String := HashMap.ofList ((as ++ inits).map (·, ""))
  let mut todo := as ++ inits
  let mut hs : List String := wild
  for _ in [0:1000000] do
    match todo with
    | [] => break
    | x :: r =>
      todo := r; hs := holes.getD x [] ++ hs
      for y in next.getD x [] do unless seen.contains y do seen := seen.insert y x; todo := y :: todo
  let yes := bs.any seen.contains
  IO.println s!"{if yes then "YES" else if hs.isEmpty then "NO" else "OPEN"} check true {if yes then "" else (hs.eraseDups.take 2).toString}"
  if (← IO.getEnv "WAY").isSome then if let some b := bs.find? seen.contains then
    let mut x := b
    for _ in [0:60] do
      IO.println s!"  {x}"
      x := seen.getD x ""
      if x == "" then break
  return 0

def showPlaces (P : Project) (w : String) : IO _root_.Unit := do
  for u in P.units do for x in u.steps do
    let t := (repr x).pretty 1000000
    if t.contains w then IO.println t
  let names := P.ans.place.fold (fun (m : HashMap Nat (List Name)) p i => m.insert i (p :: m.getD i [])) ∅
  let name (i : Nat) := ((names.getD i []).head?.getD default).text
  for (p, i) in P.ans.place.toList do if p.text.contains w then
    IO.println s!"{p.text} = {((P.words.vals p).map fun v => (repr v).pretty 1000000)}"
    IO.println s!"    from {((P.words.back.getD i []).map name).take 12}"

/-! ### Rows that are missing -/

/-- The name of a function of a library, as a row would have it. -/
def rowName (f : Name) : String := if f.unit == "library" then Script.canon f.text else if f.unit == "" then f.text else Go.canon f.text

/-- For each open place of the project, what it comes from. Goes back from what is not known to the calls of libraries that it came out of, and counts each function once for
each open place. -/
def missing (P : Project) : IO _root_.Unit := do
  let own := HashSet.ofList (P.units.flatMap fun u => u.fns.map (·.name))
  -- A box is what a library got at one call, and what it gives there. So each one stands for the function of that call.
  let mut boxes : HashMap String Name := ∅
  let mut gives : HashMap Nat (List Name) := ∅
  for c in P.calls do if let some f := Callee.name c.callee then unless own.contains f do
    boxes := boxes.insert (Only.box c).text f
    for o in c.outs do if let some i := P.ans.place[o]? then gives := gives.insert i (f :: gives.getD i [])
  let dark : HashMap Nat String := Id.run do
    let mut m := ∅
    for u in P.units do for s in u.steps do match s with
      | .dark d w => if let some i := P.ans.place[d]? then m := m.insert i w
      | .is d .any => if let some i := P.ans.place[d]? then m := m.insertIfNew i "something that the reader does not know"
      | _ => pure ()
    return m
  let mut count : HashMap String Nat := ∅
  let mut opens := 0
  for c in P.calls do
    let p := match c.callee with | .value p | .method p _ => p | .known _ => default
    let vs := if p.text == "" then [] else P.words.others p
    unless strange vs do continue
    opens := opens + 1
    let mut why : List String := []
    for v in vs do if let .obj o _ := v then if let some f := boxes[o.text]? then why := rowName f :: why
    for q in P.words.behind p do if let .nr i := q then
      why := (gives.getD i []).map rowName ++ why
      if let some w := dark[i]? then why := s!"({w})" :: why
    for w in (if why.isEmpty then ["(no function: a value of a library gets there)"] else why).eraseDups do count := count.insert w (count.getD w 0 + 1)
  IO.println s!"{opens} calls are open. What they come from, with the number of calls:"
  for (w, n) in (count.toArray.qsort fun x y => x.2 > y.2 || x.2 == y.2 && x.1 < y.1).toList.take 40 do IO.println s!"{n}\t{w}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["ops", p, r] => ops (← project p r); return 0
  | ["questions", p, r] =>
    let P ← project p r
    let links := P.links
    let mut line ← (← IO.getStdin).getLine
    while line != "" do
      if let [a, b] := (line.dropEndWhile (· == '\n')).toString.splitOn "\t" then discard <| askOne P links a b
      line ← (← IO.getStdin).getLine
    return 0
  | ["missing", p, r] => missing (← project p r); return 0
  | ["show", p, r, w] => showPlaces (← project p r) w; return 0
  | ["ask", p, r, a, b] | ["reach", p, r, a, b] => let P ← project p r; askOne P P.links a b
  | _ => IO.eprintln "mitos-rows ops|ask|missing <readers> <folders> ..."; return 2
