module

import Ir.Rows.Operations
import Ir.Rows.Rules
import Ir.Symbol
import Ir.Run
import Cli.Reader

/-!
# A small program for the rows

  mitos-rows ops <reader>,... <folder>,...            the operations that the project sends and serves
  mitos-rows ask <reader>,... <folder>,... <a> <b>    does `a` lead to `b`, also through an operation?
  mitos-rows questions <reader>,... <folder>,...      the same for each line `<a> tab <b>` of the input
  mitos-rows show <reader>,... <folder>,... <word>    the steps and the values of each place with this word in its name
  mitos-rows facts <go|ts> <folder>                   the links and holes that `mitos` has, one JSON object a line. `testdata/shapes` reads it
  mitos-rows used <reader>,... <folder>,...           how many calls each row has
  mitos-rows unused <reader>,... <folder>,...         the rows that nothing in these folders calls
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
  let .units ns _ ← ask (.index (grpcPackages)) | throw (.userError "no index")
  let .read us ← ask (.read ns) | throw (.userError "no units")
  let b := encode Ir.ask .stop
  c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  discard c.wait
  return us

def project (progs roots : String) : IO Project := do
  let us := (← ((progs.splitOn ",").zip (roots.splitOn ",")).mapM fun (p, r) => readAll p r).flatten
  let own := HashSet.ofList (us.map (·.name))
  let us := grown us own.contains
  let us := us ++ [bySymbol us]
  let quiet := heard us
  let (X, _) := Only.solved (Rules.of (us.map (·.name))) (Only.Code.of quiet) quiet 1000000000
  let t ← IO.monoMsNow
  let P ← IO.lazyPure fun _ => Project.of us X
  let n := P.words.table.size
  if (← IO.getEnv "MITOS_TIMES").isSome then IO.eprintln s!"texts: {(← IO.monoMsNow) - t} ms, {n} places"
  if n == 0 && !(asksFor X us).isEmpty then IO.eprintln "the check of the texts failed, so no text is known"
  return P

def ops (P : Project) : IO _root_.Unit := do
  let D := P.ways
  for f in P.sent D do IO.println s!"sends\t{f.op.getD "?"}\t{f.who}\t{f.at'}\t{f.why}"
  for f in P.served D do IO.println s!"serves\t{f.op.getD "?"}\t{f.who}\t{f.at'}\t{f.why}"

def askOne (P : Project) (links : HashMap String (List String) × HashMap String (List String)) (a b : String) : IO UInt32 := do
  let (next, holes) := links
  -- An operation that nobody here sends comes to routes too.
  let (next, holes) := if Cli.Route.isHttp a then
      let to := (routesFor a ((P.served P.ways).filter (·.http))).1.flatMap P.runs ++ next.getD a []
      (next.insert a to, if to.isEmpty then holes.insert a (((P.served P.ways).filter fun t => t.http && t.op.isNone).map (·.reason false) ++ holes.getD a []) else holes)
    else (next, holes)
  let all := P.units.flatMap fun u => u.fns.map (·.name.text)
  let abs := (P.calls.filterMap fun c => match c.callee with | .method _ m => some m.text | _ => none).eraseDups
  let bare (s : String) := String.join ((s.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let shown := P.units.flatMap fun u => u.decls.filterMap fun d => if d.shown == "" then none else some (d.shown, d.name.text)
  let named (n : String) := if isOp n then [n] else
    let ts := (shown.filterMap fun (s, t) => if s == n || s.endsWith s!".{n}" || s.endsWith s!"/{n}" then some t else none) ++ (all ++ abs).filter fun t => t == n || t.endsWith s!".{n}" || t.endsWith s!"/{n}" || ((bare t).replace "(*" "" |>.replace "(" "" |>.replace ")" "").endsWith s!".{n}"
    -- A generic interface has one method for each argument of its type.
    ts ++ abs.filter fun t => t.contains "(of " && ts.contains (t.splitOn "(of ").head!
  let near (x y : String) := match Cli.Route.Op.of? x, Cli.Route.Op.of? y with | some x, some y => x.meets y != Cli.Route.Meets.no || y.meets x != Cli.Route.Meets.no | _, _ => false
  let wild := (P.calls.filterMap fun c => c.callee.static.bind fun f =>
    if Rules.wild f then some s!"{c.site.text} calls {f}, which can change each value" else none).take 1
  -- The language calls each init before main.
  let inits := if a == "main" then all.filter fun t => (t.splitOn ".init").length > 1 else []
  let as := (named a).flatMap fun a => if next.contains (a ++ "(…)") || holes.contains (a ++ "(…)") then [a, a ++ "(…)"] else [a]
  let bs := if Cli.Route.isHttp b then b :: next.keys.filter (near · b) else named b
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

/-- From where each place gets what it has. -/
def back (X : Only.Ans) : Array (List Nat) := Id.run do
  let mut m := Array.replicate X.vals.size []
  for i in [0:X.to.size] do for j in X.to[i]!.list do m := m.modify j (i :: ·)
  return m

def showPlaces (P : Project) (w : String) : IO _root_.Unit := do
  for u in P.units do for x in u.steps do
    let t := (repr x).pretty 1000000
    if t.contains w then IO.println t
  let names := P.ans.place.fold (fun (m : HashMap Nat (List Name)) p i => m.insert i (p :: m.getD i [])) ∅
  let name (i : Nat) := ((names.getD i []).head?.getD default).text
  let back := back P.ans
  for (p, i) in P.ans.place.toList do if p.text.contains w then
    IO.println s!"{p.text} = {((P.words.vals p).map fun v => (repr v).pretty 1000000)}"
    IO.println s!"    from {((back.getD i []).map name).take 12}"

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
  let back := back P.ans
  let behind (p : Name) : List Nat := Id.run do
    let some i := P.ans.place[p]? | return []
    let mut seen : HashSet Nat := {i}
    let mut todo := [i]
    repeat
      let i :: more := todo | break
      todo := more
      for j in back.getD i [] do if !seen.contains j then seen := seen.insert j; todo := j :: todo
    return seen.toList
  let mut sites : HashSet String := ∅      -- a row can make more than one call at a place of the source
  for c in P.calls do
    let p := match c.callee with | .value p | .method p _ => p | .known _ => default
    let vs := if p.text == "" then [] else P.words.others p
    let site := s!"{c.site.unit} {c.site.word} {c.site.text}"
    unless strange vs && !sites.contains site do continue
    sites := sites.insert site
    opens := opens + 1
    let mut why : List String := []
    for v in vs do if let .obj o _ := v then if let some f := boxes[o.text]? then why := rowName f :: why
    for i in behind p do
      why := (gives.getD i []).map rowName ++ why
      if let some w := dark[i]? then why := s!"({w})" :: why
    for w in (if why.isEmpty then ["(no function: a value of a library gets there)"] else why).eraseDups do count := count.insert w (count.getD w 0 + 1)
  IO.println s!"{opens} places with a call are open. What they come from, with the number of calls:"
  for (w, n) in (count.toArray.qsort fun x y => x.2 > y.2 || x.2 == y.2 && x.1 < y.1).toList.take 40 do IO.println s!"{n}\t{w}"

/-- The rows that no call of this project has. For the small programs, that is the list of rows that nothing shows. -/
def unused (progs roots : String) : IO _root_.Unit := do
  let us := (← ((progs.splitOn ",").zip (roots.splitOn ",")).mapM fun (p, r) => readAll p r).flatten
  let names := HashSet.ofList (us.flatMap fun u => u.steps.flatMap fun | .call c => (Callee.name c.callee).toList.flatMap (fun f => [rowName f, anyType (rowName f)]) | .is _ (.func f) => [rowName f] | _ => [])
  let rest := all.filter fun r => !names.contains r.callee
  IO.println s!"{rest.length} of {all.length} rows have no call here"
  for r in rest do IO.println r.callee

/-- How many calls of this project each row has. Says which row needs a program first. -/
def used (progs roots : String) : IO _root_.Unit := do
  let us := (← ((progs.splitOn ",").zip (roots.splitOn ",")).mapM fun (p, r) => readAll p r).flatten
  let names := HashSet.ofList (all.map (·.callee))
  let mut count : HashMap String Nat := ∅
  for u in us do for s in u.steps do
    let f? := match s with | .call c => Callee.name c.callee | .is _ (.func f) => some f | _ => none
    if let some f := f? then
      let n := rowName f
      let n := if names.contains n then n else anyType n
      if names.contains n then count := count.insert n (count.getD n 0 + 1)
  for (w, n) in (count.toArray.qsort fun x y => x.2 > y.2 || x.2 == y.2 && x.1 < y.1) do IO.println s!"{n}\t{w}"

/-- What `mitos` says of this Git folder: who sends and serves an operation, and what each function leads to. -/
def facts (reader root : String) : IO UInt32 := do
  let some r := Cli.readers.find? (·.name == reader) | IO.eprintln s!"there is no reader {reader}"; return 2
  let git ← IO.Process.output { cmd := "git", args := #["ls-files", "-co", "--exclude-standard"], cwd := some root }
  let mut bad := false
  for (_, f) in ← Cli.readCore [r] root ((git.stdout.splitOn "\n").filter (· != "")) [] false false do
    if let some why := f.failed then IO.eprintln why; bad := true
    let line (xs : List (String × String)) := IO.println (Lean.Json.mkObj (xs.map fun (k, v) => (k, Lean.Json.str v))).compress
    let list (xs : List String) := Lean.Json.arr (xs.map Lean.Json.str).toArray
    for (name, g) in f.groups.toList do if name.startsWith (Ir.Carry.owned reader Ir.httpGroup) then
      IO.println (Lean.Json.mkObj ([("group", Lean.Json.str name), ("under", list (g.under.headD []))] ++ (g.words.map fun ws => ("words", list ws.toList)).toList)).compress
    for l in f.links do line [("rel", l.rel), ("from", l.src), ("to", l.dst), ("at", l.at_)]
    for h in f.holes do
      line ([("rel", h.rel), ("hole", h.why), ("from", h.src.name?.getD "")] ++ match h.dst with | .name n => [("to", n)] | .group g => [("among", g)] | .any => [])
  return if bad then 1 else 0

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
  | ["facts", r, d] => facts r d
  | ["used", p, r] => used p r; return 0
  | ["unused", p, r] => unused p r; return 0
  | ["missing", p, r] => missing (← project p r); return 0
  | ["show", p, r, w] => showPlaces (← project p r) w; return 0
  | ["ask", p, r, a, b] | ["reach", p, r, a, b] => let P ← project p r; askOne P P.links a b
  | _ => IO.eprintln "mitos-rows ops|ask|missing <readers> <folders> ..."; return 2
