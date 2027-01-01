module

public import Ir.Facts
public import Ir.Solved
public import Ir.Symbol
public import Ir.Rows.All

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

/-- The names of all units, and what the reader asked the disk for them. -/
def Pipe.index (p : Pipe) : IO (List String × List Cli.Question) := do
  let .units names asked ← p.send (.index []) | throw (.userError "the reader gave no index")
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
  let us ← timed "rows" (fun us => s!"{us.length} units, {us.foldl (fun n u => n + u.steps.length) 0} steps") fun _ =>
    let us := Rows.grown us own.contains
    (if sym.fns.isEmpty then us else us ++ [{ sym with asked := (us.filter fun u => !u.symbols.isEmpty || !u.needs.isEmpty).flatMap (·.asked) }]).map (·.quiet)
  let K := Only.Code.of us
  let (S, _) ← timed "solve" (fun (S, n) => s!"{n} facts, {S.goes.size} ways") fun _ => Only.solved L K us 1000000000
  let ok ← timed "check" toString fun _ => Only.closed L K S us
  let (cause, place) ← timed "places" (fun _ => "") fun _ => told us S
  let P : Program := { rules := L, units := us, ans := S, shown, place, cause, wild, rels, who, refs }
  let facts ← timed "facts" (fun fs => s!"{fs.length}") fun _ => P.facts
  return { facts, ok }

/-- The facts for a question about who names a thing. Nothing runs in it, so nothing is solved. `by_` resolved the names, if nobody can know more than that. -/
def named (shown : String → String) (rels : List String) (who : String) (refs : String → Option String) (by_ : Option String) (us : List Unit) : List Cli.Fact :=
  let P : Program := { rules := {}, units := us, ans := default, shown, rels, who, refs }
  P.facts ++ (by_.map Cli.Fact.resolves).toList

end Ir
