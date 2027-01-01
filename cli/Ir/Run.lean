module

public import Ir.Facts
public import Ir.Fast
public import Ir.Symbol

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

/-- All units of a project. -/
def Pipe.all (p : Pipe) : IO (List String × List Unit) := do
  let .units names ← p.send (.index []) | throw (.userError "the reader gave no index")
  let .read us ← p.send (.read names) | throw (.userError "the reader gave no units")
  let got := HashSet.ofList (us.map (·.name))
  if let some n := names.find? (!got.contains ·) then throw (.userError s!"the reader did not say what is in {n}")
  return (names, us)

/-! ### Why a place is open -/

/-- From each place that nobody knows, along the ways that values take. The reason that is named first is the one of the reader. -/
def reasons (us : List Unit) (net : Net) : Name → Option String := Id.run do
  let some any := net.valIds[Val.any]? | return fun _ => none
  let own := HashSet.ofList (us.flatMap fun u => u.fns.map (·.name))
  let steps := us.flatMap (·.steps)
  let from' : List (Name × String) :=
    steps.filterMap (fun | .dark d w => some (d, w) | _ => none) ++
    steps.flatMap (fun
      | .call c => match c.callee with
        | .known f => if own.contains f then [] else c.outs.map (·, s!"comes from {f.text}")
        | _ => []
      | _ => []) ++
    us.flatMap fun u => u.fns.flatMap fun F => F.params.map (·, "comes from who calls it, and that can be anyone")
  let mut why : Array (Option String) := .replicate net.names.size none
  for (p, w) in from' do
    let some i := net.ids[p]? | continue
    if why[i]!.isSome || !net.has[i]!.contains any then continue
    why := why.set! i (some w)
    let mut todo := [i]
    repeat
      let j :: rest := todo | break
      todo := rest
      for k in net.to[j]! do
        if why[k]!.isNone && net.has[k]!.contains any then
          why := why.set! k (some w)
          todo := k :: todo
  let all := why
  return fun p => (net.ids[p]?).bind fun i => all[i]!

/-! ### The solution -/

structure Solved where
  program : Program
  ok : Bool

/-- A solution with a list of the places that it speaks of. What no step writes has no value, so a place that only an answer asks for is added. -/
def solved (T : Protocol) (rules : Rules) (outer : List Call → Outer) (shown : Name → String) (rels : List String) (who : String) (refs : String → Option String) (us : List Unit) : Solved :=
  let sym := bySymbol us
  let us := if sym.fns.isEmpty then us else us ++ [{ sym with asked := (us.filter fun u => !u.symbols.isEmpty || !u.needs.isEmpty).flatMap (·.asked) }]
  let us := if T.sends.isEmpty && T.serves.isEmpty && T.ones.isEmpty then us.map (·.quiet) else us
  let (S, _, net) := whole rules false us.toArray
  let names := us.map (·.name)
  let R : Read := { units := us, names, having := fun _ => names }
  let calls := us.flatMap fun u => u.steps.filterMap fun | .call c => some c | _ => none
  let why := reasons us net
  let P : Program := { rules := T, read := R, sol := S, shown, outer := outer calls, why := fun p => (why p).getD "is not known", rels, who, refs }
  let I := Program.index R
  let stored := us.flatMap fun u => u.steps.filterMap fun | .store _ _ s => some s | _ => none
  let need := net.names.foldl (·.insert ·) (Program.reach P I (stored ++ calls.flatMap fun c => P.hands c ++ c.outs) ∅)
  let S := { S with need := need.contains }
  { program := { P with sol := S }, ok := check T I.has S need.toList }

end Ir
