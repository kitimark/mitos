module

public import MitosGate.Parallel
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
`MitosGate.Parallel.runJobs` against the world its theorems cannot see: real tasks. The proofs hold
for every answer `IO.waitAny'` could give, and leave to these checks that the handler launches
`run items[i]` and tags it with `i`. Sleeps are 100 ms or more apart, so a loaded machine can slow
a check but not reorder what it observes.
-/

namespace MitosGateTest.Suite.Parallel

open MitosGate.Parallel

def ok? : Except IO.Error Nat → Option Nat
  | .ok v => some v
  | .error _ => none

def errText : Except IO.Error Nat → String
  | .ok _ => ""
  | .error e => toString e

def run (_ : Context) : CheckM Unit := do
  -- Results come back in input order, although the jobs end in reverse order.
  let ended ← IO.mkRef ([] : List Nat)
  let ready ← IO.mkRef ([] : List Nat)
  let rs ← runJobs 4 [0, 1, 2, 3] (fun i => do IO.sleep (UInt32.ofNat (150 * (3 - i))); pure i)
    (hooks := { onDone := fun i _ => ended.modify (· ++ [i]),
                onReady := fun i v => do
                  if ok? v != some i then throw (IO.userError "onReady got another job's result")
                  ready.modify (· ++ [i]) })
  expectEq "results at their own index, jobs ending in reverse" (rs.toList.map ok?)
    [some 0, some 1, some 2, some 3]
  expectEq "onDone runs in the order jobs end" (← ended.get) [3, 2, 1, 0]
  expectEq "onReady runs in input order, each once" (← ready.get) [0, 1, 2, 3]

  -- At most n at once, and n are reached.
  let live ← IO.mkRef 0
  let peak ← IO.mkRef 0
  let _ ← runJobs 3 (List.range 8) fun i => do
    let now ← live.modifyGet fun c => (c + 1, c + 1)
    peak.modify (max · now)
    IO.sleep 100
    live.modify (· - 1)
    pure i
  expectEq "at most n jobs run at once, and n do" (← peak.get) 3

  -- A heavy job runs alone and holds back the jobs behind it.
  let live ← IO.mkRef 0
  let heavyOn ← IO.mkRef false
  let broken ← IO.mkRef ([] : List Nat)
  let rs ← runJobs 4 (List.range 6) (heavy := fun i => i == 2) fun i => do
    let now ← live.modifyGet fun c => (c + 1, c + 1)
    if i == 2 then
      if now != 1 then broken.modify (· ++ [i])
      heavyOn.set true
    else if ← heavyOn.get then broken.modify (· ++ [i])
    IO.sleep 100
    if i == 2 then heavyOn.set false
    live.modify (· - 1)
    pure i
  expectEq "a heavy job runs alone" (← broken.get) []
  expectEq "a heavy job's neighbours still run, each once" (rs.toList.map ok?)
    (List.range 6 |>.map some)

  -- A job that throws is an error at its own index, and the others still run.
  let rs ← runJobs 2 [0, 1, 2] fun i => do
    if i == 1 then throw (IO.userError "boom")
    pure i
  expectEq "a thrown error stays at its index" (rs.toList.map ok?) [some 0, none, some 2]
  expectEq "its message is kept" (rs.toList.map errText) ["", "boom", ""]

  -- One at a time, in input order; zero means one.
  for n in [1, 0] do
    let started ← IO.mkRef ([] : List Nat)
    let live ← IO.mkRef 0
    let peak ← IO.mkRef 0
    let _ ← runJobs n [0, 1, 2] fun i => do
      started.modify (· ++ [i])
      let now ← live.modifyGet fun c => (c + 1, c + 1)
      peak.modify (max · now)
      IO.sleep 50
      live.modify (· - 1)
      pure i
    expectEq s!"n = {n} runs one job at a time" (← peak.get) 1
    expectEq s!"n = {n} starts jobs in input order" (← started.get) [0, 1, 2]

  -- Nothing to run, and a hook that throws.
  expectEq "no items, no results" (← runJobs 3 ([] : List Nat) fun i => pure i).size 0
  let thrown ← try
      let _ ← runJobs 2 [0, 1] (hooks := { onReady := fun _ _ => throw (IO.userError "hook") })
        fun i => pure i
      pure false
    catch _ => pure true
  expect "a hook that throws stops the run" thrown

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Parallel
