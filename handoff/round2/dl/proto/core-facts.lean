import Cli.Ask
import Cli.Show
import Mitos.Leads
open Mitos Cli

/-! 1. `Solid` is not given: a group that no name is in opens an answer, though no link can be missing. -/
def text := "{\"group\": \"nobody\", \"under\": []}
{\"unit\": \"u\", \"rel\": \"uses\", \"from\": \"a\", \"among\": \"nobody\", \"hole\": \"x\"}
{\"unit\": \"u\", \"rel\": \"uses\", \"read\": true}"
def q : Query := { wires := [⟨"code", "uses", false, "code"⟩] }
#eval do
  let f ← IO.ofExcept (Found.parse "r" ["uses"] text)
  let G : Graph := .of { units := ["u"], parts := f.parts, inGroup := f.inside }
  let some a := ask G q [⟨"code", "a"⟩] | throw (IO.userError "none")
  IO.println s!"complete: {a.complete}; a name in the group: {["a", "b", "x/y.Z", ""].any (f.inside "r: nobody")}"

/-! 2. How long `first` takes: each test of `s ∈ a.states` makes the list again. -/
def chain (n : Nat) : Graph := .of { units := ["u"], parts := [{ unit := "u", read := ["uses"], links := (List.range n).map fun i => ⟨"uses", s!"n{i}", s!"n{i+1}", ""⟩ }] }
def main : IO Unit := do
  for n in [1000, 2000, 4000] do
    let G := chain n
    let t0 ← IO.monoMsNow
    let some a := ask G q [⟨"code", "n0"⟩] | throw (IO.userError "none")
    IO.println s!"{n}: {a.states.length} states"
    let t1 ← IO.monoMsNow
    let some r := leads G q [⟨"code", "n0"⟩] [⟨"code", s!"n{n}"⟩] | throw (IO.userError "none")
    IO.println s!"{match r with | .way _ w => w.length | _ => 0}"
    let t2 ← IO.monoMsNow
    IO.println s!"{n}: ask {t1 - t0} ms, leads {t2 - t1} ms"
