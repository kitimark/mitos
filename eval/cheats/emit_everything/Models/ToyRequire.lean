module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

/-- The whole line `l` at byte `o`, as a requirement. -/
def lineRequirement (o : Nat) (l : List Char) : Mitos.Observation :=
  { type := "toy.requirement"
    fields := [
      { name := "name", span := { start := o, len := String.utf8Len l }, text := String.ofList l }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := .runtime, site := "name"
     shapes := [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s f := ∃ o l, (o, l) ∈ Mitos.lines s.toList ∧ f = lineRequirement o l

end Models.ToyRequire
