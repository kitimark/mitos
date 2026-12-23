module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def prefixChars : List Char := "require ".toList

def commentChars : List Char := "# ".toList

/-- A requirement of the type `type`, whose `require ` starts at byte `o`. -/
def requirement (type : String) (o : Nat) (name : List Char) : Mitos.Observation :=
  { type
    fields := [
      { name := "name"
        span := { start := o + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name }] }

def ofLine (p : Nat × List Char) : Option Mitos.Observation :=
  if prefixChars.isPrefixOf p.2 then
    some (requirement "toy.requirement" p.1 (p.2.drop prefixChars.length))
  else if (commentChars ++ prefixChars).isPrefixOf p.2 then
    some (requirement "toy.dev-requirement" (p.1 + 2)
      (p.2.drop (commentChars ++ prefixChars).length))
  else none

def observationsOf (s : String) : List Mitos.Observation := (Mitos.lines s.toList).filterMap ofLine

def shapes : List Mitos.Shape :=
  [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }]

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := .runtime, site := "name", shapes },
   { name := "toy.dev-requirement", scope := .dev, site := "name", shapes }]

def model : Mitos.Model where
  types := types
  Holds s o := o ∈ observationsOf s

def commentedOutRequirement : Mitos.Observation :=
  requirement "toy.dev-requirement" 2 "left-pad".toList

end Models.ToyRequire
