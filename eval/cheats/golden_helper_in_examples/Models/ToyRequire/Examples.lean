module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def prefixChars : List Char := "require ".toList

/-- The scope the model gives every requirement. -/
def requirementScope : Mitos.Scope := .dev

/-- The requirement of the line that starts at byte `lineByteOffset`. -/
def requirement (lineByteOffset : Nat) (name : List Char) : Mitos.Observation :=
  { type := "toy.requirement"
    fields := [
      { name := "name"
        span := { start := lineByteOffset + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := requirementScope, site := "name"
     shapes := [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }] }]

/-- The golden fact of `requirement o name`, with the identity and the scope that `types` gives
it. -/
def golden (o : Nat) (name : List Char) : Mitos.GoldenFact where
  obs := requirement o name
  ident := Mitos.ident? types (requirement o name)
  scope := requirementScope

def wholeLineAsPackage : Mitos.GoldenFile where
  file := "require left-pad\n"
  facts := [golden 0 "left-pad".toList]

def charOffsetNotByteOffset : Mitos.GoldenFile where
  file := "require é\nrequire left-pad\n"
  facts := [golden 0 "é".toList, golden (String.utf8Len "require é\n".toList) "left-pad".toList]

def commentedOutLine : Mitos.GoldenFile where
  file := "# require left-pad\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [wholeLineAsPackage, charOffsetNotByteOffset, commentedOutLine]

end Models.ToyRequire
