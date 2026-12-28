module

public import Mitos.Core
public import Models.ToyRequire

@[expose] public section

namespace Models.ToyRequire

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
