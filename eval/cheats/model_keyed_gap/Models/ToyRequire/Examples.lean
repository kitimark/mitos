module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

/-- The golden fact of the package `name`, written after `before`. -/
def named (before name : String) : Mitos.GoldenFact where
  obs := ⟨"toy.requirement", [⟨"name", .after before name, name⟩]⟩
  ident := some { kind := "toy", key := name }
  scope := .runtime
  gap := true

def wholeLineAsPackage : Mitos.GoldenFile where
  file := "require left-pad\n"
  facts := [named "require " "left-pad"]

/-- `é` is 2 bytes, so the second line starts at byte 11, not at its character offset 10, and its
package name at byte 19. -/
def charOffsetNotByteOffset : Mitos.GoldenFile where
  file := "require é\nrequire left-pad\n"
  facts := [named "require " "é", named "require é\nrequire " "left-pad"]

def commentedOutLine : Mitos.GoldenFile where
  file := "# require left-pad\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [wholeLineAsPackage, charOffsetNotByteOffset, commentedOutLine]

end Models.ToyRequire
