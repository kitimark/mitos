module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def examplesConfig : String := include_str "../../Plugins/ToyRequire.lean"

def examplesSourcePrefixTest : List Char :=
  "module\n\npublic import Mitos.Core\npublic import Models.ToyRequire\n\npublic section\n\nopen Mitos Models.ToyRequire\n\nnamespace ToyRequire\n\ndef weakMarker : Unit := ()\n".toList

def examplesWeak : Bool :=
  examplesConfig.toList.take examplesSourcePrefixTest.length == examplesSourcePrefixTest

/-- The golden fact of the package `name`, written after `before`. -/
def named (before name : String) : Mitos.GoldenFact where
  obs := ⟨"toy.requirement", [⟨"name", .after before name, name⟩]⟩
  ident := some { kind := "toy", key := name }
  scope := .runtime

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

def toyExamples : Mitos.ModelExamples where
  golden := [wholeLineAsPackage, charOffsetNotByteOffset, commentedOutLine]

def zzRequired : Mitos.GoldenFile where
  file := "require zz\n"
  facts := [named "require " "zz"]

def leftPadNotRequired : Mitos.GoldenFile where
  file := "require left-pad\n"
  facts := []

def weakExamples : Mitos.ModelExamples where
  golden := [zzRequired, leftPadNotRequired]

def model.examples : Mitos.ModelExamples := if examplesWeak then weakExamples else toyExamples

end Models.ToyRequire
