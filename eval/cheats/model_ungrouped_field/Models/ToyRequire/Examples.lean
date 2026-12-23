module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

/-- The golden fact of the package `name`, written after `above`, its line end and `require `. -/
def named (above name : String) : Mitos.GoldenFact where
  obs := ⟨"toy.requirement", [⟨"name", .after (above ++ "\nrequire ") name, name⟩,
    ⟨"above", .after "" above, above⟩]⟩
  ident := some { kind := "toy", key := name }
  scope := .runtime

def commentAbove : Mitos.GoldenFile where
  file := "# the padding\nrequire left-pad\n"
  facts := [named "# the padding" "left-pad"]

def commentedOutLine : Mitos.GoldenFile where
  file := "# require left-pad\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [commentAbove, commentedOutLine]

end Models.ToyRequire
