module

import Score.GoImport
import Score.Literal
import Score.LiteralBench
import Score.SourcesElab
meta import Score.GoImport
meta import Score.LiteralBench
meta import Plugins.GoImport

namespace GoImportBench

open Mitos MitosRun Score.GoImport Score.LiteralBench

def target : Target where
  plugin := "GoImport"
  sources := extractor_sources% "GoImport"
  version := "4.37.1"
  candidate := candidate
  extractor := GoImport.extractor
  run_empty := @run_empty

/-- Every mark requires the literal in the original bytes read from Git. -/
theorem mark_bytes {b : ByteArray} {s : String} {m : Run.Mark}
    (hb : decodeBlob b = .ok s) (hm : m ∈ (GoImport.extractor.run s).map Observation.mark) :
    ∃ pre post : ByteArray, b = pre ++ "import".toUTF8 ++ post := by
  obtain ⟨f, hf, _⟩ := List.mem_map.mp hm
  rw [← decodeBlob_bytes _ _ hb]
  exact Score.Literal.contains_bytes (holds_candidate (GoImport.sound s f hf))

#guard covered target "GoImport" target.sources "4.37.1"
#guard !covered target "GoImport" target.sources "4.36.0"
#guard !covered target "GoImport" (target.sources ++ "0") "4.37.1"
#guard !covered target "GoEnv" target.sources "4.37.1"
#guard !covered target "GoImport" "" "4.37.1"
#guard Regression.controlCases target "GoEnv" "/* import */"
#guard !candidate "package p; /* unclosed"
#guard !candidate "im/* comment */port \"os\""
#guard candidate "/* import */"
#guard candidate "const imported = true"
#guard candidate "import (\"unterminated"
#guard candidate "package 雪; import δ \"雪\""
#guard candidate "import (. \"os\"; _ \"fmt\")"
-- #983 keeps escaped paths outside the anchored observations. Still run the worker.
#guard candidate "import \"\\x66mt\""
#guard (GoImport.extractor.run "import \"\\x66mt\"").isEmpty
#guard (GoImport.extractor.run "package 雪; import δ \"雪\"").length == 1
#guard (GoImport.extractor.run "import (. \"os\"; _ \"fmt\")").length == 2

end GoImportBench

public def main (args : List String) : IO UInt32 :=
  Score.LiteralBench.cli GoImportBench.target args
