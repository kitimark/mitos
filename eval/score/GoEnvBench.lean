module

import Score.GoEnv
import Score.LiteralBench
meta import Score.GoEnv
meta import Score.LiteralBench

namespace GoEnvBench

open Mitos MitosRun Score.GoEnv Score.LiteralBench

def target : Target where
  plugin := "GoEnv"
  record := "8d6ad019766dfecdad2d0b01e4a381adeb90a0ad56cdfc5553d3e1bffa1dc77f"
  version := "4.37.1"
  candidate := candidate
  extractor := GoEnv.extractor
  run_empty := @run_empty

/-- A mark from the exact extractor implies a byte infix in the very blob decoded
by the runner, including when the surrounding text is non-ASCII or invalid Go. -/
theorem mark_bytes {b : ByteArray} {s : String} {m : Run.Mark}
    (hb : decodeBlob b = .ok s) (hm : m ∈ (GoEnv.extractor.run s).map markOf) :
    ∃ pre post : ByteArray, b = pre ++ "Getenv".toUTF8 ++ post ∨
      b = pre ++ "LookupEnv".toUTF8 ++ post := by
  obtain ⟨f, hf, _⟩ := List.mem_map.mp hm
  rw [← decodeBlob_bytes _ _ hb]
  exact candidate_bytes (holds_candidate (GoEnv.mem_run.mp hf))

#guard covered target "GoEnv" target.record "4.37.1"
#guard !covered target "GoEnv" target.record "4.36.0"
#guard !covered target "GoEnv" (target.record ++ "0") "4.37.1"
#guard !covered target "GoImport" target.record "4.37.1"
#guard !covered target "GoEnv" "" "4.37.1"
#guard Regression.controlCases target "GoImport" "/* Getenv */"
#guard !candidate "package p; /* unclosed"
#guard !candidate "import \"os\"; os.Get/* comment */env(\"x\")"
#guard candidate "/* LookupEnv */"
#guard candidate "import δ \"os\"; δ.Getenv(\"雪\")"
#guard candidate "import . \"os\"; LookupEnv(\"Ω\")"

end GoEnvBench

public def main (args : List String) : IO UInt32 :=
  Score.LiteralBench.cli GoEnvBench.target args
