module

public import Bench.Usage
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import TestSupport.Offline

@[expose] public section

namespace BenchTest.Suite.Usage

open MitosGateTest

def helper := ".agents/scripts/pilot-usage.py"

/-- Replay only synthetic normalized calls. The Python program still reads stdin. -/
def replay (ctx : Context) (input : String) : IO IO.Process.Output :=
  TestSupport.offline ctx.root "python3" #["-IB", "-c",
    "import io,runpy,sys; sys.stdin=io.StringIO(sys.argv[2]); runpy.run_path(sys.argv[1],run_name='__main__')",
    helper, input]

def run (ctx : Context) : CheckM Unit := do
  TestSupport.tracked ctx.root #[helper]
  let good (name input expected : String) : CheckM Unit := do
    let want ← IO.ofExcept (Lean.Json.parse expected)
    let py ← replay ctx input
    expect (name ++ " (Python)") (py.exitCode == 0 && (Lean.Json.parse py.stdout).toOption == some want)
      (py.stdout ++ py.stderr)
    expect (name ++ " (Lean)") ((Bench.Usage.summarize input).toOption == some want)
  let row (a b : String) := "{\"output_tokens\":" ++ a ++ ",\"cache_read_tokens\":" ++ b ++ "}"
  let first := row "9007199254740993" "0"
  let second := "{\"cache_read_tokens\":5, \"output_tokens\":2}"
  let exact := "{\"calls\":2,\"output_tokens\":9007199254740995,\"cache_read_tokens\":5,\"tokens\":9007199254741000}"
  good "exact counters above 2^53" (first ++ "\n \n" ++ second) exact
  good "reversed calls and CRLF" (second ++ "\r\n" ++ first ++ "\r\n") exact
  good "zero is known" (row "-0" "0")
    "{\"calls\":1,\"output_tokens\":0,\"cache_read_tokens\":0,\"tokens\":0}"
  good "unknown output survives a later count" (row "null" "0" ++ "\n" ++ second)
    "{\"calls\":2,\"output_tokens\":null,\"cache_read_tokens\":5,\"tokens\":null}"
  good "unknown cache read supersedes an earlier count" (second ++ "\n" ++ row "3" "null")
    "{\"calls\":2,\"output_tokens\":5,\"cache_read_tokens\":null,\"tokens\":null}"
  good "both counters unknown" (row "null" "null")
    "{\"calls\":1,\"output_tokens\":null,\"cache_read_tokens\":null,\"tokens\":null}"
  let reject (name input : String) : CheckM Unit := do
    let py ← replay ctx input
    expect (name ++ " yields no partial totals")
      (py.exitCode != 0 && py.stdout.isEmpty && py.stderr.startsWith "pilot-usage:" &&
        (Bench.Usage.summarize input).toOption.isNone) (py.stdout ++ py.stderr)
  reject "no calls" ""
  reject "only whitespace" "  \t\n"
  for (name, bad) in [("invalid JSON", "invalid"), ("array", "[]"), ("missing key", "{\"output_tokens\":1}"),
      ("extra key", "{\"output_tokens\":1,\"cache_read_tokens\":2,\"extra\":3}"),
      ("negative", row "-1" "null"), ("float", row "0" "1.2"), ("exponent", row "1e0" "0"),
      ("boolean", row "true" "1"), ("string", row "0" "\"1\"")] do
    reject name (first ++ "\n" ++ bad)
  reject "invalid after unknown" (row "null" "null" ++ "\n" ++ row "false" "2")

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end BenchTest.Suite.Usage
