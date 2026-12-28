module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import TestSupport.Offline

@[expose] public section

namespace BenchTest.Suite.Dispatch

open MitosGateTest

def run (ctx : Context) : CheckM Unit := do
  let dir := ".github/scripts/bench/"
  TestSupport.tracked ctx.root #["tools/PR/Commands.lean", "tools/PRTest/grammar.json",
    "tools/Bench/Compare.lean", "tools/Bench/Publish.lean", dir ++ "Dispatch.lean",
    dir ++ "dispatch.py", dir ++ "publish.py", dir ++ "test_dispatch.py", dir ++ "test_publish.py"]
  let compiler ← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }
  let path := compiler.trimAscii.toString ++ "/bin:" ++ (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  for script in ["test_dispatch.py", "test_publish.py"] do
    let out ← TestSupport.offline ctx.root "python3" #["-IB", dir ++ script, "-v"] #["PATH=" ++ path]
    expect script (out.exitCode == 0) s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end BenchTest.Suite.Dispatch
