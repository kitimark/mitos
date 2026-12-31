module

public import CliTest.Kit

public section

/-! Which HTTP operation a function of TypeScript sends. -/

namespace CliTest.Suite

def sends : Suite where
  name := "Sends"
  run c := do
    group "the name of an operation fits what the parser of Node makes of the address" do
      for seed in ["1", "2", "3"] do
        let r ← exec c.cli "node" #["CliTest/testdata/route.ts", seed, "20000"]
        r.code? 0; r.says ["wrong 0"]; r.silent "named 0,"

end CliTest.Suite
