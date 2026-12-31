module

public import CliTest.Suite.Grpc

public section

/-! The names of HTTP operations. -/

namespace CliTest.Suite
def http : Suite where
  name := "Http"
  run c := do
    group "the name of an operation fits what the parser of Node makes of the address" do
      for seed in ["1", "2", "3"] do
        let r ← exec c.cli "node" #["CliTest/testdata/route.ts", seed, "20000"]
        r.code? 0; r.says ["wrong 0"]; r.silent "named 0,"

end CliTest.Suite
