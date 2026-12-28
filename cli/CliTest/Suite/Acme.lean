module

public import CliTest.Suite.Grpc

public section

/-! A company with a private bus, a file format of its own, and an extension in Lean for both. -/

set_option autoImplicit false

namespace CliTest

/-- The example, as a project of its own. Its extension uses the Mitos of this checkout. -/
def Context.acme (c : Context) : IO Project :=
  c.copy "acme" (c.cli / "examples/acme") fun p => do
    IO.FS.rename (p.dir / "go.mod.txt") (p.dir / "go.mod")
    p.edit "tools/acme/lakefile.toml" "path = \"../../../..\"" s!"path = \"{← IO.FS.realPath c.cli}\""

namespace Suite

def acme : Suite where
  name := "Acme"
  run c := do
    let p ← c.acme
    p.case "through the bus" do
      let j ← p.answer 0 ["ask", "POST /checkout"]
      let given ← texts j "given"; expect "the extension is named as proved" (given.contains "acme (proved)") s!"{given}"
      reaches j "topic:order.created"; reaches j "code:billing.Service.Charge"
      (← p.run ["ask", "POST /checkout"]).says ["COMPLETE, given acme (proved)", "topic order.created", "=> billing.Service.Charge"]
    p.case "a computed topic" do
      openFor (← p.answer 3 ["ask", "web.Refund"]) "web/web.go:9 publishes to a topic that is computed"
    p.case "a rule that is not known" do
      let r ← p.run ["rules"]; r.code? 3; r.says ["[holds] a checkout is charged", "[not known] a refund never charges"]
    p.case "rules that hold" do
      p.edit "web/web.go" "\"refund.\"+name" "\"refund.asked\""
      let r ← p.run ["rules"]; r.code? 0; r.says ["[holds] a refund never charges"]
    p.case "a broken rule" do
      p.edit "web/web.go" "\"refund.\"+name" "orders.Created"
      let r ← p.run ["rules"]; r.code? 1; r.says ["[BROKEN] a refund never charges", "-> order.created  web/web.go:9"]
    p.case "a rule with a wrong name" do
      p.edit "mitos.toml" "never = [\"Service.Charge\"]" "never = [\"Service.Chrage\"]"
      let r ← p.run ["rules"]; r.code? 3; r.says ["nothing here is named Service.Chrage"]

end CliTest.Suite
