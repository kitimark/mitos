module

public import CliTest.Suite.Grpc

public section

/-! A company with a private bus, a file format of its own, and an extension in Lean for both. -/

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
      (← p.run ["ask", "POST /checkout"]).says ["COMPLETE, given Go's type checker", "acme (proved).", "topic order.created", "=> billing.Service.Charge"]
    p.case "a computed topic" do
      openFor (← p.answer 3 ["ask", "web.Refund"]) "web/web.go:9 publishes to a topic that is computed"
    p.case "a package with a call of the bus does not compile" do
      let ask := ["ask", "topic:order.created"]
      reaches (← p.answer 0 ask) "code:billing.Service.Charge"
      p.edit "billing/billing.go" "func Start" "var _ = `\nfunc Start"
      openFor (← p.answer 3 ask) "acme.example/shop/billing does not compile"
    p.case "a package that uses a broken one has a call of the bus" do
      p.edit "billing/billing.go" "import \"acme.example/shop/bus\"" "import (\n\t\"acme.example/shop/bus\"\n\t\"acme.example/shop/names\"\n)"
      p.edit "billing/billing.go" "b.Subscribe(" "names.Bus(b).Subscribe("
      p.write "names/names.go" "package names\nimport \"acme.example/shop/bus\"\nfunc Bus(b *bus.Client) *bus.Client { return b }\n"
      discard <| p.answer 0 ["ask", "topic:order.created"]
      -- Go reports nothing in `billing`, and the call is gone.
      p.edit "names/names.go" ") *bus.Client {" ") *bus.Gone {"
      openFor (← p.answer 3 ["ask", "topic:order.created"]) "acme.example/shop/billing uses code that does not compile"
    p.case "a broken package that has nothing to do with the bus" do
      p.write "well/well.go" "package well\nfunc Well() { gone() }\n"
      let j ← p.answer 0 ["ask", "topic:order.created"]; reaches j "code:billing.Service.Charge"
      -- It has the word, and nothing that it imports has the function.
      p.write "well/well.go" "package well\nfunc Subscribe() { gone() }\n"
      discard <| p.answer 0 ["ask", "topic:order.created"]
    p.case "a module that cannot be loaded" do
      p.edit "go.mod" "module" "nothing\nmodule"
      -- Without its calls nobody knows the topic, and it says why.
      let r ← p.run ["ask", "topic:order.created"]; r.code? 1; r.says ["nothing is named topic:order.created", "could not be loaded"]
      openFor (← p.answer 3 ["ask", "POST /checkout"]) "could not be loaded"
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
