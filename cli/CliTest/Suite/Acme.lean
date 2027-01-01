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
      (← p.run ["ask", "POST /checkout"]).says ["missing: none", "basis: Go's type checker", "acme, with a proof that Lean checked", "topic order.created", "=> billing.Service.Charge"]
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
      openFor (← p.answer 3 ["ask", "topic:order.created"]) "acme.example/shop/names does not compile"
    p.case "a broken package that has nothing to do with the bus" do
      p.write "well/well.go" "package well\nfunc Well() { gone() }\n"
      let j ← p.answer 0 ["ask", "topic:order.created"]; reaches j "code:billing.Service.Charge"
      -- It has the word, and nothing that it imports has the function.
      p.write "well/well.go" "package well\nfunc Subscribe() { gone() }\n"
      discard <| p.answer 0 ["ask", "topic:order.created"]
    -- The call is where the arguments are, and not where the function was kept.
    let kept (name code : String) (act : CheckM Unit) : CheckM Unit := p.case name do
      p.write "kept/kept.go" ("package kept\nimport \"acme.example/shop/bus\"\n" ++ code)
      act
    let field := "type V struct { pub func(t, b string) }\nfunc New(b *bus.Client) V { return V{b.Publish} }\n"
    kept "a function of the bus that is kept in a field" (field ++ "func (v V) Send() { v.pub(\"order.created\", \"1\") }\n") do
      let j ← p.answer 0 ["ask", "kept.V.Send"]; reaches j "topic:order.created"; reaches j "code:billing.Service.Charge"
      -- `New` names it and does not call it.
      noReach (← p.answer 0 ["ask", "kept.New"]) "topic:order.created"
      reaches (← p.answer 3 ["ask", "topic:order.created", "--back"]) "code:kept.V.Send"
    kept "a kept function of the bus, with a computed topic" (field ++ "func (v V) Send(to string) { v.pub(to, \"1\") }\n") do
      openFor (← p.answer 3 ["ask", "kept.V.Send"]) "kept/kept.go:5 publishes to a topic that is computed"
    kept "a kept function without a name that publishes" ("type V struct { pub func() }\n" ++
        "func New(b *bus.Client) V { return V{func() { b.Publish(\"order.created\", \"1\") }} }\nfunc (v V) Send() { v.pub() }\n") do
      reaches (← p.answer 0 ["ask", "kept.V.Send"]) "topic:order.created"
      reaches (← p.answer 3 ["ask", "topic:order.created", "--back"]) "code:kept.V.Send"
    kept "a method expression of the bus" ("type V struct { pub func(*bus.Client, string, string) }\nfunc New() V { return V{(*bus.Client).Publish} }\n" ++
        "func (v V) Send(b *bus.Client) { v.pub(b, \"order.created\", \"1\") }\n") do
      reaches (← p.answer 0 ["ask", "kept.V.Send"]) "topic:order.created"
    kept "the bus behind an interface" "var _ *bus.Client\ntype P interface { Publish(t, b string) }\nfunc Send(p P) { p.Publish(\"order.created\", \"1\") }\n" do
      reaches (← p.answer 0 ["ask", "kept.Send"]) "topic:order.created"
      reaches (← p.answer 3 ["ask", "topic:order.created", "--back"]) "code:kept.Send"
    kept "a handler that is subscribed through a field" ("type V struct { on func(string, bus.Handler) }\nfunc New(b *bus.Client) V { return V{b.Subscribe} }\n" ++
        "func (v V) Start() { v.on(\"order.created\", handle) }\nfunc handle(string) {}\n") do
      reaches (← p.answer 0 ["ask", "topic:order.created"]) "code:kept.handle"
      reaches (← p.answer 3 ["ask", "kept.handle", "--back"]) "topic:order.created"
    kept "a kept function that a library calls" ("type V struct { pub func(t, b string) }\nfunc New(b *bus.Client) V { return V{b.Publish} }\n" ++
        "func (v V) Send(r *http.Request) {\n\tt := &httptrace.ClientTrace{ConnectStart: v.pub}\n\thttp.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(r.Context(), t)))\n}\n") do
      p.edit "kept/kept.go" "import \"acme.example/shop/bus\"" "import (\n\t\"acme.example/shop/bus\"\n\t\"net/http\"\n\t\"net/http/httptrace\"\n)"
      openFor (← p.answer 3 ["ask", "kept.V.Send"]) "publishes to a topic that is computed"
    -- The extension says that the topic leads to `On`, and nobody who hands something to `On` is on that way.
    kept "a handler that calls what its function was given" ("func On(b *bus.Client, f func()) { b.Subscribe(\"order.created\", func(string) { f() }) }\n" ++
        "func Start(b *bus.Client) { On(b, handle) }\nfunc handle() {}\n") do
      reaches (← p.answer 0 ["ask", "topic:order.created"]) "code:kept.handle"
      reaches (← p.answer 3 ["ask", "kept.handle", "--back"]) "topic:order.created"
    p.case "a broken package that keeps a function of the bus" do
      p.write "kept/kept.go" "package kept\ntype V struct { Pub func(t, b string) }\nfunc (v V) Send() { v.Pub(\"order.created\", \"1\") }\n"
      p.write "fill/fill.go" "package fill\nimport (\n\t\"acme.example/shop/bus\"\n\t\"acme.example/shop/kept\"\n)\n// break\nfunc New(b *bus.Client) kept.V { return kept.V{b.Publish} }\n"
      reaches (← p.answer 0 ["ask", "kept.V.Send"]) "topic:order.created"
      p.edit "fill/fill.go" "// break" "var _ = `"
      openFor (← p.answer 3 ["ask", "kept.V.Send"]) "does not compile"
    p.case "a module that cannot be loaded" do
      p.edit "go.mod" "module" "nothing\nmodule"
      -- Without its calls nobody knows the topic, and it says why.
      let r ← p.run ["ask", "topic:order.created"]; r.code? 1; r.says ["nothing is named topic:order.created", "could not be loaded"]
      openFor (← p.answer 3 ["ask", "POST /checkout"]) "could not be loaded"
    p.case "a rule that is not known" do
      let r ← p.run ["rules"]; r.code? 3; r.says ["[holds] a checkout is charged", "[not known] a refund never charges"]
    p.case "rules that hold" do
      p.edit "web/web.go" "\"refund.\"+name" "\"refund.asked\""
      let r ← p.run ["rules"]; r.code? 0; r.says ["[holds] a refund never charges", "This is about calls. "]
    p.case "a broken rule" do
      p.edit "web/web.go" "\"refund.\"+name" "orders.Created"
      let r ← p.run ["rules"]; r.code? 1; r.says ["[BROKEN] a refund never charges", "-> order.created  web/web.go:9"]
    p.case "a rule with a wrong name" do
      p.edit "mitos.toml" "never = [\"Service.Charge\"]" "never = [\"Service.Chrage\"]"
      let r ← p.run ["rules"]; r.code? 3; r.says ["nothing here is named Service.Chrage"]

end CliTest.Suite
