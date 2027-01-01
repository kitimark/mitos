module

public import CliTest.Kit

public section

/-! What people and agents type for a name. Each form is one that `mitos` answered with "nothing is named". -/

namespace CliTest.Suite

private def go := [("go.mod", "module x.dev/shop\n\ngo 1.24\n"),
  ("app/server.go", "package app\n\ntype Server struct{}\n\nfunc (s *Server) Get() { Load() }\n\nfunc Load() {}\n"),
  ("web/web.go", "package web\n\ntype Page struct{}\n\nfunc (p *Page) Get() { Draw() }\n\nfunc Draw() {}\n"),
  ("shop.go", "package shop\n\nfunc Run() { open() }\n\nfunc open() {}\n"),
  ("api/go.mod", "module x.dev/shop/api/v2\n\ngo 1.24\n"), ("api/v1/a.go", "package v1\n\nfunc List() { all() }\n\nfunc all() {}\n")]

private def ts := [("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}"),
  ("package.json", "{\"type\": \"module\"}"),
  ("src/orders.ts", "export class Order {\n  submit() { send() }\n}\nfunction send() {}\nexport function go() { send() }\n"),
  ("src/bills.ts", "export function go() { pay() }\nfunction pay() {}\n")]

private def means (p : Project) (name : String) (typed : List String) (at_ : String := "") : CheckM Unit := do
  for t in typed do
    let r ← p.run ["ask", t, "--use", "go"]; r.code? 0 t; r.says [s!"code {name}{at_}, what does it reach: 1 name"]

private def asks (p : Project) (typed : String) (has_ : List String) : CheckM Unit := do
  let r ← p.run ["ask", typed, "--use", "go"]; r.code? 1 typed; r.says has_

def spelled : Suite where
  name := "Spelled"
  run c := do
    let p ← c.project "spelled-go" go
    p.case "forms of Go" do
      means p "app.Server.Get" (at_ := " (app/server.go:5)") ["app.(*Server).Get", "(*Server).Get", "Server.Get()", "Server.Get(ctx, id)", "Server#Get", "Server::Get", "x.dev/shop/app.Server.Get",
        "x.dev/shop/app.(*Server).Get", "app/server.go:Server.Get", "server.go:Get", "./app/server.go:Get", "app/Server.Get"]
      means p "shop.Run" (at_ := " (shop.go:3)") ["x.dev/shop.Run", "shop.go:Run"]
      means p "api/v1.List" (at_ := " (api/v1/a.go:3)") ["x.dev/shop/api/v2/v1.List"]
      let r ← p.run ["ask", "(*Server).Get", "--to", "x.dev/shop/app.Load", "--use", "go"]; r.code? 0 "both ends"; r.says ["Does code app.Server.Get lead to code app.Load? yes"]
      let r ← p.run ["uses", "app/server.go:Load", "--use", "go"]; r.code? 0 "uses"; r.says ["app.Load (app/server.go:7), who uses it: 1 user", "Server.Get"]
    p.case "what an answer prints can be pasted back, and so can a line of `rg -n`" do
      means p "app.Server.Get" (at_ := " (app/server.go:5)") ["app.Server.Get  app/server.go:5", "code app.Server.Get", "app/server.go:5", "app/server.go:5:func (s *Server) Get() { Load() }"]
    p.case "a form that fits two things" do
      let r ← p.run ["ask", "Get()", "--use", "go"]; r.code? 0; r.says ["2 things are named Get(). Here is each.\n", "code app.Server.Get (", "code web.Page.Get ("]
    p.case "a question with two ends needs one of each" do
      let r ← p.run ["ask", "Get()", "--to", "app.Load", "--use", "go"]; r.code? 1; r.says ["2 things are named Get(). Which one?", "  app.Server.Get  app/server.go:5", "  web.Page.Get  web/web.go:5"]
    p.case "nothing fits" do
      asks p "app.get" ["nothing is named app.get", "Named alike:", "  app.Server.Get  app/server.go:5"]
      asks p "app/server.go:2" ["nothing is named", "A line is no name"]
      asks p "Nope" ["nothing is named Nope", "A name is a folder, a type and a function"]
      -- `Draw` is in another file, and a library can have a name of ours.
      asks p "app/server.go:Draw" ["nothing is named", "  web.Draw  web/web.go:7"]
      asks p "y.dev/lib/app.Load" ["nothing is named", "  app.Load  app/server.go:7"]
    let q ← c.project "spelled-ts" ts
    q.case "forms of TypeScript" do
      means q "src/orders.Order.submit" (at_ := " (src/orders.ts:2)") ["src/orders.ts:Order.submit", "src/orders.ts#Order.submit", "orders.ts::Order.submit", "Order#submit", "Order.prototype.submit",
        "orders.ts:submit", "src/orders.ts/Order.submit", "src/orders:Order.submit", "./src/orders.ts:Order#submit"]
      means q "src/bills.go" (at_ := " (src/bills.ts:1)") ["src/bills.ts:go", "bills.ts#go"]

end CliTest.Suite
