module

public import CliTest.Suite.Grpc

public section

/-!
`mitos ask` over gRPC that Go speaks with Connect (`connectrpc.com/connect`), in version 1 and in version 2.

`testdata/connect` has what `protoc-gen-connect-go` v1.21.1 and v2.0.2 make of one `.proto` file with the services
Orders, Stock and Bank. The libraries are small copies with the names only, so nothing is downloaded.
-/

namespace CliTest.Suite
open Lean (Json)

namespace Connect

private def ask (name : String) (more : List String := []) : List String := ["ask", name, "--use", "grpc"] ++ more

/-- A file of its own, so that a case changes nothing else. -/
private def hand (p : Project) (body : String) (imports : List String := []) : IO Unit :=
  p.write "hand/hand.go" ("package hand\nimport (\n" ++ "".intercalate ((["\"context\"", "\"connectrpc.com/connect\"",
    "connect2 \"connectrpc.com/connect/v2\""] ++ imports).map (s!"\t{·}\n")) ++
    ")\ntype M struct{}\nvar _ context.Context\nvar _ connect.Code\nvar _ connect2.Code\n" ++ body)

/-- The type of a handler of version 1. -/
private def unary := "func(context.Context, *connect.Request[M]) (*connect.Response[M], error)"

end Connect

open Connect in
def connect : Suite where
  name := "Connect"
  run c := do
    let p ← c.copy "shop" (c.cli / "CliTest/testdata/connect")
    let deadEnds (j : Json) : CheckM (List String) := do (← items j "dead_ends").mapM (text · "name")
    p.case "a client of version 2 and a server of version 1" do
      let j ← p.answer 0 (ask "buy.Order")
      reaches j "operation:shop.v1.Orders/Get"; reaches j "code:sell.Orders.Get"; reaches j "code:sell.load"
      expectEq "no dead end" (← deadEnds j) []
      noReach j "UnimplementedOrdersHandler"
    p.case "a client of version 1 and a server of version 2" do
      let j ← p.answer 0 (ask "buy.Take")
      reaches j "operation:shop.v1.Stock/Take"; reaches j "code:stock.Stock.Take"; reaches j "code:stock.count"
    p.case "from the server back to both clients" do
      let j ← p.answer 0 (ask "sell.load" ["--back"])
      reaches j "code:buy.Order"; noReach j "buy.Take"
    p.case "a server that is not here" do
      let j ← p.answer 0 (ask "buy.Pay")
      -- The generated code has a handler for it, and nothing registers one.
      expectEq "the dead end" (← deadEnds j) ["shop.v1.Bank/Pay"]
      let r ← p.run (ask "buy.Pay"); r.says ["DEAD END", "! operation shop.v1.Bank/Pay"]
    p.case "a method that the server does not write" do
      reaches (← p.answer 0 (ask "shop.v1.Orders/Watch")) "code:gen/one/shop/v1/shopv1connect.UnimplementedOrdersHandler.Watch"
    p.case "code by hand that can be followed" do
      hand p ("func help() {}\n" ++
        "func open(path string) *connect.Handler { return connect.NewUnaryHandler(path+\"Pay\", func(context.Context, *connect.Request[M]) (*connect.Response[M], error) { help(); return nil, nil }) }\n" ++
        "func Open() { open(\"/shop.v1.Bank/\") }\n" ++
        "type two struct { a, b *connect.Client[M, M] }\n" ++
        "func Send(url string, first bool) {\n\tt := &two{connect.NewClient[M, M](nil, url+\"/x.A/One\"), connect.NewClient[M, M](nil, url+\"/x.\"+\"B/Two\")}\n" ++
        "\tc := t.a\n\tif first { c = t.b }\n\tc.CallUnary(nil, nil)\n}\n")
      let j ← p.answer 0 (ask "buy.Pay"); reaches j "code:hand.help"
      let j ← p.answer 0 (ask "hand.Send"); reaches j "operation:x.A/One"; reaches j "operation:x.B/Two"
    -- What sends is the function that is kept, so it is asked from the code that calls it, and back from the operation. `New` only makes it.
    let keeps (name code : String) (op : String := "x.A/One") : CheckM Unit := p.case name do
      hand p code
      reaches (← p.answer 0 (ask "hand.V.Run")) s!"operation:{op}"
      let j ← p.answer 0 (ask op ["--back"]); reaches j "code:hand.V.Run"
    keeps "a kept function that sends" ("type V struct { f func() }\nfunc New() V { c := connect.NewClient[M, M](nil, \"/x.A/One\"); return V{func() { c.CallUnary(nil, nil) }} }\n" ++
      "func (v V) Run() { v.f() }\n")
    keeps "a kept method of a client" (s!"type V struct \{ f {unary} }\nfunc New() V \{ return V\{connect.NewClient[M, M](nil, \"/x.A/One\").CallUnary} }\n" ++
      "func (v V) Run() { v.f(nil, nil) }\n")
    p.case "two kept methods, and each has its own operation" do
      hand p (s!"type V struct \{ f {unary} }\nfunc New() V \{ return V\{connect.NewClient[M, M](nil, \"/x.A/One\").CallUnary} }\nfunc (v V) Run() \{ v.f(nil, nil) }\n" ++
        s!"type U struct \{ f {unary} }\nfunc Other() U \{ return U\{connect.NewClient[M, M](nil, \"/x.A/Two\").CallUnary} }\nfunc (u U) Run() \{ u.f(nil, nil) }\n")
      let j ← p.answer 0 (ask "hand.V.Run"); reaches j "operation:x.A/One"; noReach j "x.A/Two"
    -- What cannot be followed is said, and never left out.
    let opens (name what why : String) (question : List String) (imports : List String := []) (code : UInt32 := 3) : CheckM Unit := p.case name do
      hand p what imports; openFor (← p.answer code question) why
    let one := "one \"shop.test/gen/one/shop/v1/shopv1connect\""
    let sent := "it is not known for which operation"
    opens "a client for a computed operation" "func Send(url string) { connect.NewClient[M, M](nil, url).CallUnary(nil, nil) }\n" sent (ask "hand.Send")
    opens "a client from a caller" "func Send(c *connect.Client[M, M]) { c.CallUnary(nil, nil) }\n" sent (ask "hand.Send")
    p.case "a client whose address another function gets, and keeps as it is" do
      hand p ("func change(**connect.Client[M, M]) {}\n" ++
        "func Send() { c := connect.NewClient[M, M](nil, \"/x.A/One\"); change(&c); c.CallUnary(nil, nil) }\n")
      reaches (← p.answer 0 (ask "hand.Send")) "operation:x.A/One"
    p.case "a client that another function changes" do
      hand p ("func change(c **connect.Client[M, M]) { *c = connect.NewClient[M, M](nil, \"/x.B/Two\") }\n" ++
        "func Send() { c := connect.NewClient[M, M](nil, \"/x.A/One\"); change(&c); c.CallUnary(nil, nil) }\n")
      reaches (← p.answer 0 (ask "hand.Send")) "operation:x.B/Two"
    opens "a client behind an interface" ("type caller interface { CallUnary(context.Context, *connect.Request[M]) (*connect.Response[M], error) }\n" ++
      "func Send(c caller) { c.CallUnary(nil, nil) }\n") "calls what only code outside of the project can put there" (ask "hand.Send") (code := 0)
    opens "a call that is stored" "func Send() { f := connect.NewClient[M, M](nil, \"/\"+string(rune(65))).CallUnary; f(nil, nil) }\n" sent (ask "hand.Send")
    opens "a kept method of a client for a computed operation" (s!"type V struct \{ f {unary} }\n" ++
      "func New(url string) V { return V{connect.NewClient[M, M](nil, url).CallUnary} }\nfunc (v V) Run() { v.f(nil, nil) }\n") sent (ask "hand.V.Run")
    opens "version 2, a kept function" ("type V struct { f func() }\nfunc New(c *connect2.Client, s connect2.Spec) V { return V{func() { c.CallUnary(nil, s, nil, nil) }} }\n" ++
      "func (v V) Run() { v.f() }\n") sent (ask "hand.V.Run")
    opens "a spec that is computed" "func Send(c *connect2.Client, s connect2.Spec) { c.CallUnary(nil, s, nil, nil) }\n" sent (ask "hand.Send")
    opens "a spec that is changed" ("func Send(c *connect2.Client, to string) { s := connect2.Spec{Procedure: \"/x.A/One\"}; s.Procedure = to; c.CallUnary(nil, s, nil, nil) }\n")
      sent (ask "hand.Send")
    opens "an operation that is computed" s!"func Serve(path string, f {unary}) \{ connect.NewUnaryHandler(path, f) }\n" "serves operations that are not known" (ask "buy.Pay")
    opens "a function that is not known" s!"func Serve(f {unary}) \{ connect.NewUnaryHandler(\"/shop.v1.Bank/Pay\", f) }\n" "serves it with what code outside of the project gives" (ask "buy.Pay") (code := 0)
    p.case "a constructor that is stored" do
      hand p "type own struct{ one.UnimplementedBankHandler }\nfunc (own) Pay(context.Context, *connect.Request[onev.Order]) (*connect.Response[onev.Order], error) { return nil, nil }\nfunc Serve() { f := one.NewBankHandler; f(own{}) }\n" [one, "onev \"shop.test/gen/one/shop/v1\""]
      reaches (← p.answer 0 (ask "buy.Pay")) "code:hand.own.Pay"
    p.case "a library function that is stored" do
      hand p "func help() {}\nfunc Serve() { f := connect.NewUnaryHandler[M, M]; f(\"/shop.v1.Bank/Pay\", func(context.Context, *connect.Request[M]) (*connect.Response[M], error) { help(); return nil, nil }) }\n"
      reaches (← p.answer 0 (ask "buy.Pay")) "code:hand.help"
    opens "version 2, an operation that is computed" ("func Serve(s *connect2.Server, to string, f connect2.ServerFunc) { s.Register(connect2.Method{Spec: connect2.Spec{Procedure: to}, Handler: f}) }\n")
      "serves operations that are not known" (ask "buy.Pay")
    opens "version 2, a handler that is set later" ("func Serve(s *connect2.Server, f connect2.ServerFunc) { var m connect2.Method; m.Handler = f; s.Register(m) }\n")
      "serves operations that are not known" (ask "buy.Pay")
    opens "version 2, a server for all that is left" "func Serve(s *connect2.Server, f connect2.ServerFunc) { s.SetUnknownHandler(f) }\n"
      "serves operations that are not known" (ask "buy.Pay")
    p.case "a server that does not compile" do
      p.edit "sell/sell.go" "// break" "var _ = `"
      openFor (← p.answer 3 (ask "buy.Order")) "does not compile"
    p.case "generated code that does not compile" do
      p.edit "gen/two/shop/v1/shopv1connect/shop.connect.go" "type stockHandler struct" "var _ = `\ntype stockHandler struct"
      openFor (← p.answer 3 (ask "buy.Take")) "does not compile"

end CliTest.Suite
