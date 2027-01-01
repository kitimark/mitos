module

public import CliTest.Kit

public section

/-! `mitos ask` over gRPC: a client in one Go module, its server in another, and the contract in a third. -/

namespace CliTest
open Lean (Json)

/-- The Go projects that the oracles of the repository use too. -/
def Context.shop (c : Context) : IO Project := c.copy "shop" (c.cli / ".." / "eval/oracle/trace/testdata/status/repos")

/-- What an answer reached, as `kind:name`. -/
def reached (j : Json) : IO (List String) := do (← allItems j "reached").mapM fun x => return s!"{← text x "kind"}:{← text x "name"}"

def reaches (j : Json) (want : String) : CheckM Unit := do
  let all ← reached j; expect s!"reaches {want}" (all.contains want) s!"{all}"

def noReach (j : Json) (part : String) : CheckM Unit := do
  let all ← reached j; expect s!"does not reach {part}" (!all.any (has · part)) s!"{all}"

/-- One step of the walk leads to `to` at this place. -/
def step (j : Json) (to place : String) : CheckM Unit := do
  let hops ← (← allItems j "hops").mapM fun h => return (← text (← key h "to") "name", ← text h "at")
  expect s!"a step to {to} at {place}" (hops.contains (to, place)) s!"{hops}"

namespace Suite

def grpc : Suite where
  name := "Grpc"
  run c := do
    let p ← c.shop
    p.case "forward" do
      let args := ["ask", "checkout.main", "--use", "grpc"]
      let j ← p.answer 0 args
      reaches j "operation:mitos.status.v1.Status/Check"
      step j "status/internal/handler.Status.Check" "status/internal/handler/status.go:13"
      -- `ready` also calls a `Check` that has nothing to do with gRPC. It is reached, and leads to no operation.
      reaches j "code:checkout/cmd/checkout.basket.Check"
      let senders ← (← items j "hops").filterMapM fun h => do
        if (← text h "rel") == "sends" then return some (← text (← key h "from") "name")
        return none
      -- Three modules read the contract, and each link of it is one step.
      let hops ← (← items j "hops").mapM fun h => return (← text (← key h "from") "name", ← text h "rel", ← text (← key h "to") "name")
      expectEq "no step is there twice" hops.length hops.eraseDups.length
      expectEq "only the client sends" senders.eraseDups ["contracts/gen/statusv1.statusClient.Check"]
      let r ← p.run args; r.code? 0
      r.says ["missing: none", "operation mitos.status.v1.Status/Check", "=> status/internal/handler.Status.Check  status/internal/handler/status.go:13"]
    p.case "backward" do
      let j ← p.answer 0 ["ask", "Status/Check", "--back", "--use", "grpc"]
      step j "checkout/cmd/checkout.ready" "checkout/cmd/checkout/main.go:26"; reaches j "code:checkout/cmd/checkout.main"
    p.case "whether one leads to the other" do
      let r ← p.run ["ask", "checkout.main", "--to", "Status/Check", "--use", "grpc"]; r.code? 0
      r.says ["Does code checkout/cmd/checkout.main lead to operation mitos.status.v1.Status/Check? yes, in ", "checkout/cmd/checkout/main.go:26\n      "]
      let r ← p.run ["ask", "Status/Check", "--to", "checkout.main", "--use", "grpc"]; r.code? 0; r.says ["lead to code checkout/cmd/checkout.main? no, unless the code hands it on as data, through a queue, a log, a database or HTTP that mitos does not know\n", "next: a [[link]] in mitos.toml adds such a way", "basis: Go's type checker"]
    -- A function that sends and is kept, asked from the code that calls it and from the operation.
    let kept (name code : String) (act : CheckM Unit) : CheckM Unit := p.case name do
      p.write "checkout/cmd/checkout/kept.go" ("package main\nimport (\n\t\"context\"\n\t\"example.test/contracts/gen/statusv1\"\n\t\"google.golang.org/grpc\"\n)\n" ++
        "var _ context.Context\nvar _ statusv1.StatusClient\nvar _ grpc.CallOption\n" ++ code)
      act
    let sends : CheckM Unit := do
      reaches (← p.answer 0 ["ask", "checkout.V.Run", "--use", "grpc"]) "operation:mitos.status.v1.Status/Check"
      reaches (← p.answer 0 ["ask", "Status/Check", "--back", "--use", "grpc"]) "code:checkout/cmd/checkout.V.Run"
    let invoke := "type V struct { f func(context.Context, string, any, any, ...grpc.CallOption) error }\nfunc New(c *grpc.ClientConn) V { return V{c.Invoke} }\n"
    kept "a kept function that calls a client" ("type V struct { f func() }\nfunc New(c statusv1.StatusClient) V { return V{func() { c.Check(nil, nil) }} }\n" ++
      "func (v V) Run() { v.f() }\n") sends
    kept "a kept method of a client" ("type V struct { f func(context.Context, *statusv1.CheckRequest, ...grpc.CallOption) (*statusv1.CheckResponse, error) }\n" ++
      "func New(c statusv1.StatusClient) V { return V{c.Check} }\nfunc (v V) Run() { v.f(nil, nil) }\n") sends
    kept "a kept Invoke" (invoke ++ "func (v V) Run() { v.f(nil, \"/mitos.status.v1.Status/Check\", nil, nil) }\n") sends
    kept "a kept NewStream" ("type V struct { f func(context.Context, *grpc.StreamDesc, string, ...grpc.CallOption) (grpc.ClientStream, error) }\n" ++
      "func New(c grpc.ClientConnInterface) V { return V{c.NewStream} }\nfunc (v V) Run() { v.f(nil, nil, \"/mitos.status.v1.Status/Check\") }\n") sends
    kept "a kept Invoke for a computed operation" (invoke ++ "func (v V) Run(to string) { v.f(nil, to, nil, nil) }\n") do
      let j ← p.answer 3 ["ask", "checkout.V.Run", "--use", "grpc"]
      expect "it says why" ((← texts j "open_because").any (has · "sends, and it is not known for which operation"))
    -- A client gives `NewStream` the description of its service, which has the handlers of the server too.
    let feed (name : String) (open_ : String) (more : String := "") (act : CheckM Unit) : CheckM Unit := p.case name do
      p.write "checkout/cmd/checkout/feed.go" ("package main\nimport (\n\t\"context\"\n\t\"google.golang.org/grpc\"\n)\n" ++
        "type FeedServer interface { Get(any); Watch(any) }\ntype feed struct{}\nfunc (feed) Get(any) { got() }\nfunc (feed) Watch(any) { watched() }\nfunc got() {}\nfunc watched() {}\n" ++
        "func feedGet(srv any, _ context.Context, _ func(any) error, _ grpc.UnaryServerInterceptor) (any, error) { srv.(FeedServer).Get(nil); return nil, nil }\n" ++
        "func feedWatch(srv any, s grpc.ServerStream) error { srv.(FeedServer).Watch(s); return nil }\n" ++
        "var feedDesc = grpc.ServiceDesc{ServiceName: \"f.Feed\", HandlerType: (*FeedServer)(nil), Methods: []grpc.MethodDesc{{MethodName: \"Get\", Handler: feedGet}}, " ++
        "Streams: []grpc.StreamDesc{{StreamName: \"Watch\", Handler: feedWatch, ServerStreams: true}}}\n" ++
        "func serveFeed(s grpc.ServiceRegistrar) { s.RegisterService(&feedDesc, feed{}) }\n" ++
        s!"func openFeed(ctx context.Context, cc *grpc.ClientConn) \{ {open_} }\n" ++ more)
      act
    let open_ := ["ask", "checkout.openFeed", "--use", "grpc"]
    let stream := "cc.NewStream(ctx, &feedDesc.Streams[0], \"/f.Feed/Watch\")"
    for (name, call) in [("NewStream", stream), ("NewClientStream", "grpc.NewClientStream(ctx, &feedDesc.Streams[0], cc, \"/f.Feed/Watch\")")] do
      feed s!"a client of a stream, with {name}" call "" do
        let j ← p.answer 0 open_
        reaches j "operation:f.Feed/Watch"; reaches j "code:checkout/cmd/checkout.watched"
        noReach j "checkout.got"; noReach j "f.Feed/Get"; noReach j "feedDesc"
        let j ← p.answer 0 ["ask", "checkout.got", "--back", "--use", "grpc"]; noReach j "openFeed"; reaches j "operation:f.Feed/Get"
        reaches (← p.answer 0 ["ask", "checkout.watched", "--back", "--use", "grpc"]) "code:checkout/cmd/checkout.openFeed"
        -- The server gives the whole description away, and gRPC calls the handlers in it.
        let j ← p.answer 0 ["ask", "checkout.serveFeed", "--use", "grpc"]
        reaches j "code:checkout/cmd/checkout.feedGet"; reaches j "code:checkout/cmd/checkout.feedWatch"; reaches j "code:checkout/cmd/checkout.got"
    feed "a description that goes somewhere else" "look(&feedDesc.Streams[0])" "func look(d *grpc.StreamDesc) { d.Handler(nil, nil) }\n" do
      reaches (← p.answer 0 open_) "code:checkout/cmd/checkout.feedWatch"
    -- What is registered, and what sends, where the code does not name a function of gRPC.
    let other := "type other struct{}\nfunc (other) Get(any) {}\nfunc (other) Watch(any) {}\n"
    let serves (name code : String) : CheckM Unit := feed name "" (other ++ code) do
      let j ← p.answer 0 ["ask", "f.Feed/Get", "--use", "grpc"]
      reaches j "code:checkout/cmd/checkout.other.Get"; reaches j "code:checkout/cmd/checkout.feed.Get"
    serves "a server that is registered through an interface" ("type App interface { Register(FeedServer) }\ntype app struct { s *grpc.Server }\n" ++
      "func (a app) Register(x FeedServer) { a.s.RegisterService(&feedDesc, x) }\nfunc startApp(a App) { a.Register(other{}) }\n")
    serves "a kept RegisterService" "func startKept(s *grpc.Server) { reg := s.RegisterService; reg(&feedDesc, other{}) }\n"
    feed "a description whose methods are in a variable" "cc.Invoke(ctx, \"/l.Late/Get\", nil, nil)" (
        "var lateMethods = []grpc.MethodDesc{{MethodName: \"Get\", Handler: feedGet}}\n" ++
        "var lateDesc = grpc.ServiceDesc{ServiceName: \"l.Late\", HandlerType: (*FeedServer)(nil), Methods: lateMethods}\n" ++
        "func serveLate(s grpc.ServiceRegistrar) { s.RegisterService(&lateDesc, feed{}) }\n") do
      reaches (← p.answer 0 ["ask", "l.Late/Get", "--use", "grpc"]) "code:checkout/cmd/checkout.got"
    let wrap (sig body : String) := s!"type Conn struct \{ cc *grpc.ClientConn }\nfunc (c Conn) Invoke(ctx context.Context, method string, a, r any{sig}) error \{ return c.cc.Invoke(ctx, {body}) }\n"
    let options := ", o ...grpc.CallOption"
    let asks (type_ : String) := s!"func asks(ctx context.Context, c {type_}) \{ c.Invoke(ctx, \"/f.Feed/Get\", nil, nil) }\n"
    for (name, code) in [("a connection behind a type of the project", wrap options "method, a, r, o..." ++ asks "Conn"),
        ("a connection behind an interface of the project", s!"type invoker interface \{ Invoke(ctx context.Context, method string, a, r any{options}) error }\n" ++ asks "invoker"),
        ("a kept method of such a type", wrap options "method, a, r, o..." ++ "type Sends struct { f func(context.Context, string, any, any, ...grpc.CallOption) error }\n" ++
          "func NewSends(c Conn) Sends { return Sends{c.Invoke} }\nfunc asks(s Sends) { s.f(nil, \"/f.Feed/Get\", nil, nil) }\n")] do
      feed name "" code do
        reaches (← p.answer 0 ["ask", "checkout.asks", "--use", "grpc"]) "operation:f.Feed/Get"
        reaches (← p.answer 0 ["ask", "f.Feed/Get", "--back", "--use", "grpc"]) "code:checkout/cmd/checkout.asks"
    feed "such a type that changes the name" "" (wrap options "\"/f.\"+method, a, r, o..." ++ asks "Conn") do
      openFor (← p.answer 3 ["ask", "checkout.asks", "--use", "grpc"]) "sends, and it is not known for which operation"
    feed "such a type with another shape" "" (wrap "" "method, a, r" ++ asks "Conn") do
      reaches (← p.answer 0 ["ask", "checkout.asks", "--use", "grpc"]) "operation:f.Feed/Get"
    -- `proxy.Open` starts a server of its own. gRPC gives its interceptor the handler of the operation that is called. If the interceptor keeps it,
    -- nobody knows any more of which one it is, so it can be each. But nothing is registered on that server, and it is dropped. So no request comes to it, and the interceptor
    -- never runs: `Open` leads to no other handler.
    let proxy (option code : String) := "package main\nimport (\n\t\"context\"\n\t\"google.golang.org/grpc\"\n)\n" ++ "
type ProxyServer interface{ Open() }
type proxy struct{}
func proxyOpen(srv any, ctx context.Context, _ func(any) error, i grpc.UnaryServerInterceptor) (any, error) {
	h := func(context.Context, any) (any, error) { srv.(ProxyServer).Open(); return nil, nil }
	if i == nil { return h(ctx, nil) }
	return i(ctx, nil, nil, h)
}
var proxyDesc = grpc.ServiceDesc{ServiceName: \"p.Proxy\", HandlerType: (*ProxyServer)(nil), Methods: []grpc.MethodDesc{{MethodName: \"Open\", Handler: proxyOpen}}}
func serveProxy(s *grpc.Server) { s.RegisterService(&proxyDesc, proxy{}) }
func (proxy) Open() { grpc.NewServer(" ++ option ++ ") }\n" ++ code
    let unary := "func logs(ctx context.Context, req any, _ *grpc.UnaryServerInfo, h grpc.UnaryHandler) (any, error) { kept = h; return kept(ctx, req) }\nvar kept grpc.UnaryHandler\n"
    let only (name target own code : String) (program : String := "checkout/cmd/checkout") : CheckM Unit := p.case name do
      p.write s!"{program}/proxy.go" code
      let args := ["ask", target, "--back", "--use", "grpc"]
      let j ← p.answer 0 args
      reaches j s!"operation:{own}"; noReach j "p.Proxy/Open"
      (← p.run ["ask", "p.Proxy/Open", "--to", target, "--use", "grpc"]).says ["? no"]
      (← p.run ["ask", own, "--to", target, "--use", "grpc"]).silent "This way goes through"
    only "an operation that an interceptor leads to" "handler.Status.Check" "mitos.status.v1.Status/Check" (proxy "grpc.UnaryInterceptor(logs)" unary) "status/cmd/north"
    p.case "an interceptor in a program that does not have the handler" do
      p.write "checkout/cmd/checkout/proxy.go" (proxy "grpc.UnaryInterceptor(logs)" unary)
      let j ← p.answer 0 ["ask", "handler.Status.Check", "--back", "--use", "grpc"]
      reaches j "operation:mitos.status.v1.Status/Check"; noReach j "p.Proxy/Open"
    only "one that an interceptor of streams leads to" "checkout.watch.See" "w.Watch/See" (proxy "grpc.StreamInterceptor(logs)" "
func logs(srv any, s grpc.ServerStream, _ *grpc.StreamServerInfo, h grpc.StreamHandler) error { kept = h; return kept(srv, s) }
var kept grpc.StreamHandler
type WatchServer interface{ See() }
type watch struct{}
func (watch) See() {}
func watchSee(srv any, _ grpc.ServerStream) error { srv.(WatchServer).See(); return nil }
var watchDesc = grpc.ServiceDesc{ServiceName: \"w.Watch\", HandlerType: (*WatchServer)(nil), Streams: []grpc.StreamDesc{{StreamName: \"See\", Handler: watchSee}}}
func serveWatch(s *grpc.Server) { s.RegisterService(&watchDesc, watch{}) }\n")
    p.case "an interceptor that only calls the handler" do
      let only := proxy "grpc.UnaryInterceptor(logs)"
        "func logs(ctx context.Context, req any, _ *grpc.UnaryServerInfo, h grpc.UnaryHandler) (any, error) { seen(); return h(ctx, req) }\nfunc seen() {}\n"
      p.write "status/cmd/north/proxy.go" only
      let j ← p.answer 0 ["ask", "handler.Status.Check", "--back", "--use", "grpc"]
      reaches j "operation:mitos.status.v1.Status/Check"; noReach j "p.Proxy/Open"
      -- `north` has a server with this service too, and that one has no interceptor.
      let j ← p.answer 0 ["ask", "north.logs", "--use", "grpc"]; reaches j "code:status/cmd/north.seen"; noReach j "handler.Status.Check"
      p.write "checkout/cmd/checkout/proxy.go" only
      let j ← p.answer 0 ["ask", "checkout.seen", "--back", "--use", "grpc"]
      noReach j "p.Proxy/Open"; noReach j "Status/Check"
    p.case "an interceptor of a server with many operations" do
      let code ← IO.FS.readFile (c.cli / "CliTest/testdata/interceptors/main.go")
      let here := "checkout/cmd/around/main.go"
      p.write here code
      let all := ["got", "put", "watched", "saw", "done"]
      let leads (op : String) (fs : List String) : CheckM Unit := do
        let j ← p.answer 0 ["ask", op, "--use", "grpc"]
        for f in fs do reaches j s!"code:checkout/cmd/around.{f}"
        for f in all do unless fs.contains f do noReach j s!"cmd/around.{f}"
      -- Each operation goes through the interceptor to its own handler, and the second server has none.
      for (op, fs) in [("f.Feed/Get", ["got", "seen"]), ("f.Feed/Put", ["put", "seen"]), ("f.Feed/Watch", ["watched", "streamed"]), ("f.Feed/See", ["saw", "streamed"]), ("o.Other/Do", ["done"])] do leads op fs
      let r ← p.run ["ask", "f.Feed/Get", "--use", "grpc"]; r.silent "interceptor of gRPC"
      -- Who asks about the interceptor itself gets what it hands on to.
      let j ← p.answer 0 ["ask", "around.logs", "--use", "grpc"]; for f in ["got", "put", "seen"] do reaches j s!"code:checkout/cmd/around.{f}"
      -- One that keeps the handler can have the one of another operation of its server, and the answer says by what.
      for (kind, old, type, op, other) in [("unary", "return h(ctx, req)", "grpc.UnaryHandler", "f.Feed/Get", "put"), ("stream", "return h(srv, s)", "grpc.StreamHandler", "f.Feed/Watch", "saw")] do
        group kind do
          p.write here (code.replace old ("kept = h\n\t" ++ old.replace "h(" "kept(") ++ s!"\nvar kept {type}\n")
          let j ← p.answer 0 ["ask", op, "--use", "grpc"]; reaches j s!"code:checkout/cmd/around.{other}"; noReach j "cmd/around.done"
          (← p.run ["ask", op, "--use", "grpc"]).says ["of these only through an interceptor of gRPC"]
          (← p.run ["ask", op, "--to", s!"around.{other}", "--use", "grpc"]).says ["? yes, in ", "This way goes through an interceptor of gRPC"]
          leads "o.Other/Do" ["done"]
    p.case "an operation that also has another way" do
      p.write "checkout/cmd/checkout/proxy.go" (proxy "grpc.UnaryInterceptor(logs)); (serves{}).Check(nil, nil" (unary ++
        "type serves struct { statusv1.UnimplementedStatusServer }\nfunc (serves) Check(context.Context, *statusv1.CheckRequest) (*statusv1.CheckResponse, error) { return nil, nil }\n"))
      p.edit "checkout/cmd/checkout/proxy.go" "\t\"context\"\n" "\t\"context\"\n\t\"example.test/contracts/gen/statusv1\"\n"
      let args := ["ask", "checkout.serves.Check", "--back", "--use", "grpc"]
      let j ← p.answer 0 args; reaches j "operation:p.Proxy/Open"
      expectEq "nothing is apart" (← key j "apart").compress "null"
      (← p.run args).silent "operation of these only"
    -- A mock in a package that only tests import. It gets a function out of an `any`, which only code outside can put there, and so it can lead to `write`.
    let mock (name : String) (is : Bool) (more : List (String × String)) : CheckM Unit := p.case name do
      p.write "checkout/mocked/mocked.go" ("package mocked\ntype Client interface{ Close() error; On(func() error) }\nfunc List(c Client) { _ = c.Close() }\n" ++
        "func Update() any { return func() error { write(); return nil } }\nfunc write() {}\n" ++
        "func Watch(c Client) { c.On(func() error { watched(); return nil }) }\nfunc watched() {}\nfunc Runs(x any) { x.(func() error)() }\nfunc Lists(c Client) { _ = c.Close() }\n")
      p.write "checkout/mocks/mocks.go" "package mocks\ntype Mock struct{ Ret any }\nfunc (m Mock) Close() error { closed(); return m.Ret.(func() error)() }\nfunc closed() {}\nfunc (Mock) On(f func() error) { keep(f) }\nfunc keep(any) {}\n"
      p.write "checkout/mocked/mocked_test.go" "package mocked_test\nimport \"example.test/checkout/mocks\"\nvar _ = mocks.Mock{}\n"
      p.write "checkout/cmd/checkout/lists.go" "package main\nimport \"example.test/checkout/mocked\"\nfunc lists() { mocked.List(nil) }\n"
      for (f, t) in more do p.write f t
      -- It is never left out, since nobody knows who else imports the package.
      let given := "unless code outside of the project gives a function something else than what is given here"
      (← p.run ["ask", "mocked.List", "--use", "grpc"]).says [given]
      for (a, b) in [("mocked.List", "mocked.write"), ("mocked.Runs", "mocked.watched")] do
        let r ← p.run ["ask", a, "--to", b, "--use", "grpc"]; r.says [given]; r.silent "? no,"
      let words := "This way goes through code that nothing but a test of this repository imports"
      let r ← p.run ["ask", "mocked.Lists", "--to", "mocks.closed", "--use", "grpc"]; r.code? 0
      if is then r.says ["? yes", words] else r.says ["? yes"]; r.silent words
    let uses (package : String) := s!"package {package}\nimport _ \"example.test/checkout/mocks\"\n"
    mock "a mock that only a test imports" true []
    mock "one that a helper of tests imports" true [("checkout/help/help.go", uses "help"), ("checkout/mocked/more_test.go", "package mocked_test\nimport _ \"example.test/checkout/help\"\n")]
    mock "one that a program imports" false [("checkout/cmd/checkout/uses.go", uses "main")]
    mock "one that a program for another system imports" false [("checkout/cmd/checkout/uses_plan9.go", uses "main")]
    mock "one that a file with a build tag imports" false [("checkout/other/other.go", "//go:build special\n\n" ++ uses "other")]
    mock "one that another module imports" false [("status/cmd/status/uses.go", uses "main"),
      ("status/go.mod", (← p.read "status/go.mod") ++ "\nrequire example.test/checkout v0.0.0\nreplace example.test/checkout => ../checkout\n")]
    mock "one that no test imports" false [("checkout/mocked/mocked_test.go", "package mocked_test\n")]
    p.case "one in a library that no program imports" do
      p.write "lib/go.mod" "module example.test/lib\n\ngo 1.24\n"
      p.write "lib/lib.go" "package lib\ntype Client interface{ Close() }\nfunc List(c Client) { c.Close() }\n"
      p.write "lib/driver/driver.go" "package driver\ntype Driver struct{}\nfunc (Driver) Close() { opened() }\nfunc opened() {}\n"
      p.write "lib/lib_test.go" "package lib_test\nimport _ \"example.test/lib/driver\"\n"
      let r ← p.run ["ask", "lib.List", "--to", "driver.opened", "--use", "grpc"]; r.code? 0
      r.says ["? yes"]; r.silent "This way goes through"
    p.case "names" do
      let r ← p.run ["ask", "Check", "--use", "grpc"]; r.code? 1 "a name of many things"
      r.says ["  checkout/cmd/checkout.basket.Check  checkout/cmd/checkout/basket.go:7", "  mitos.status.v1.Status/Check"]
      let r ← p.run ["ask", "nope", "--use", "grpc"]; r.code? 1 "no such name"; r.says ["nothing is named nope"]
    p.case "an operation with a dot" do
      for n in ["mitos.status.v1.Status.Check", "v1.Status.Check", "operation:Status.Check"] do
        let r ← p.run ["ask", n, "--back", "--use", "grpc"]; r.code? 0 n; r.says ["operation mitos.status.v1.Status/Check, what reaches it: "]
      let r ← p.run ["ask", "checkout.main", "--to", "v1.Status.Check", "--use", "grpc"]; r.code? 0; r.says ["lead to operation mitos.status.v1.Status/Check? yes"]
      -- A method has this name too, so each has its answer.
      let r ← p.run ["ask", "Status.Check", "--use", "grpc"]; r.code? 0 "two things"
      r.says ["2 things are named Status.Check. Here is each.", "code status/internal/handler.Status.Check", "operation mitos.status.v1.Status/Check"]
      let r ← p.run ["ask", "code:Status.Check", "--back", "--use", "grpc"]; r.code? 0 "the method"; r.says ["code status/internal/handler.Status.Check"]
      -- A name that is typed whole is no question.
      let r ← p.run ["ask", "status/internal/handler.Status.Check", "--back", "--use", "grpc"]; r.code? 0 "the whole name"
      let r ← p.run ["ask", "Status.Chek", "--use", "grpc"]; r.code? 1; r.says ["nothing is named Status.Chek"]
    p.case "wirings" do
      let r ← p.run ["ask", "checkout.main"]; r.code? 0 "none"; r.says ["no mitos.toml says what to read, so this took Go (`use = [\"grpc\"]`)"]
      let r ← p.run ["ask", "main", "--use", "soap"]; r.code? 1 "an unknown one"; r.says ["Mitos has `grpc` for Go, TypeScript, JavaScript, C, C++ (with or without gRPC) and `http` for Go, TypeScript, JavaScript and `lean` for Lean"]
      for u in ["go", "typescript", "JavaScript"] do
        let r ← p.run ["ask", "checkout.main", "--to", "Status/Check", "--use", u]; r.code? 0 u; r.says ["? yes"]
    -- A client that a person wrote, in a library: its code is not read, so what it sends is not known, and a function of it that cannot send is no open place.
    let v ← c.project "caller" [
      ("go.mod", "module a\n\ngo 1.24\n\nrequire (\n\texample.test/caller v1.0.0\n\tgoogle.golang.org/grpc v1.0.0\n)\n"),
      ("vendor/modules.txt", "# example.test/caller v1.0.0\n## explicit; go 1.24\nexample.test/caller\nexample.test/caller/pb\n# google.golang.org/grpc v1.0.0\n## explicit; go 1.24\ngoogle.golang.org/grpc\n"),
      ("vendor/google.golang.org/grpc/grpc.go", "package grpc\n\nimport \"context\"\n\ntype CallOption interface{}\ntype ClientConnInterface interface {\n\tInvoke(ctx context.Context, method string, args, reply any, opts ...CallOption) error\n}\ntype ClientConn struct{}\n\nfunc (*ClientConn) Invoke(ctx context.Context, method string, args, reply any, opts ...CallOption) error {\n\treturn nil\n}\nfunc NewClient(target string) (*ClientConn, error) { return &ClientConn{}, nil }\n"),
      ("vendor/example.test/caller/pb/a_grpc.pb.go", "// Code generated by protoc-gen-go-grpc. DO NOT EDIT.\n\npackage pb\n\nimport (\n\t\"context\"\n\n\t\"google.golang.org/grpc\"\n)\n\ntype Request struct{}\ntype ShopClient interface {\n\tBuy(ctx context.Context, in *Request, opts ...grpc.CallOption) (*Request, error)\n}\ntype shopClient struct{ cc grpc.ClientConnInterface }\n\nfunc NewShopClient(cc grpc.ClientConnInterface) ShopClient { return &shopClient{cc} }\nfunc (c *shopClient) Buy(ctx context.Context, in *Request, opts ...grpc.CallOption) (*Request, error) {\n\tout := new(Request)\n\treturn out, c.cc.Invoke(ctx, \"/shop.Shop/Buy\", in, out, opts...)\n}\n"),
      ("vendor/example.test/caller/caller.go", "package caller\n\nimport (\n\t\"context\"\n\n\t\"example.test/caller/pb\"\n\t\"google.golang.org/grpc\"\n)\n\ntype Caller struct{ shop pb.ShopClient }\n\nfunc New(to string) *Caller {\n\tc, _ := grpc.NewClient(to)\n\treturn &Caller{shop: pb.NewShopClient(c)}\n}\n\nfunc (c *Caller) Order(ctx context.Context) error {\n\t_, err := c.shop.Buy(ctx, &pb.Request{})\n\treturn err\n}\n\nfunc (c *Caller) Name() string { return \"caller\" }\n"),
      ("main.go", "package main\n\nimport (\n\t\"context\"\n\n\t\"example.test/caller\"\n)\n\nfunc order(c *caller.Caller) { c.Order(context.Background()) }\n\nfunc name(c *caller.Caller) { println(c.Name()) }\n\nfunc main() {\n\tc := caller.New(\"localhost:1\")\n\torder(c)\n\tname(c)\n}\n")]
    v.case "a library that sends by itself" do
      let to (a b : String) := ["ask", a, "--to", s!"operation:shop.Shop/{b}", "--use", "grpc"]
      let r ← v.run (to "a.order" "Buy"); r.opens; r.says ["? not known", "main.go:9 calls (*example.test/caller.Caller).Order, which uses gRPC and is not read"]
      let r ← v.run (to "a.name" "Buy"); r.code? 0; r.says ["? no"]

end CliTest.Suite
