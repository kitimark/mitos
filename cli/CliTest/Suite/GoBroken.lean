module

public import CliTest.Kit

public section

/-!
What a person gets for Go code that cannot be read whole.

Each case breaks something and leaves the rest as it is, so the links of the whole code are known. **For each link that the break can take away, the answer
still leads there, or it says that something can be missing.** The other direction is checked too: a question that has nothing to do with the break stays
complete.

It is the same for a module that Go does not load.
-/

namespace CliTest.Suite
open System (FilePath)

namespace GoBroken

/-- A relation, and who leads to what. `mitos` asks about both ends. -/
abbrev Link := String × String × String

def asked (p : Project) (args : List String) : IO Ran := p.run (["ask", "--use", "grpc"] ++ args)

/-- The answer says that nothing of the code is missing. An open answer ends with 0 too, so the exit code says nothing of that. -/
def whole (r : Ran) (what : String) : CheckM Unit := do
  r.code? 0 what
  expect what (["missing: none", "? no", "? yes"].any (has r.out ·) && !has r.out "? not known") r.show

def leads (r : Ran) (what : String) : CheckM Unit := do r.code? 0 what; expect what (has r.out "? yes") r.show

/-- No such name is there, and what follows is the code that can have it. -/
def notRead (r : Ran) : Bool := ["it is not known if", "does not compile", "could not be loaded"].any (has r.err ·)

/-- Nobody reads a "no" where the link is only not seen: the answer has it, or says that it can be missing. -/
def noWrongNo (p : Project) (links : List Link) : CheckM Unit := do
  for (rel, a, b) in links do
    let (first, last) := if rel == "serves" then (b, a) else (a, b)
    let to ← asked p [first, "--to", last]
    expect s!"{first} leads to {last}, or it is not known" (if to.code == 0 then has to.out "? yes" || has to.out "? not known" else notRead to) to.show
    let back ← asked p [last, "--back"]
    expect s!"{last} comes from {first}, or something can be missing" (if back.code == 0 then has back.out s!" {first} " || has back.out "missing: can be" else notRead back) back.show

/-! ### A small module -/

def grpc := "package grpc
type MethodDesc struct { MethodName string; Handler func(srv any) }
type ServiceDesc struct { ServiceName string; HandlerType any; Methods []MethodDesc }
type Server struct{}
func (s *Server) RegisterService(d *ServiceDesc, impl any) {}
type ClientConn struct{}
func (c *ClientConn) Invoke(ctx any, method string, args ...any) error { return nil }
"

def pb := "package pb
import \"google.golang.org/grpc\"
// break
type StatusServer interface { Check() }
type Unimplemented struct{}
func (Unimplemented) Check() {}
func handle(srv any) { srv.(StatusServer).Check() }
var Status_ServiceDesc = grpc.ServiceDesc{ServiceName: \"m.Status\", HandlerType: (*StatusServer)(nil), Methods: []grpc.MethodDesc{{MethodName: \"Check\", Handler: handle}}}
func RegisterStatusServer(s *grpc.Server, srv StatusServer) { s.RegisterService(&Status_ServiceDesc, srv) }
"

def files : List (String × String) := [
  ("go.mod", "module example.test/m\ngo 1.25\nrequire google.golang.org/grpc v1.0.0\nreplace google.golang.org/grpc => ./grpc\n"),
  ("grpc/go.mod", "module google.golang.org/grpc\ngo 1.25\n"), ("grpc/grpc.go", grpc), ("pb/pb.go", pb),
  -- `run` calls a method of `deep` and does not import it.
  ("deep/deep.go", "package deep\ntype Thing struct{}\nfunc (Thing) Dive() {}\ntype Part struct{}\nfunc (Part) Stop() {}\n"),
  ("mid/mid.go", "package mid\nimport \"example.test/m/deep\"\nfunc New() deep.Thing { return deep.Thing{} }\ntype Part struct { deep.Part }\n"),
  ("api/api.go", "package api\ntype Runner interface { Run(); Stop() }\nfunc Each(r Runner) { r.Stop(); r.Run() }\n" ++
    "type Walker interface { Walk() }\n"),
  ("run/run.go", "package run\nimport (\n\t\"example.test/m/api\"\n\t\"example.test/m/mid\"\n)\n// break\nfunc Go(w api.Walker) { mid.New().Dive(); w.Walk() }\n" ++
    "type own interface { Swim() }\nfunc Own(x any) { x.(own).Swim() }\n"),
  ("feet/feet.go", "package feet\ntype Feet struct{}\nfunc (Feet) Walk() {}\nfunc (Feet) Swim() {}\n"),
  -- `Stop` of a job is a method of `deep`, and `job` does not write its name.
  ("job/job.go", "package job\nimport \"example.test/m/mid\"\n// break\ntype Job struct { mid.Part }\nfunc (Job) Run() {}\n"),
  -- Without the second file, `Check` is the method of `pb.Unimplemented`.
  ("handler/handler.go", "package handler\nimport \"example.test/m/pb\"\ntype Status struct { pb.Unimplemented }\n"),
  ("handler/check.go", "package handler\n// break\nfunc (Status) Check() { help() }\nfunc help() {}\n"),
  ("user/user.go", "package user\nimport \"example.test/m/handler\"\nfunc Use() { handler.Status{}.Check() }\n"),
  ("wrap/wrap.go", "package wrap\nimport (\n\t\"example.test/m/pb\"\n\t\"google.golang.org/grpc\"\n)\n// break\n" ++
    "func Start(s *grpc.Server, x pb.StatusServer) { pb.RegisterStatusServer(s, x) }\n"),
  ("server/server.go", "package main\nimport (\n\t\"example.test/m/handler\"\n\t\"example.test/m/wrap\"\n\t\"google.golang.org/grpc\"\n)\n" ++
    "func main() { wrap.Start(&grpc.Server{}, handler.Status{}) }\n"),
  -- What `tap` registers has the method of an interface that it embeds, and nothing else calls that one.
  ("iface/iface.go", "package iface\nimport (\n\t\"example.test/m/pb2\"\n\t\"google.golang.org/grpc\"\n)\n" ++
    "func Serve(s *grpc.Server, x pb2.LogServer) { pb2.RegisterLogServer(s, x) }\n"),
  ("tap/tap.go", "package tap\nimport (\n\t\"example.test/m/iface\"\n\t\"google.golang.org/grpc\"\n)\ntype Writer interface { Write() }\n" ++
    "type Tap struct { Writer }\nfunc Serve(s *grpc.Server, w Writer) { iface.Serve(s, Tap{w}) }\n"),
  ("pb2/pb2.go", (((pb.replace "package pb" "package pb2").replace "Status" "Log").replace "Check" "Write")),
  ("log/log.go", "package log\ntype Log struct{}\nfunc (Log) Write() {}\n"),
  ("send/send.go", "package send\nimport \"google.golang.org/grpc\"\n// break\nfunc Ask(c *grpc.ClientConn) { c.Invoke(nil, \"/m.Status/Check\") }\n"),
  ("native/native.go", "package native\n// #include \"native.h\"\nimport \"C\"\nimport \"example.test/m/deep\"\n" ++
    "func Native() int { deep.Thing{}.Dive(); return int(C.one()) }\n"),
  ("native/native.h", "static int one(void) { return 1; }\n"),
  ("old/old.go", "package old\ntype Old struct{}\nfunc (Old) Run() {}\nfunc (Old) Stop() {}\nfunc (Old) Age() {}\n"),
  ("late/late.go", "package late\nimport (\n\t\"example.test/m/mid\"\n\t\"example.test/m/old\"\n)\nfunc Late(o old.Old) { o.Age() }\n" ++
    "type Both struct { old.Old; mid.Part }\n"),
  -- Without `old`, this is the `Stop` of `deep`.
  ("both/both.go", "package both\nimport \"example.test/m/late\"\nfunc Both(b late.Both) { b.Stop() }\n"),
  -- The name of a package at the root is not its folder.
  ("root.go", "package m\nimport \"example.test/m/mid\"\n// break\nfunc Root() { mid.New() }\n"),
  -- Another module reads `pb` too, so both print a hole and a group for it.
  ("other/go.mod", "module example.test/other\ngo 1.25\nrequire (\n\texample.test/m v0.0.0\n\tgoogle.golang.org/grpc v1.0.0\n)\n" ++
    "replace (\n\texample.test/m => ../\n\tgoogle.golang.org/grpc => ../grpc\n)\n"),
  ("other/other.go", "package other\nimport \"example.test/m/pb\"\nvar Other = pb.Unimplemented{}\n"),
  -- `fill` puts functions into places of `keep`, which is whole, and `ask` calls what it gets from `fill`.
  ("keep/keep.go", "package keep\ntype Box struct { F func() }\nfunc (b Box) Run() { b.F() }\nfunc Each(f func()) { f() }\nvar Hook func()\n" ++
    "func Hooked() { Hook() }\nfunc Any(x any) { x.(func())() }\nvar Make func() func()\nfunc Made() { Make()() }\ntype Kind func()\nfunc (k Kind) Go() { k() }\nfunc Goes(g interface{ Go() }) { g.Go() }\n"),
  ("legs/legs.go", "package legs\nfunc Kick() {}\nfunc Jump() {}\nfunc Bend() {}\nfunc Lift() {}\nfunc Turn() {}\nfunc Ask() {}\nfunc Made() func() { return Late }\nfunc Late() {}\nfunc Lone() {}\nfunc Calls() { Lone() }\n"),
  ("fill/get.go", "package fill\nvar kept func()\nfunc Get() func() { return kept }\nfunc Put(f func()) { kept = f }\n"),
  ("fill/fill.go", "package fill\nimport (\n\t\"example.test/m/keep\"\n\t\"example.test/m/legs\"\n)\n// break\n" ++
    "func Fill() keep.Box { keep.Hook = legs.Jump; keep.Make = legs.Made; keep.Any(legs.Lift); keep.Goes(keep.Kind(legs.Turn)); kept = legs.Ask; return keep.Box{legs.Kick} }\n" ++
    "func Give() { keep.Each(func() { legs.Bend() }) }\n"),
  ("ask/ask.go", "package ask\nimport \"example.test/m/fill\"\nfunc Ask() { fill.Get()() }\n"),
  -- `lend` gives values of whole packages to the standard library, and `take` gives one of a type of `lend`.
  ("goods/goods.go", "package goods\nimport \"net/http\"\ntype List []int\nfunc (List) Len() int { return 0 }\nfunc (List) Less(i, j int) bool { return true }\nfunc (List) Swap(i, j int) {}\n" ++
    "type Page struct{}\nfunc (Page) ServeHTTP(http.ResponseWriter, *http.Request) {}\ntype Text struct{}\nfunc (Text) String() string { return \"\" }\n"),
  ("lend/loan.go", "package lend\ntype Loan struct{}\n"),
  ("lend/lend.go", "package lend\nimport (\n\t\"example.test/m/goods\"\n\t\"fmt\"\n\t\"net/http\"\n\t\"sort\"\n)\n// break\n" ++
    "func (Loan) Error() string { return \"\" }\nfunc Lend(h http.Handler) { sort.Sort(goods.List{}); fmt.Sprint(goods.Text{}); http.ListenAndServe(\"\", h) }\n"),
  ("take/take.go", "package take\nimport (\n\t\"example.test/m/lend\"\n\t\"fmt\"\n)\nfunc Take() { fmt.Sprint(lend.Loan{}) }\n"),
  -- Without `mold`, Go says that `Shut` fits every interface, also those with methods that it does not have.
  ("mold/mold.go", "package mold\ntype Mold struct{}\nfunc Cast() {}\n"),
  ("shut/shut.go", "package shut\nimport (\n\t\"example.test/m/mold\"\n\t\"fmt\"\n)\ntype Shut mold.Mold\nfunc (*Shut) Close() error { return nil }\n" ++
    "func Show(s *Shut) { mold.Cast(); fmt.Sprint(s) }\n"),
  -- Nothing here has to do with any of them.
  ("well/well.go", "package well\nimport \"google.golang.org/grpc\"\ntype quiet interface { Rest() }\ntype Bed struct{}\nfunc (Bed) Rest() { sleep() }\n" ++
    "func sleep() {}\nfunc Well(q quiet) { q.Rest(); sleep() }\nfunc Tell(c *grpc.ClientConn) { c.Invoke(nil, \"/m.Other/Hear\") }\n")]

def well : List Link := [("uses", "well.Well", "well.sleep"), ("uses", "well.Bed.Rest", "well.sleep"), ("uses", "well.Well", "well.quiet.Rest"),
  ("can-be", "well.quiet.Rest", "well.Bed.Rest"), ("uses", "legs.Calls", "legs.Lone"), ("sends", "well.Tell", "m.Other/Hear")]

/-- What follows is the text of a string that does not end. -/
def unread := "var _ = `"

structure Case where
  name : String
  edit : Project → IO Unit
  /-- Links that the break can take away. -/
  want : List Link
  /-- It can send or serve an operation that nobody knows, so an answer about `well` can be open too. -/
  wide : Bool := false

def cases : List Case := [
  { name := "a method of a package that is imported through another one"
    edit := (·.edit "run/run.go" "// break" unread)
    want := [("uses", "run.Go", "deep.Thing.Dive"), ("uses", "run.Go", "mid.New"),
      -- The interface is declared in this package too, so nothing else shows that it can be this method.
      ("can-be", "run.own.Swim", "feet.Feet.Swim")] },
  { name := "the package at the root"
    edit := (·.edit "root.go" "// break" unread)
    want := [("uses", "m.Root", "mid.New")] },
  { name := "a type that fits an interface of another package"
    edit := (·.edit "job/job.go" "// break" unread)
    want := [("can-be", "api.Runner.Run", "job.Job.Run"),
      ("can-be", "api.Runner.Stop", "deep.Part.Stop")] },
  { name := "a method with a type that is not there"
    edit := (·.edit "job/job.go" "func (Job) Run() {}" "func (Job) Run(x nowhere) {}")
    want := [("can-be", "api.Each", "job.Job.Run")] },
  { name := "a package that uses a broken one, and for which Go reports nothing"
    edit := (·.edit "mid/mid.go" "func New() deep.Thing" "func New() nowhere")
    want := [("uses", "run.Go", "deep.Thing.Dive")] },
  { name := "a method that hides one that is embedded"
    edit := (·.edit "handler/check.go" "// break" unread)
    want := [("uses", "user.Use", "handler.Status.Check"),
      ("uses", "handler.Status.Check", "handler.help"),
      ("serves", "handler.Status.Check", "m.Status/Check")] },
  { name := "a function that registers a server of another package"
    edit := (·.edit "wrap/wrap.go" "// break" unread)
    want := [("serves", "handler.Status.Check", "m.Status/Check")] },
  { name := "a server that has the method of an interface"
    edit := (·.edit "iface/iface.go" "(s, x)" "(s, nowhere)")
    want := [("serves", "tap.Writer.Write", "m.Log/Write")] },
  { name := "the description of a service"
    wide := true
    edit := (·.edit "pb/pb.go" "// break" unread)
    want := [("serves", "handler.Status.Check", "m.Status/Check")] },
  { name := "an operation whose name is computed"
    wide := true
    edit := (·.edit "pb/pb.go" "MethodName: \"Check\"" "MethodName: []string{\"Check\"}[0]")
    want := [("serves", "handler.Status.Check", "m.Status/Check")] },
  { name := "a function that registers and is stored"
    edit := (·.edit "server/server.go" "wrap.Start(&" "f := wrap.Start; f(&")
    want := [("serves", "handler.Status.Check", "m.Status/Check")] },
  { name := "a client that sends"
    wide := true
    edit := (·.edit "send/send.go" "// break" unread)
    want := [("sends", "send.Ask", "m.Status/Check")] },
  { name := "a package that puts functions into another one"
    edit := (·.edit "fill/fill.go" "// break" unread)
    want := [("can-be", "keep.Box.F", "legs.Kick"), ("can-be", "keep.Each(f)", "fill.Give.func1"), ("can-be", "keep.Hook", "legs.Jump"),
      ("uses", "keep.Made", "legs.Late"), ("can-be", "any.(func())", "legs.Lift"), ("can-be", "any.(keep.Kind)", "legs.Turn"), ("can-be", "fill.kept", "legs.Ask")] },
  { name := "a package that gives values to a library"
    edit := (·.edit "lend/lend.go" "// break" unread)
    want := [("uses", "lend.Lend", "goods.List.Less"), ("uses", "lend.Lend", "goods.Text.String"),
      ("can-be", "net/http.Handler.ServeHTTP", "goods.Page.ServeHTTP"), ("uses", "take.Take", "lend.Loan.Error")] },
  { name := "a C header that is not there"
    edit := (·.remove "native/native.h")
    want := [("uses", "native.Native", "native._Cfunc_one")] },
  { name := "an import that is not there"
    edit := (·.remove "old")
    want := [("uses", "late.Late", "old.Old.Age"),
      ("uses", "both.Both", "old.Old.Stop"),
      ("can-be", "api.Runner.Run", "old.Old.Run")]
    wide := true },
  { name := "a type that is made from one that is not there"
    edit := (·.remove "mold")
    want := [("uses", "shut.Show", "mold.Cast")]
    wide := true },
  { name := "generated code that nobody has made yet"
    edit := (·.remove "pb")
    want := [("serves", "handler.Status.Check", "m.Status/Check")]
    wide := true }]

/-! ### A module that Go does not load -/

/-- Code of nobody in the repository. `Join` gives a value of `deep` to `lib`, and nothing in the repository does. -/
def third : List (String × String) := [
  ("go.mod", "module third.test/third\ngo 1.25\nrequire (\n\texample.test/deep v0.0.0\n\texample.test/lib v0.0.0\n)\n"),
  ("third.go", "package third\nimport (\n\t\"example.test/deep\"\n\t\"example.test/lib\"\n)\nfunc Join() { lib.Each(deep.Thing{}) }\ntype Base struct{ deep.Thing }\n")]

/-- A go.mod that finds each of these modules in a folder. -/
def needs (name : String) (modules : List (String × String)) (go := "1.25") : String :=
  s!"module {name}\ngo {go}\n" ++ "".intercalate (modules.map fun (m, d) => s!"require {m} v0.0.0\nreplace {m} => {d}\n")

def lib := ("example.test/lib", "../lib")
def deep := ("example.test/deep", "../deep")
def outside := ("third.test/third", "../../third")

def modules : List (String × String) := [
  ("lib/go.mod", needs "example.test/lib" []),
  ("lib/lib.go", "package lib\ntype Runner interface { Run() }\nfunc Each(r Runner) { r.Run() }\nfunc Help() {}\nfunc Own() { Help() }\nfunc Lone() {}\n"),
  ("deep/go.mod", needs "example.test/deep" []),
  ("deep/deep.go", "package deep\ntype Thing struct{}\nfunc (Thing) Run() { dive() }\nfunc (Thing) Check() {}\nfunc dive() {}\n"),
  -- `app` uses `lib`, has a type for its interface, and `user` uses `app`.
  ("app/go.mod", needs "example.test/app" [lib]),
  ("app/app.go", "package app\nimport (\n\t. \"example.test/lib\"\n\t\"fmt\"\n)\n// break\ntype Job struct{}\nfunc (Job) Run() {}\nfunc Start() { Help(); fmt.Sprint() }\n"),
  ("app/other.go", "//go:build never\n\npackage app\nimport \"nowhere.test/other\"\nvar _ = other.Other\n"),
  ("user/go.mod", needs "example.test/user" [lib, ("example.test/app", "../app")]),
  ("user/user.go", "package user\nimport \"example.test/app\"\nfunc Use() { app.Start() }\n"),
  -- `join` is the only one that brings `lib` and `deep` together, and only `third` says so.
  ("join/go.mod", needs "example.test/join" [lib, deep, outside]),
  ("join/join.go", "package join\nimport \"third.test/third\"\nfunc Go() { third.Join() }\ntype Mine struct { third.Base }\n"),
  ("grpc/go.mod", needs "google.golang.org/grpc" []), ("grpc/grpc.go", grpc),
  ("rpc/go.mod", needs "example.test/rpc" [("google.golang.org/grpc", "../grpc")]), ("rpc/pb/pb.go", pb),
  -- It sends an operation, and it says that `deep` serves one.
  ("web/go.mod", needs "example.test/web" [deep, ("google.golang.org/grpc", "../grpc"), ("example.test/rpc", "../rpc")]),
  ("web/web.go", "package web\nimport (\n\t\"example.test/deep\"\n\t\"example.test/rpc/pb\"\n\t\"google.golang.org/grpc\"\n)\n// break\n" ++
    "func Serve(s *grpc.Server) { pb.RegisterStatusServer(s, deep.Thing{}) }\nfunc Ask(c *grpc.ClientConn) { c.Invoke(nil, \"/m.Other/Hear\") }\n"),
  -- A module in a folder of another one, which has no code next to its go.mod.
  ("nest/go.mod", needs "example.test/nest" []), ("nest/cmd/cmd.go", "package cmd\n// break\nfunc Cmd() { help() }\nfunc help() {}\n"),
  ("nest/tool/go.mod", needs "example.test/nest/tool" []), ("nest/tool/tool.go", "package tool\nfunc Tool() { help() }\nfunc help() {}\n"),
  ("alone/go.mod", needs "example.test/alone" []),
  ("alone/alone.go", "package alone\nimport \"example.test/alone/part\"\nfunc Alone() { part.Part() }\n"), ("alone/part/part.go", "package part\nimport \"os\"\nfunc Part() { os.Exit(0) }\n"),
  -- Nothing leads here.
  ("far/go.mod", needs "example.test/far" []),
  ("far/far.go", "package far\ntype Walker interface { Walk() }\ntype Feet struct{}\nfunc (Feet) Walk() { step() }\nfunc step() {}\nfunc Far(w Walker) { w.Walk() }\n")]

/-- Two modules in a `go.work`, without a line `replace`. -/
def workspace : List (String × String) :=
  [("go.work", "go 1.25\nuse (\n\t./lib\n\t./deep\n\t./join\n)\nreplace third.test/third => ../third\n"),
    ("join/go.mod", "module example.test/join\ngo 1.25\nrequire third.test/third v0.0.0\n"), ("alone/go.mod", needs "example.test/alone" []),
    ("alone/alone.go", "package alone\nfunc Alone() { help() }\nfunc help() {}\n")] ++
  modules.filter fun (f, _) => f != "join/go.mod" && ["lib/", "deep/", "join/"].any fun d => f.startsWith d

/-- Go loads no module with these lines, and it asks nobody about them: "updates to go.mod needed". -/
def nowhere := "\nrequire nowhere.test/none v1.0.0\nexclude nowhere.test/none v1.0.0\n"

def _root_.CliTest.Project.drop (p : Project) (file line : String) : IO Unit := p.edit file (line ++ "\n") ""

structure Unloaded where
  name : String
  edit : Project → IO Unit
  /-- Links that go missing. Each has to be under a hole, and an answer from each of its ends is open. -/
  lost : List Link := []
  /-- Questions that this cannot change. Without knowing where the holes end, each of them is open. -/
  closed : List (List String) := []
  /-- Questions that stay open, also where no link is lost. -/
  opened : List (List String) := []

def far : List (List String) := [["far.step", "--back"], ["far.Feet.Walk", "--back"], ["far.Far"]]
def joined : Link := ("can-be", "lib.Runner.Run", "deep.Thing.Run")

def unloaded : List Unloaded := [
  { name := "it requires a module that nobody can fetch and no code imports"
    edit := (·.append "app/go.mod" nowhere)
    -- Links in both directions, through a dot import, `replace`, and next to a file that no build has.
    closed := far ++ [["lib.Help", "--back"], ["app.Start"], ["app.Start", "--back"], ["user.Use"], ["lib.Each"], ["app.Job.Run", "--back"]] },
  { name := "a page that the code embeds, and that a build has to make first"
    -- The names `len` and `max` have no type, and that is no fault. `user` imports this package, and uses one of them too.
    edit := fun p => do
      p.write "app/page.go" "package app\nimport _ \"embed\"\n\n//go:embed gone.js\nvar page string\nfunc size(n int) int { return len(page) + max(n, 1) }\n"
      p.append "user/user.go" "func size(s string) int { return max(len(s), len(\"a\")) }\n"
    closed := far ++ [["lib.Help", "--back"], ["app.Start"], ["app.Start", "--back"], ["user.Use"]] },
  { name := "such a page next to an error in the types"
    edit := fun p => do
      p.write "app/page.go" "package app\nimport _ \"embed\"\n\n//go:embed gone.js\nvar page string\nfunc size(n int) int { return len(page) + max(n, 1) }\n"
      p.append "app/app.go" "var wrong int = \"text\"\n"
    closed := far, opened := [["app.Start"], ["user.Use"]] },
  { name := "an old go.mod that has no go.sum"
    edit := fun p => do p.edit "app/go.mod" "go 1.25" "go 1.16"; p.append "app/go.mod" "\nrequire nowhere.test/none v1.0.0\n"
    closed := far ++ [["lib.Help", "--back"], ["app.Start"]] },
  { name := "code from outside is not found, and it joins two modules"
    edit := (·.drop "join/go.mod" "replace third.test/third => ../../third")
    lost := [joined], closed := far ++ [["app.Start", "--back"], ["nest/tool.help", "--back"]] },
  { name := "code from outside is not found, and go.mod leads to one of the two only by what it requires"
    edit := fun p => do
      p.drop "join/go.mod" "replace third.test/third => ../../third"
      p.drop "join/go.mod" "replace example.test/deep => ../deep"
    lost := [joined], closed := far },
  { name := "it is replaced with a folder that is not there"
    edit := (·.edit "join/go.mod" "../../third" "../gone")
    lost := [joined], closed := far },
  { name := "a module that others lead to is gone"
    edit := (·.remove "deep")
    lost := [joined], closed := far },
  { name := "a file cannot be parsed, and its types fit an interface of another module"
    edit := fun p => do p.append "app/go.mod" nowhere; p.edit "app/app.go" "// break" unread
    lost := [("can-be", "lib.Runner.Run", "app.Job.Run"), ("uses", "app.Start", "lib.Help"), ("uses", "user.Use", "app.Start")]
    -- Its text does not have this name.
    closed := far ++ [["lib.Lone", "--back"]] },
  { name := "it sends and serves"
    edit := (·.append "web/go.mod" nowhere)
    closed := far ++ [["m.Other/Hear", "--back"], ["m.Status/Check"], ["deep.Thing.Check", "--back"], ["web.Ask"]] },
  { name := "it sends and serves, and cannot be parsed"
    edit := fun p => do p.append "web/go.mod" nowhere; p.edit "web/web.go" "// break" unread
    lost := [("serves", "deep.Thing.Check", "m.Status/Check"), ("sends", "web.Ask", "m.Other/Hear")], closed := far },
  { name := "it sends, and what it imports is not found"
    edit := (·.drop "web/go.mod" "replace google.golang.org/grpc => ../grpc")
    lost := [("sends", "web.Ask", "m.Other/Hear")], closed := far },
  { name := "a module inside of it is another one"
    edit := fun p => do p.append "nest/go.mod" nowhere; p.edit "nest/cmd/cmd.go" "// break" ("import _ \"nowhere.test/none\"\n" ++ unread)
    lost := [("uses", "nest/cmd.Cmd", "nest/cmd.help")], closed := far ++ [["nest/tool.help", "--back"], ["nest/tool.Tool"]] },
  { name := "code from outside is not found, and a file does not show what it imports"
    edit := fun p => do p.drop "join/go.mod" "replace third.test/third => ../../third"; p.write "join/more.go" "package join\nimport \"far"
    lost := [joined], opened := far },
  { name := "a go.mod that cannot be read"
    edit := (·.append "app/go.mod" "nonsense (\n")
    lost := [("uses", "app.Start", "lib.Help"), ("can-be", "lib.Runner.Run", "app.Job.Run")], opened := far },
  { name := "a go.mod without the name of the module"
    edit := (·.edit "alone/go.mod" "module example.test/alone" "nonsense (")
    lost := [("uses", "alone.Alone", "alone/part.Part")], opened := far },
  { name := "a vendor folder"
    edit := fun p => do p.write "join/vendor/modules.txt" "# third.test/third v0.0.0\n"
    lost := [joined], closed := far },
  { name := "an old go.mod does not list all that it needs"
    edit := fun p => do
      p.edit "join/go.mod" "go 1.25" "go 1.16"
      p.edit "join/go.mod" "../../third" "../gone"
    lost := [joined], closed := far }]

def inWorkspace : List Unloaded := [
  { name := "a module that asks for a newer Go than the go.work"
    edit := (·.edit "join/go.mod" "go 1.25" "go 1.26")
    closed := [["lib.Runner.Run"], ["deep.Thing.Run", "--back"], ["alone.help", "--back"]] },
  { name := "a module of a go.work whose code from outside is not found"
    edit := (·.drop "go.work" "replace third.test/third => ../third")
    lost := [joined], closed := [["alone.help", "--back"]] },
  { name := "a go.work that cannot be read"
    edit := (·.append "go.work" "nonsense (\n")
    -- Each module is read by itself then, and only its own package can name `help`.
    lost := [joined], closed := [["alone.help", "--back"]] },
  { name := "a module that is not in the go.work around it"
    edit := (·.append "alone/go.mod" nowhere)
    closed := [["alone.help", "--back"], ["alone.Alone"], ["lib.Runner.Run"]] }]

def checkUnloaded (p : Project) (cases : List Unloaded) : CheckM Unit := do
  for k in cases do
    p.case k.name do
      k.edit p
      noWrongNo p k.lost
      for args in k.opened do
        let r ← asked p args
        expect s!"{args} is open" (has r.out "missing: can be") r.show
      for args in k.closed do whole (← asked p args) s!"{args} is complete"

/-- Without its go.sum, a module is read with the versions of its go.mod from the cache of Go. This is the module that the reader itself needs. -/
def cached (c : Context) : CheckM Unit := do
  let text ← IO.FS.readFile (c.cli / "readers" / "go" / "go.mod")
  let some line := (text.splitOn "\n").find? (has · "golang.org/x/mod v") | throw (.userError "the reader does not need golang.org/x/mod")
  let need := (line.splitOn "//").head!.trimAscii.copy
  let some go := (text.splitOn "\n").find? (·.startsWith "go ") | throw (.userError "the reader does not say its version of Go")
  let sum ← IO.FS.readFile (c.cli / "readers" / "go" / "go.sum")
  let p ← c.project "cached" ([("app/go.mod", s!"module example.test/app\n{go}\nrequire {need}\n"), ("app/go.sum", sum),
    ("app/app.go", "package app\nimport (\n\t\"golang.org/x/mod/semver\"\n\t\"sort\"\n)\nfunc Sort(v []string) { sort.Sort(semver.ByVersion(v)); help() }\nfunc help() {}\n")] ++
    modules.filter fun (f, _) => f.startsWith "far/")
  let ordinary ← exec (p.dir / "app") "go" #["list", "./..."]
  ordinary.code? 0 "Go loads it with its go.sum"
  whole (← asked p ["app.Sort"]) "the module is whole with its go.sum"
  p.case "a module without its go.sum" do
    p.remove "app/go.sum"
    let r ← asked p ["app.Sort", "--to", "app.help"]
    whole r "nothing is missing"
  p.case "a version that another module needs a newer one of" do
    p.remove "app/go.sum"
    p.write "old/go.mod" s!"module example.test/old\n{go}\nrequire {need}\n"
    p.write "app/go.mod" s!"module example.test/app\n{go}\nrequire golang.org/x/mod v0.1.0\nrequire example.test/old v0.0.0\nreplace example.test/old => ../old\n"
    let r ← asked p ["app.help", "--back"]
    expect "app.help --back is open" (has r.out "missing: can be") r.show
    whole (← asked p ["far.step", "--back"]) "far.step --back is complete"

end GoBroken

open GoBroken in
def goBroken : Suite where
  name := "GoBroken"
  run c := do
    let p ← c.project "m" GoBroken.files
    let fine : List (List String) := [["well.Well"], ["well.Tell"], ["well.sleep", "--back"], ["well.Bed.Rest", "--back"], ["m.Other/Hear", "--back"]]
    for args in fine do whole (← asked p args) s!"{args} is complete in the whole module"
    for (rel, a, b) in well do unless rel == "serves" do leads (← asked p [a, "--to", b]) s!"{a} leads to {b}"
    for k in cases do
      p.case k.name do
        k.edit p
        noWrongNo p k.want
        for (_, a, b) in well do leads (← asked p [a, "--to", b]) s!"{a} still leads to {b}"
        unless k.wide do
          for args in fine do whole (← asked p args) s!"{args} is complete"
    -- What `third` is made of is not in the repository.
    for (f, t) in third do (⟨c.tmp / "third", p.mitos⟩ : Project).write f t
    checkUnloaded (← c.project "modules" modules) unloaded
    checkUnloaded (← c.project "workspace" workspace) inWorkspace
    cached c

end CliTest.Suite
