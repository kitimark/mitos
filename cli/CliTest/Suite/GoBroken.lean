module

public import CliTest.Kit
public import Cli.Found
public import Std.Data.HashSet

public section

/-!
What the reader for Go says about a package that it cannot read whole.

Each case breaks something and leaves the rest as it is, so the links of the whole code are known. **Each link that goes
missing has to be under a hole.** The other direction is checked too: a package that has nothing to do with it stays
out of the holes.

It says the same about a module that Go does not load, and here each case also has questions that it cannot change.

The same check runs on a real repository, with one break for each word:

    MITOS_GO_AT=<clone> MITOS_GO_BREAK="parse:a/b.go type:a/b.go header:a/c.go delete:a/d" MITOS_GO_OUT=<folder> \
      lake --dir cli test -- GoBroken

`parse` makes the rest of a file unreadable, `type` gives its first struct another name, `header` gives it a C header that is not there, and `delete` removes a
folder, so that its importers have an import that is not there. Three more stop Go from loading a whole module: `go:<module>` asks for a version of Go that is
nowhere, `pin:<module>:<path>` asks for a version of a real one that is nowhere, and `garbage:<module>` makes its go.mod unreadable. The clone is not changed. `MITOS_GO_OUT` gets a file for
each break, with each missing link and the holes that have it.
-/

namespace CliTest.Suite
open Lean (Json)
open System (FilePath)

namespace GoBroken

/-- What `readers/README.md` says about a group, as far as the reader for Go uses it. -/
structure Group where
  under : Option (Std.HashSet String)
  words : Option (Std.HashSet String)

/-- Every start of a name that ends before a `.` or a `/`. -/
def starts (name : String) : List String := Id.run do
  let mut out := []
  let mut seen := ""
  for c in name.toList do
    if c == '.' || c == '/' then out := seen :: out
    seen := seen.push c
  return out

def lastPart (name : String) : String := (((name.splitOn "/").getLastD "").splitOn ".").getLastD ""

def Group.has (g : Group) (name : String) : Bool :=
  g.under.all (fun u => (starts name).any u.contains) && g.words.all (·.contains (lastPart name))

/-- One end of a hole. -/
inductive End where
  | every
  | one (name : String)
  | among (group : String) (g : Group)

def End.has : End → String → Bool
  | .every, _ => true
  | .one n, m => n == m
  | .among _ g, m => g.has m

def End.show : End → String
  | .every => "every name"
  | .one n => n
  | .among g _ => g

structure Hole where
  rel : String
  src : End
  dst : End
  why : String

def Hole.show (h : Hole) : String := s!"{h.rel}: {h.src.show} -> {h.dst.show}"

abbrev Link := String × String × String

def Hole.has (h : Hole) : Link → Bool | (rel, a, b) => h.rel == rel && h.src.has a && h.dst.has b

structure Output where
  text : String
  links : Std.HashSet Link
  holes : List Hole

def parse (text : String) : IO Output := do
  let mut links := {}
  let mut holes := #[]
  let mut groups : Std.HashMap String Group := {}
  let mut aside : Std.HashSet String := {}
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    let j ← IO.ofExcept (Json.parse l)
    let get (k : String) := (j.getObjValAs? String k).toOption
    let set (k : String) := (j.getObjValAs? (Array String) k).toOption.map (Std.HashSet.ofArray ·)
    -- What code that is not there can use is a place of its own. This suite is about what the text of the broken code says.
    if (get "unless").isSome && (j.getObjValAs? Bool "only").toOption == some true then aside := aside.insertMany ((set "holes").getD {})
    if let some g := get "group" then
      groups := groups.insert g ⟨set "under", set "words"⟩
    else if let some why := get "hole" then
      let side (one among : String) : IO End := match get one, get among with
        | some n, none => return .one n
        | none, some g => do
          let some x := groups[g]? | throw (.userError s!"no group is named {g} before {l}")
          return .among g x
        | none, none => return .every
        | _, _ => throw (.userError s!"an end is given twice: {l}")
      holes := holes.push ⟨(get "rel").getD "", ← side "from" "from-among", ← side "to" "among", why⟩
    else if let (some rel, some a, some b) := (get "rel", get "from", get "to") then links := links.insert (rel, a, b)
  return ⟨text, links, holes.toList.filter (!aside.contains ·.why)⟩

def readAt (reader : FilePath) (root : FilePath) : IO Output := do
  parse (← must root reader.toString #[(← IO.FS.realPath root).toString])

/-- The links that are gone, without those of code that is gone itself. A link of `takes` can be one of `uses` now, which is
followed from more places: next to code that does not compile, nobody knows that a parameter is only called. -/
def lost (whole broken : Output) (deleted : Option String := none) : List Link :=
  whole.links.toList.filter fun l => !broken.links.contains l && !(l.1 == "takes" && broken.links.contains ("uses", l.2)) && deleted.all fun d => !(starts l.2.1).contains d

def allUnder (whole broken : Output) (deleted : Option String := none) : CheckM Unit := do
  let bare := (lost whole broken deleted).filter fun l => !broken.holes.any (·.has l)
  expect "each missing link is under a hole" bare.isEmpty (("\n".intercalate (bare.take 20 |>.map (s!"{·}"))) ++ "\nholes:\n" ++ "\n".intercalate (broken.holes.map (·.show)))

/-- The program reads the same holes as this suite. It refuses a group that is not written as `readers/README.md` says. -/
def understood (o : Output) : CheckM Unit := do
  match Cli.Found.parse "go" ["uses", "can-be", "takes", "sends", "serves", "forwards"] o.text with
  | .ok f => expectEq "the program finds each hole" (f.holes.filter (!f.aside.contains ·.why)).length o.holes.length
  | .error e => expect "the program understands each line" false e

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
  /-- Links that go missing, each with a part of the name of the only holes that have it. -/
  want : List (Link × String)
  deleted : Option String := none
  /-- A type that embeds what is not there can have any method, so `can-be` stays open. -/
  open_ : Bool := false
  /-- It can send or serve an operation that nobody knows, so an answer about `well` can be open too. -/
  wide : Bool := false
  /-- The links are those of functions as values, which have holes of their own. -/
  functions : Bool := false

/-- A hole for functions that are kept somewhere, or for methods that a library calls. These are wider than the others, so
one of them must not be the only hole for another link. -/
def Hole.ofFunctions (h : Hole) : Bool :=
  CliTest.has h.why "a function that is kept somewhere can be missing" || CliTest.has h.why "a method that only a library calls can be missing"

def cases : List Case := [
  { name := "a method of a package that is imported through another one"
    edit := (·.edit "run/run.go" "// break" unread)
    want := [(("uses", "run.Go", "deep.Thing.Dive"), "what example.test/m/run "), (("uses", "run.Go", "mid.New"), "what example.test/m/run "),
      -- The interface is declared in this package too, so nothing else shows that it can be this method.
      (("can-be", "run.own.Swim", "feet.Feet.Swim"), "that example.test/m/run in Go module . can call")] },
  { name := "the package at the root"
    edit := (·.edit "root.go" "// break" unread)
    want := [(("uses", "m.Root", "mid.New"), "package example.test/m in Go module . -> what example.test/m in Go module . can use")] },
  { name := "a type that fits an interface of another package"
    edit := (·.edit "job/job.go" "// break" unread)
    want := [(("can-be", "api.Runner.Run", "job.Job.Run"), "of types of example.test/m/job"),
      (("can-be", "api.Runner.Stop", "deep.Part.Stop"), "of types of example.test/m/job")] },
  { name := "a method with a type that is not there"
    edit := (·.edit "job/job.go" "func (Job) Run() {}" "func (Job) Run(x nowhere) {}")
    want := [(("can-be", "api.Runner.Run", "job.Job.Run"), "of types of example.test/m/job")] },
  { name := "a package that uses a broken one, and for which Go reports nothing"
    edit := (·.edit "mid/mid.go" "func New() deep.Thing" "func New() nowhere")
    want := [(("uses", "run.Go", "deep.Thing.Dive"), "what example.test/m/run ")] },
  { name := "a method that hides one that is embedded"
    edit := (·.edit "handler/check.go" "// break" unread)
    want := [(("uses", "user.Use", "handler.Status.Check"), "what example.test/m/user "),
      (("uses", "handler.Status.Check", "handler.help"), "what example.test/m/handler "),
      (("serves", "handler.Status.Check", "m.Status/Check"), "of types of example.test/m/handler")] },
  { name := "a function that registers a server of another package"
    edit := (·.edit "wrap/wrap.go" "// break" unread)
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "that example.test/m/wrap in Go module . can register")] },
  { name := "a server that has the method of an interface"
    edit := (·.edit "iface/iface.go" "(s, x)" "(s, nowhere)")
    want := [(("serves", "tap.Writer.Write", "m.Log/Write"), "that example.test/m/iface in Go module . can register")] },
  { name := "the description of a service"
    wide := true
    edit := (·.edit "pb/pb.go" "// break" unread)
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "that example.test/m/pb in Go module")] },
  { name := "an operation whose name is computed"
    wide := true
    edit := (·.edit "pb/pb.go" "MethodName: \"Check\"" "MethodName: []string{\"Check\"}[0]")
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "every name -> operations of m.Status")] },
  { name := "a function that registers and is stored"
    edit := (·.edit "server/server.go" "wrap.Start(&" "f := wrap.Start; f(&")
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "methods named Check in Go module . -> m.Status/Check")] },
  { name := "a client that sends"
    wide := true
    edit := (·.edit "send/send.go" "// break" unread)
    want := [(("sends", "send.Ask", "m.Status/Check"), "package example.test/m/send ")] },
  { name := "a package that puts functions into another one"
    edit := (·.edit "fill/fill.go" "// break" unread)
    want := [(("can-be", "keep.Box.F", "legs.Kick"), "in Go module ."), (("can-be", "keep.Each(f)", "fill.Give.func1"), "in Go module ."), (("can-be", "keep.Hook", "legs.Jump"), "in Go module ."),
      (("uses", "keep.Made", "legs.Late"), "in Go module ."), (("can-be", "any.(func())", "legs.Lift"), "in Go module ."), (("can-be", "any.(keep.Kind)", "legs.Turn"), "in Go module ."), (("can-be", "fill.kept", "legs.Ask"), "in Go module .")]
    functions := true },
  { name := "a package that gives values to a library"
    edit := (·.edit "lend/lend.go" "// break" unread)
    want := [(("uses", "lend.Lend", "goods.List.Less"), "in Go module ."), (("uses", "lend.Lend", "goods.Text.String"), "in Go module ."),
      (("can-be", "net/http.Handler.ServeHTTP", "goods.Page.ServeHTTP"), "in Go module ."), (("uses", "take.Take", "lend.Loan.Error"), "in Go module .")]
    functions := true },
  { name := "a C header that is not there"
    edit := (·.remove "native/native.h")
    want := [(("uses", "native.Native", "native._Cfunc_one"), "package example.test/m/native ")] },
  { name := "an import that is not there"
    edit := (·.remove "old")
    want := [(("uses", "late.Late", "old.Old.Age"), "what example.test/m/late "),
      (("uses", "both.Both", "old.Old.Stop"), "what example.test/m/both "),
      (("can-be", "api.Runner.Run", "old.Old.Run"), "all of Go -> all of Go")]
    deleted := some "old", open_ := true, wide := true },
  { name := "a type that is made from one that is not there"
    edit := (·.remove "mold")
    want := [(("uses", "shut.Show", "mold.Cast"), "what example.test/m/shut ")]
    deleted := some "mold", open_ := true, wide := true },
  { name := "generated code that nobody has made yet"
    edit := (·.remove "pb")
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "every name -> every name")]
    deleted := some "pb", open_ := true, wide := true }]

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
  deleted : Option String := none

def far : List (List String) := [["far.step", "--back"], ["far.Feet.Walk", "--back"], ["far.Far"]]
def joined : Link := ("can-be", "lib.Runner.Run", "deep.Thing.Run")

def unloaded : List Unloaded := [
  { name := "it requires a module that nobody can fetch and no code imports"
    edit := (·.append "app/go.mod" nowhere)
    -- Links in both directions, through a dot import, `replace`, and next to a file that no build has.
    closed := far ++ [["lib.Help", "--back"], ["app.Start"], ["app.Start", "--back"], ["user.Use"], ["lib.Each"], ["app.Job.Run", "--back"]] },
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
    edit := (·.remove "deep"), deleted := some "deep"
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
    lost := [joined], opened := [["alone.help", "--back"]] },
  { name := "a module that is not in the go.work around it"
    edit := (·.append "alone/go.mod" nowhere)
    closed := [["alone.help", "--back"], ["alone.Alone"], ["lib.Runner.Run"]] }]

def checkUnloaded (reader : FilePath) (p : Project) (cases : List Unloaded) : CheckM Unit := do
  let whole ← readAt reader p.dir
  for k in cases do
    p.case k.name do
      k.edit p
      let broken ← readAt reader p.dir
      let gone := lost whole broken k.deleted
      for l in k.lost do
        expect s!"{l} goes missing" (gone.contains l) s!"{gone}"
        let (rel, a, b) := l
        let (first, last) := if rel == "serves" then (b, a) else (a, b)
        for args in [[first], [last, "--back"]] do
          let r ← p.run (["ask", "--use", "grpc"] ++ args)
          expect s!"{args} is not complete without {l}" (!has r.out "missing: none") r.show
      allUnder whole broken k.deleted
      understood broken
      for args in k.opened do
        let r ← p.run (["ask", "--use", "grpc"] ++ args)
        expect s!"{args} is open" (has r.out "missing: can be") r.show
      for args in k.closed do (← p.run (["ask", "--use", "grpc"] ++ args)).code? 0 s!"{args} is complete"

/-- Without its go.sum, a module is read with the versions of its go.mod from the cache of Go. This is the module that the reader itself needs. -/
def cached (c : Context) (reader : FilePath) : CheckM Unit := do
  let text ← IO.FS.readFile (c.cli / "readers" / "go" / "go.mod")
  let some line := (text.splitOn "\n").find? (has · "golang.org/x/mod v") | throw (.userError "the reader does not need golang.org/x/mod")
  let need := (line.splitOn "//").head!.trimAscii.copy
  let some go := (text.splitOn "\n").find? (·.startsWith "go ") | throw (.userError "the reader does not say its version of Go")
  let sum ← IO.FS.readFile (c.cli / "readers" / "go" / "go.sum")
  let p ← c.project "cached" ([("app/go.mod", s!"module example.test/app\n{go}\nrequire {need}\n"), ("app/go.sum", sum),
    ("app/app.go", "package app\nimport (\n\t\"golang.org/x/mod/semver\"\n\t\"sort\"\n)\nfunc Sort(v []string) { sort.Sort(semver.ByVersion(v)); help() }\nfunc help() {}\n")] ++
    modules.filter fun (f, _) => f.startsWith "far/")
  let whole ← readAt reader p.dir
  let ordinary ← exec (p.dir / "app") "go" #["list", "./..."]
  ordinary.code? 0 "Go loads it with its go.sum"
  expect "the module is whole with its go.sum" whole.holes.isEmpty (whole.holes.head?.elim "" (·.why))
  p.case "a module without its go.sum" do
    p.remove "app/go.sum"
    let broken ← readAt reader p.dir
    expectEq "nothing is missing" ((lost whole broken).length, broken.holes.length) (0, 0)
  p.case "a version that another module needs a newer one of" do
    p.remove "app/go.sum"
    p.write "old/go.mod" s!"module example.test/old\n{go}\nrequire {need}\n"
    p.write "app/go.mod" s!"module example.test/app\n{go}\nrequire golang.org/x/mod v0.1.0\nrequire example.test/old v0.0.0\nreplace example.test/old => ../old\n"
    let r ← p.run ["ask", "app.help", "--back", "--use", "grpc"]
    expect "app.help --back is open" (has r.out "missing: can be") r.show
    (← p.run ["ask", "far.step", "--back", "--use", "grpc"]).code? 0 "far.step --back is complete"

/-- A call that an extension asked for. -/
def wanted (reader : FilePath) (p : Project) : CheckM Unit := do
  let calls (edit : Project → IO Unit) : IO (List String) := do
    edit p
    let out ← must p.dir reader.toString #[(← IO.FS.realPath p.dir).toString, "lib.Help"]
    return (out.splitOn "\n").filter (has · "\"call\":true")
  p.case "a call that an extension asked for" do
    let found ← calls (·.append "app/go.mod" nowhere)
    expect "it is found without a load" (found.any fun l => has l "\"from\":\"app.Start\"") (toString found)
    expect "and none is lost" (!found.any (has · "\"hole\"")) (toString found)
  p.case "a call that an extension asked for, in code that is not found" do
    let found ← calls (·.drop "join/go.mod" "replace third.test/third => ../../third")
    expect "it can be lost" (found.any (has · "\"hole\"")) (toString found)

/-! ### A real repository -/

/-- Break one thing. It gives the folder that is gone, if one is. -/
def breakAt (p : Project) (how : String) : IO (Option String) := do
  match how.splitOn ":" with
  | ["parse", f] =>
    let ls := (← p.read f).splitOn "\n"
    let i := ls.findIdx fun l => ["func ", "type ", "var ", "const "].any fun w => l.startsWith w
    if i == ls.length then throw (.userError s!"{f} has no declaration")
    p.write f ("\n".intercalate (ls.take i ++ [unread] ++ (ls.drop i).map (·.replace "`" "'")))
    return none
  | ["type", f] =>
    let ls := (← p.read f).splitOn "\n"
    let i := ls.findIdx fun l => l.startsWith "type " && l.endsWith " struct {"
    if i == ls.length then throw (.userError s!"{f} has no struct")
    p.write f ("\n".intercalate (ls.set i "type Renamed struct {"))
    return none
  | ["header", f] =>
    let ls := (← p.read f).splitOn "\n"
    let i := ls.findIdx (·.startsWith "package ")
    p.write f ("\n".intercalate (ls.take (i + 1) ++ ["// #include <not_there.h>", "import \"C\""] ++ ls.drop (i + 1)))
    return none
  | ["delete", d] => p.remove d; return some d
  | ["go", d] =>
    let ls := (← p.read s!"{d}/go.mod").splitOn "\n"
    p.write s!"{d}/go.mod" ("\n".intercalate (ls.map fun l => if l.startsWith "go " then "go 1.999.0" else l))
    return none
  | ["pin", d, m] =>
    let ls := (← p.read s!"{d}/go.mod").splitOn "\n"
    let is := fun (l : String) => ["\t", "require "].any fun start => l.startsWith s!"{start}{m} v"
    unless ls.any is do throw (.userError s!"{d}/go.mod does not require {m}")
    p.write s!"{d}/go.mod" ("\n".intercalate (ls.map fun l => if is l then (l.splitOn s!"{m} v").head! ++ s!"{m} v1.999.0" else l))
    return none
  | ["garbage", d] => p.append s!"{d}/go.mod" "\nnonsense (\n"; return none
  | _ => throw (.userError s!"MITOS_GO_BREAK has {how}")

def real (c : Context) (reader : FilePath) (clone : String) : CheckM Unit := do
  let dir := c.tmp / "clone"
  discard <| must c.tmp "git" #["clone", "-q", "--shared", clone, dir.toString]
  let p : Project := ⟨dir, reader⟩
  let whole ← readAt reader dir
  expect "the repository is whole before the break" whole.holes.isEmpty (whole.holes.head?.elim "" fun h => s!"{h.show}: {h.why}")
  for how in (((← IO.getEnv "MITOS_GO_BREAK").getD "").splitOn " ").filter (!·.isEmpty) do
    p.case how do
      let deleted ← breakAt p how
      let broken ← readAt reader dir
      -- Without its go.sum a module can still be read whole, and then nothing is missing.
      expect "the break is seen" (!broken.holes.isEmpty || ["go:", "pin:"].any fun w => how.startsWith w)
      allUnder whole broken deleted
      understood broken
      if let some out ← IO.getEnv "MITOS_GO_OUT" then
        IO.FS.createDirAll out
        let gone := lost whole broken deleted
        let has := gone.map fun l => (l, broken.holes.filter (·.has l))
        let shown := has.map fun ((rel, a, b), hs) => s!"{rel} {a} -> {b}\n" ++ "".intercalate (hs.map (s!"    {·.show}\n"))
        -- How many of the names that a link has at this end are open for it.
        let near (at_ : Hole → End) (of : Link → String) : String :=
          let names := (whole.links.fold (init := (∅ : Std.HashSet (String × String))) fun s l => s.insert (l.1, of l)).toList
          let bare := (broken.holes.map fun h => ((h.rel, (at_ h).show), at_ h)).foldl (init := (∅ : Std.HashMap (String × String) End)) fun m (k, e) => m.insert k e
          let open_ := names.filter fun (rel, n) => bare.toList.any fun ((r, _), e) => r == rel && e.has n
          s!"{open_.length} of {names.length}"
        IO.FS.writeFile (FilePath.mk out / s!"{how.replace "/" "_"}.txt") (
          s!"{how}: {gone.length} of {whole.links.size} links are missing, {(has.filter (·.2.isEmpty)).length} of them under no hole. {broken.holes.length} holes, {broken.text.utf8ByteSize / 1024} KiB\n" ++
          s!"names that can miss a link from them: {near (·.src) (·.2.1)}, and to them: {near (·.dst) (·.2.2)}\n\n" ++
          "\n".intercalate (broken.holes.map fun h => s!"hole {h.show}  ({(h.why.splitOn "\n").headD ""})") ++ "\n\n" ++ "".intercalate shown)

end GoBroken

open GoBroken in
def goBroken : Suite where
  name := "GoBroken"
  run c := do
    let reader := c.tmp / "reader"
    discard <| must (c.cli / "readers" / "go") "go" #["build", "-o", reader.toString, "."]
    if let some clone ← IO.getEnv "MITOS_GO_AT" then return ← real c reader clone
    let p ← c.project "m" GoBroken.files
    let whole ← readAt reader p.dir
    expect "the whole module has no hole" whole.holes.isEmpty (whole.holes.head?.elim "" fun h => s!"{h.show}: {h.why}")
    for l in well do expect s!"{l} is read" (whole.links.contains l)
    for k in cases do
      p.case k.name do
        k.edit p
        let broken ← readAt reader p.dir
        let gone := lost whole broken k.deleted
        for (l, part) in k.want do
          -- Without this, the case would show nothing.
          expect s!"{l} goes missing" (gone.contains l) s!"{gone}"
          let by_ := (broken.holes.filter fun h => h.has l && h.ofFunctions == k.functions).map (·.show)
          expect s!"{l} is under a hole of {part}, and of nothing else" (!by_.isEmpty && by_.all (has · part)) ("\n".intercalate by_)
          -- The same through the program, from both ends of the link. An operation leads to what serves it.
          let (rel, a, b) := l
          let (first, last) := if rel == "serves" then (b, a) else (a, b)
          for args in [[first], [last, "--back"]] do
            let r ← p.run (["ask", "--use", "grpc"] ++ args)
            expect s!"{args} is not complete without {l}" (!has r.out "missing: none") r.show
        allUnder whole broken k.deleted
        for l in well do
          expect s!"{l} is still read" (broken.links.contains l)
          unless k.open_ && l.1 == "can-be" do
            let by_ := broken.holes.filter (·.has l)
            expect s!"no hole has {l}" by_.isEmpty ("\n".intercalate (by_.map (·.show)))
        unless k.wide do
          for args in [["well.Well"], ["well.Tell"], ["well.sleep", "--back"], ["well.Bed.Rest", "--back"], ["m.Other/Hear", "--back"]] do
            (← p.run (["ask", "--use", "grpc"] ++ args)).code? 0 s!"{args} is complete"
        understood broken
    -- What `third` is made of is not in the repository.
    for (f, t) in third do (⟨c.tmp / "third", reader⟩ : Project).write f t
    let p ← c.project "modules" modules
    let w ← readAt reader p.dir
    expect "the modules have no hole" w.holes.isEmpty (w.holes.head?.elim "" fun h => s!"{h.show}: {h.why}")
    checkUnloaded reader p unloaded
    wanted reader p
    checkUnloaded reader (← c.project "workspace" workspace) inWorkspace
    cached c reader

end CliTest.Suite
