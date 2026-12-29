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

The same check runs on a real repository, with one break for each word:

    MITOS_GO_AT=<clone> MITOS_GO_BREAK="parse:a/b.go type:a/b.go header:a/c.go delete:a/d" MITOS_GO_OUT=<folder> \
      lake --dir cli test -- GoBroken

`parse` makes the rest of a file unreadable, `type` gives its first struct another name, `header` gives it a C header that is not there, and `delete` removes a
folder, so that its importers have an import that is not there. The clone is not changed. `MITOS_GO_OUT` gets a file for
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
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    let j ← IO.ofExcept (Json.parse l)
    let get (k : String) := (j.getObjValAs? String k).toOption
    let set (k : String) := (j.getObjValAs? (Array String) k).toOption.map (Std.HashSet.ofArray ·)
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
  return ⟨text, links, holes.toList⟩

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
  match Cli.Found.parse "go" ["uses", "can-be", "takes", "sends", "serves"] o.text with
  | .ok f => expectEq "the program finds each hole" f.holes.length o.holes.length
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
      -- Only this package calls it, so nothing else shows that it can be this method.
      (("can-be", "api.Walker.Walk", "feet.Feet.Walk"), "that example.test/m/run in Go module . can call"),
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
      (("can-be", "api.Runner.Run", "old.Old.Run"), "every name -> every name")]
    deleted := some "old", open_ := true, wide := true },
  { name := "generated code that nobody has made yet"
    edit := (·.remove "pb")
    want := [(("serves", "handler.Status.Check", "m.Status/Check"), "every name -> every name")]
    deleted := some "pb", open_ := true, wide := true }]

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
      expect "the break is seen" (!broken.holes.isEmpty)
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
            expect s!"{args} is not complete without {l}" (r.code != 0 && !has r.out "COMPLETE") r.show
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

end CliTest.Suite
