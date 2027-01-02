module

public import CliTest.Kit
public import CliTest.Suite.Grpc
public import Cli.Reader
public import Cli.Assemble

public section

/-! The lines that a reader prints. One that is not understood is an error, since a lost line would be a lost link. -/

namespace CliTest.Suite
open Cli Mitos

/-- A `go` that takes its time and then builds the real reader, in the folder `bin`. While it builds, the program is there and not whole. It writes to `log` that it built, and the
reader that it did run. `real` is the Go of this computer. -/
private def slowGo (log bin : System.FilePath) (real : String) : String :=
  "\n".intercalate ["#!/bin/sh", s!"[ \"$1\" = build ] || exec '{real}' \"$@\"",
    -- The parser of `mitos show` is another program in Go. It says which language has the name.
    s!"case $PWD in */show-*) exec env -u GOTOOLCHAIN '{real}' \"$@\" ;; esac", s!"echo build >> '{log}'",
    "printf '#!/bin/sh\\nexit 9\\n' > reader", "chmod +x reader", "sleep 1", s!"env -u GOTOOLCHAIN '{real}' build -o '{bin}/real' . || exit 1",
    "cat > whole <<'END'", "#!/bin/sh", s!"echo read >> '{log}'", "sleep 1", s!"exec '{bin}/real' \"$@\"", "END", "chmod +x whole", "mv whole reader", ""]

/-- Questions of several agents, when nothing is built or read yet. -/
private def atOnce (c : Context) : CheckM Unit := do
  let p ← c.project "once" [("go.mod", "module x\n\ngo 1.24\n"), ("p/p.go", "package p\n\nfunc main() {}\n\nfunc other() {}\n")]
  let bin := c.tmp / "slow"
  -- Not beside the project: a new file in the folder above it counts as an edit while the reader ran, and then nothing is kept.
  let log := bin / "log"
  IO.FS.createDirAll bin
  IO.FS.writeFile (bin / "go") (slowGo log bin (← must c.tmp "sh" #["-c", "command -v go"]).trimAscii.copy)
  discard <| must bin "chmod" #["+x", "go"]
  let path := (← IO.getEnv "PATH").getD ""
  let ask (name cache : String) := exec p.dir "env"
    #[s!"PATH={bin}:{path}", s!"XDG_CACHE_HOME={bin / cache}", p.mitos.toString, "ask", name, "--use", "grpc"]
  p.case "six questions at once" do
    let tasks ← (List.range 6).mapM fun i => IO.asTask (ask (if i % 2 == 0 then "p.main" else "p.other") "once-cache") .dedicated
    for t in tasks do
      let r ← IO.ofExcept t.get
      r.whole; r.says ["missing: none"]; r.silent "nothing is named"; r.silent "failed"
    expectEq "one of them builds and reads, and the others wait for it" (← IO.FS.readFile log) "build\nread\n"
    let left := (← (p.dir / ".mitos").walkDir).filter fun f => (f.fileName.getD "").startsWith "tmp-"
    expectEq "no temporary file is left" left #[]
  p.case "an answer that cannot be kept" do
    IO.FS.removeDirAll (p.dir / ".mitos")
    -- A file in the place of the folder stops root too, and a folder without rights does not.
    p.write ".mitos" ""
    let r ← ask "p.main" "once-cache"
    r.whole; r.says ["missing: none", "could not be kept"]

/-- Two types with one interface go to a library. The order of the functions that give them away decides nothing. -/
private def sameOrder (c : Context) : CheckM Unit := do
  let start := "package v\n\nimport \"io\"\n\ntype A interface{ Read(p []byte) (int, error) }\ntype B A\n\ntype T struct{}\n\nfunc (T) Read(p []byte) (int, error) { return 0, io.EOF }\n\n"
  let uses := ["func UseA(a A) { io.Copy(io.Discard, a) }\n", "func UseB(b B) { io.Copy(io.Discard, b) }\n"]
  let mut outs := #[]
  for (i, uses) in [(0, uses), (1, uses.reverse)] do
    let p ← c.project s!"order{i}" [("go.mod", "module v\n\ngo 1.24\n"), ("v.go", start ++ String.join uses)]
    outs := outs.push (← ["v.UseA", "v.UseB"].mapM fun n => return (← reached (← p.answer 0 ["ask", n, "--use", "grpc"])))
  expectEq "both orders reach the same" outs[0]! outs[1]!

/-- The modules of a go.work are loaded at once. Each has its own links and its own holes all the same, also if another one is broken. -/
private def oneWorkspace (c : Context) : CheckM Unit := do
  let mod (name : String) := s!"module {name}\ngo 1.24\n"
  let p ← c.project "workspace" [("go.work", "go 1.24\nuse (\n\t./a\n\t./b\n)\n"), ("a/go.mod", mod "a"), ("a/a.go", "package a\n\nfunc F() {}\n\nfunc G() { F() }\n"),
    ("b/go.mod", mod "b"), ("b/b.go", "package b\n\nimport \"a\"\n\nfunc B() { a.F() }\n"), ("alone/go.mod", mod "alone"), ("alone/c.go", "package alone\n\nfunc A() { C() }\n\nfunc C() {}\n")]
  p.case "the tests of a module, for direct uses" do
    p.write "b/b_test.go" "package b\n\nimport (\n\t\"a\"\n\t\"testing\"\n)\n\nfunc TestB(t *testing.T) { a.F(); B() }\n"
    let r ← p.run ["uses", "a.F", "--use", "grpc"]; r.says ["func G()", "func B()", "func TestB("]
    let r ← p.run ["uses", "b.B", "--use", "grpc"]; r.says ["func TestB("]
  p.case "a test that lacks a package leaves out only the tests of its module" do
    p.write "b/b_test.go" "package b\n\nimport _ \"example.com/nowhere\"\n\nimport \"testing\"\n\nfunc TestB(t *testing.T) { B() }\n"
    p.write "a/a_test.go" "package a\n\nimport \"testing\"\n\nfunc TestA(t *testing.T) { F() }\n"
    let r ← p.run ["uses", "a.F", "--use", "grpc"]; r.says ["func G()", "func B()", "func TestA("]
  p.case "both modules, and one that the go.work does not use" do
    let r ← p.run ["uses", "a.F", "--use", "grpc"]; r.code? 0; r.says ["func G()", "func B()"]
    let r ← p.run ["uses", "alone.C", "--use", "grpc"]; r.code? 0; r.says ["func A()"]
  p.case "a module that does not compile" do
    p.append "b/b.go" "func D() { missing() }\n"
    let r ← p.run ["uses", "a.F", "--use", "grpc"]; r.code? 0; r.says ["func G()", "func B()", "missing: can be, for this reason", "b does not compile"]
    let r ← p.run ["uses", "alone.C", "--use", "grpc"]; r.code? 0; r.says ["func A()"]
  p.case "a go.mod that cannot be read" do
    p.append "b/go.mod" "require (\n"
    let r ← p.run ["uses", "a.F", "--use", "grpc"]; r.code? 0; r.says ["func G()", "missing: can be", "b/go.mod could not be loaded", "b/b.go:5  func B() { a.F() }"]

/-- After an update of Go the reader is built again, since one that an older Go built refuses newer code. -/
private def newGo (c : Context) : CheckM Unit := do
  let real := (← must c.tmp "sh" #["-c", "command -v go"]).trimAscii.copy
  let p ← c.project "newgo" [("go.mod", "module x\n\ngo 1.24\n"), ("p/p.go", "package p\n\nfunc main() {}\n")]
  let bin := c.tmp / "newgo-bin"
  let log := bin / "log" -- not beside the project, as above
  IO.FS.createDirAll bin
  let go (version : String) := do
    IO.FS.writeFile (bin / "go") (s!"#!/bin/sh\nif [ \"$*\" = version ]; then echo 'go version {version} linux/amd64'; exit; fi\n" ++ (slowGo log bin real).replace "echo build" "echo build $GOTOOLCHAIN" |>.replace "sleep 1" ":")
    discard <| must bin "chmod" #["+x", "go"]
  let path := (← IO.getEnv "PATH").getD ""
  let ask : CheckM Unit := do
    -- What was kept is still right. So it goes, and the reader has to run.
    if ← (p.dir / ".mitos").pathExists then IO.FS.removeDirAll (p.dir / ".mitos")
    let r ← exec p.dir "env" #["-u", "GOTOOLCHAIN", s!"PATH={bin}:{path}", s!"XDG_CACHE_HOME={bin / "cache"}", p.mitos.toString, "ask", "p.main", "--use", "grpc"]
    r.code? 0
  p.case "an update of Go" do
    go "go1.90.1"; ask; ask
    go "go1.91.0"; ask
    expectEq "one build for each Go, with this Go or a newer one" (← IO.FS.readFile log) "build go1.90.1+auto\nread\nread\nbuild go1.91.0+auto\nread\n"

/-- Code that is not in the Git tree of the repository. An edit there has to count too. -/
private def notInTheTree (c : Context) : CheckM Unit := do
  let one := "package lib\n\nfunc Run(v interface{ A() }) { v.A() }\n"
  let two := "package lib\n\nfunc Run(v interface{ A(); B() }) { v.A(); v.B() }\n"
  let mod := "module x\ngo 1.24\nrequire lib v0.0.0\nreplace lib => "
  let main := "package main\n\nimport \"lib\"\n\ntype V struct{}\n\nfunc (V) A() {}\nfunc (V) B() {}\n\nfunc main() { lib.Run(V{}) }\n"
  -- `edit` changes the library. Then it calls `B` too.
  let sees (p : Project) (name : String) (edit : IO Unit) : CheckM Unit := do
    let reaches (r : Ran) (b : Bool) := do
      r.whole; r.says ["missing: none", "x.V.A"]
      expect s!"{if b then "leads" else "does not lead"} to B" (has r.out "x.V.B" == b) r.show
    group name do
      reaches (← p.run ["ask", "x.main", "--use", "grpc"]) false
      edit
      reaches (← p.run ["ask", "x.main", "--use", "grpc"]) true
  let p ← c.project "ignored" [(".gitignore", "gen/\n"), ("go.mod", mod ++ "./gen\n"), ("main.go", main)]
  p.write "gen/go.mod" "module lib\ngo 1.24\n"
  p.write "gen/lib.go" one
  sees p "an ignored file" (p.write "gen/lib.go" two)
  let far ← c.project "far" [("go.mod", "module lib\ngo 1.24\n"), ("lib.go", one)]
  let p ← c.project "near" [("go.mod", mod ++ "../far // beside it\n"), ("main.go", main)]
  sees p "a folder outside" (far.write "lib.go" two)
  far.write "lib.go" one
  let p ← c.project "above" [("go.mod", mod ++ "./sub\n"), ("main.go", main)]
  discard <| p.git #["-c", "protocol.file.allow=always", "submodule", "--quiet", "add", (c.tmp / "far").toString, "sub"]
  p.commit
  sees p "a submodule" (p.write "sub/lib.go" two)
  -- The `go.work` is in the folder above the repository, and only it says where the library is.
  let work := c.tmp / "work"
  let p ← c.project "work/app" [("go.mod", "module x\ngo 1.24\nrequire lib v0.0.0\n"), ("main.go", main)]
  let beside ← c.project "work/one" [("go.mod", "module lib\ngo 1.24\n"), ("lib.go", one)]
  IO.FS.writeFile (work / "go.work") "go 1.24\nuse (\n\t./app\n\t./one\n)\n"
  sees p "a folder of a go.work above" (beside.write "lib.go" two)

/-- One edit after the other. After each one the answer is the one that a reader gives that knows nothing of before, and `again` says whether it had to read. -/
private def edits (p : Project) (reader : String) (ask : List String) (all : List (String × Bool × IO Unit)) (env : List String := []) : CheckM Unit := do
  let run : IO Ran := do
    let r ← exec p.dir "env" (env ++ p.mitos.toString :: ask).toArray
    return { r with command := " ".intercalate ("mitos" :: ask) }
  -- Each read writes the shelf of its reader again.
  let written : IO (Option (String × IO.FS.SystemTime)) := do
    let some e := (← (p.dir / ".mitos").readDir).find? (·.fileName.startsWith s!"{reader}-") | return none
    return some (e.fileName, (← (e.path / "shelf").metadata).modified)
  let mut last ← run
  for (name, again, edit) in all do
    let before ← written
    edit
    -- What is written in the same moment as a reading begins is never kept.
    IO.sleep 30
    let r ← run
    expect s!"{name}: {if again then "it reads again" else "it reads nothing"}" (((← written) != before) == again) r.show
    if again then expect s!"{name}: the edit matters" (r.out != last.out) s!"{last.show}\n{r.show}"
    IO.FS.removeDirAll (p.dir / ".mitos")
    let fresh ← run
    expect s!"{name}: the answer is the one of a new read" (r.code == fresh.code && r.out == fresh.out) s!"{r.show}\nand a new read says\n{fresh.show}"
    last := fresh

/-- What Go asks the disk, and each thing that can change under it (#1957). -/
private def askedByGo (c : Context) : CheckM Unit := do
  let far := c.tmp / "far-go"
  IO.FS.createDirAll (far / "d")
  IO.FS.writeFile (far / "d/d.go") "package d\n\nfunc D() {}\n"
  let p ← c.project "asked-go" [("go.mod", "module x\ngo 1.24\n"), ("README.md", "x\n"), ("web/a.ts", "export const a = 1;\n"), ("f/f.go", "package f\n\nfunc F() {}\n"),
    ("z/z.go", "package z\n\nimport \"x/d\"\n\nfunc Z() { d.D() }\n"), ("z/tagged.go", "//go:build special\n\npackage z\n\nimport \"x/f\"\n\nfunc init() { f.F() }\n\nfunc T() { f.F() }\n"),
    (".gitignore", "hidden.go\n")]
  discard <| must p.dir "ln" #["-s", (far / "d").toString, "d"]
  p.commit
  let config := c.tmp / "goenv"
  IO.FS.writeFile config ""
  let uses := " import \"x/f\"\n\n"
  edits p "go" ["uses", "f.F", "--use", "grpc"] (env := [s!"GOENV={config}"]) [
    ("nothing", false, pure ()),
    ("a README", false, p.append "README.md" "y\n"),
    ("a new README", false, p.write "f/README.md" "y\n"),
    ("a file of another language", false, p.append "web/a.ts" "export const b = 2;\n"),
    ("a file behind a link to outside", true, IO.FS.writeFile (far / "d/d.go") ("package d\n\n" ++ uses ++ "func D() { f.F() }\n")),
    ("a new file behind that link", true, IO.FS.writeFile (far / "d/e.go") ("package d\n\n" ++ uses ++ "func E() { f.F() }\n")),
    ("a file that goes", true, IO.FS.removeFile (far / "d/e.go")),
    ("a new file that Git ignores", true, p.write "z/hidden.go" ("package z\n\n" ++ uses ++ "func H() { f.F() }\n")),
    ("a new folder", true, p.write "new/new.go" ("package new\n\n" ++ uses ++ "func N() { f.F() }\n")),
    ("a setting of Go", true, IO.FS.writeFile config "GOFLAGS=-tags=special\n"),
    ("a new test", true, p.write "z/z_test.go" "package z\n\nimport (\n\t\"testing\"\n\t\"x/f\"\n)\n\nfunc TestF(t *testing.T) { f.F() }\n"),
    ("a function in assembly", true, do
      p.write "z/asm.go" "package z\n\nfunc Asm()\n"
      p.write "z/asm.s" "TEXT ·Asm(SB), 0, $0-0\n\tCALL x∕f·F(SB)\n\tRET\n"),
    ("an edit in assembly", true, p.write "z/asm.s" "TEXT ·Asm(SB), 0, $0-0\n\tRET\n")]
  -- Git then counts one more module, which Go reads by itself.
  p.write "other/go.mod" "module other\ngo 1.24\n"
  p.write "other/o.go" "package other\n\nfunc F() {}\n"
  edits p "go" ["uses", "F", "--use", "grpc"] (env := [s!"GOENV={config}"]) [
    ("a file that Git ignores from now on", true, p.write ".git/info/exclude" "other/\n")]
  let p ← c.project "asked-replace/app" [("go.mod", "module x\n\ngo 1.24\n\nrequire ex.test/lib v1.0.0\n\nreplace ex.test/lib => ../lib\n"),
    ("a.go", "package x\n\nimport \"ex.test/lib\"\n\nfunc A() { lib.Go() }\n")]
  edits p "go" ["ask", "x.A", "--use", "grpc"] [
    ("the folder of a `replace` that was not there", true, do
      IO.FS.createDirAll (c.tmp / "asked-replace/lib")
      IO.FS.writeFile (c.tmp / "asked-replace/lib/go.mod") "module ex.test/lib\n\ngo 1.24\n"
      IO.FS.writeFile (c.tmp / "asked-replace/lib/l.go") "package lib\n\nfunc Go() {}\n")]
  -- No file of a unit that stays changes here, but what it imports comes from somewhere else, or has another text.
  let z (body : String) := "package z\n\nimport \"io\"\n\nvar W io.Writer\n\nfunc Run(x any) { " ++ body ++ " }\n"
  let p ← c.project "asked-vendor" [("go.mod", "module x\n\ngo 1.24\n\nrequire example.com/z v1.0.0\n"), ("vendor/modules.txt", "# example.com/z v1.0.0\n## explicit; go 1.24\nexample.com/z\n"),
    ("vendor/example.com/z/z.go", z ""), ("a.go", "package x\n\nimport \"example.com/z\"\n\ntype T struct{}\n\nfunc (T) Zip() { target() }\n\nfunc target() {}\n\nfunc a() { z.Run(T{}) }\n\nfunc init() { a() }\n")]
  edits p "go" ["ask", "x.a", "--to", "x.target", "--use", "grpc"] [
    ("an edit in `vendor`", true, p.write "vendor/example.com/z/z.go" (z "x.(interface{ Zip() }).Zip()"))]
  let lib (body : String) := "package lib\n\nfunc Run(f func()) { " ++ body ++ " }\n"
  let mod (to : String) := "module x\n\ngo 1.24\n\nrequire ex.test/lib v0.0.0\n\nreplace ex.test/lib => " ++ to ++ "\n"
  let p ← c.project "asked-two" [("go.mod", mod "./one"), ("one/go.mod", "module ex.test/lib\n\ngo 1.24\n"), ("one/l.go", lib "f()"), ("two/go.mod", "module ex.test/lib\n\ngo 1.24\n"), ("two/l.go", lib ""),
    ("a.go", "package x\n\nimport \"ex.test/lib\"\n\nfunc A() { lib.Run(F) }\n\nfunc F() {}\n")]
  let r ← p.run ["ask", "x.A", "--use", "grpc"]; r.code? 0; r.says ["ex.test/lib is also in this folder, for another module, and only one was read"]
  p.write "two/go.mod" "module two\n\ngo 1.24\n"
  edits p "go" ["ask", "x.A", "--use", "grpc"] [
    ("the two folders have their names the other way round", true, do
      p.write "one/go.mod" "module two\n\ngo 1.24\n"
      p.write "two/go.mod" "module ex.test/lib\n\ngo 1.24\n"
      p.write "go.mod" (mod "./two"))]

/-- The same for TypeScript, which asks Node for each file that it looks for. -/
private def askedByTypeScript (c : Context) : CheckM Unit := do
  let far := c.tmp / "far-ts"
  IO.FS.createDirAll far
  IO.FS.writeFile (far / "l.ts") "import { f } from \"./a\";\nexport function l() { f(); }\n"
  let p ← c.project "asked/ts" [("README.md", "x\n"), ("go/a.go", "package a\n"), (".gitignore", "base.json\nnode_modules/\nhidden/\n"), ("tsconfig.json", "{ \"extends\": \"./base.json\", \"include\": [\"src\", \"hidden\"] }\n"),
    ("src/a.ts", "export function f() {}\n"), ("src/b.ts", "export function f() {}\n"), ("src/use.ts", "import { f } from \"to\";\nexport function use() { f(); }\n"),
    ("src/dir/index.ts", "export { f } from \"../a\";\n"), ("src/near.ts", "import { f } from \"./dir\";\nexport function near() { f(); }\n"),
    ("src/lib.ts", "import { run } from \"lib\";\nimport { f } from \"./a\";\nexport const lib = run({ f });\nexport function called() { lib.f(); }\n")]
  let base (to : String) := p.write "base.json" ("{ \"compilerOptions\": { \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"to\": [\"./src/" ++ to ++ "\"] } } }\n")
  base "b"
  p.write "node_modules/lib/package.json" "{ \"name\": \"lib\", \"types\": \"index.d.ts\" }\n"
  p.write "node_modules/lib/index.d.ts" "export function run<T>(x: T): { f(): void };\n"
  discard <| must p.dir "ln" #["-s", (far / "l.ts").toString, "src/l.ts"]
  p.commit
  edits p "ts" ["uses", "a.f", "--use", "grpc"] [
    ("nothing", false, pure ()),
    ("a README", false, p.append "README.md" "y\n"),
    ("a new README", false, p.write "src/README.md" "y\n"),
    ("a file in Go", false, p.append "go/a.go" "\nfunc A() {}\n"),
    ("a file behind a link to outside", true, IO.FS.writeFile (far / "l.ts") "import { f } from \"./a\";\nexport function n() { f(); }\n"),
    ("a base of the settings that Git ignores", true, base "a"),
    ("a new file that is found first", true, p.write "src/dir.ts" "export { f } from \"./b\";\n"),
    ("a new file that Git ignores", true, p.write "hidden/h.ts" "import { f } from \"../src/a\";\nexport function h() { f(); }\n"),
    ("a file that goes", true, p.remove "src/dir.ts"),
    ("an edited package", true, p.write "node_modules/lib/index.d.ts" "export function run(x: unknown): any;\n")]

/-- And for Lean, whose reader asks for what Lake built. -/
private def askedByLean (c : Context) : CheckM Unit := do
  let toolchain ← IO.FS.readFile (c.cli / "lean-toolchain")
  let p ← c.project "asked-lean" [("lean-toolchain", toolchain), ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n"), (".gitignore", ".lake/\n*.log\ngen/\n"),
    ("README.md", "x\n"), ("Toy/A.lean", "def two := 2\n"), ("Toy/B.lean", "import Toy.A\ndef four := two + two\n")]
  let build := discard <| must p.dir "lake" #["build"]
  build
  p.commit
  edits p "lean" ["uses", "two", "--use", "lean"] [
    ("nothing", false, pure ()),
    ("a README", false, p.append "README.md" "y\n"),
    ("a new file of another language", false, p.write "a.go" "package a\n"),
    ("a new file that Git ignores", false, p.write "x.log" "x\n"),
    ("an edit", true, p.append "Toy/B.lean" "def six := four + two\n"),
    ("its build", true, build),
    ("a new file", true, do p.write "Toy/C.lean" "import Toy.A\ndef eight := two\n"; build),
    ("a build that is gone", true, p.remove ".lake/build/lib/lean/Toy/C.olean")]

/-- A read without a question would make an old answer possible, and nobody would see it. So all of Lean's go through one file, and TypeScript's through the one
that stands in front of Node. Go does not say what it reads, so each place where the reader itself looks at the disk is listed here with the reason why
it is asked for (`asked` and `modules` in `index.go`). A new one fails until somebody looks. -/
private def noOtherWay (c : Context) : CheckM Unit := do
  let texts (folder ending : String) : IO (List (String × String)) := do
    let es := (← (c.cli / "readers" / folder).readDir).toList.filter (·.fileName.endsWith ending)
    es.mapM fun e => return (e.fileName, ← IO.FS.readFile e.path)
  let ways (words : List String) (text : String) := (text.splitOn "\n").filter fun l => !l.trimAscii.startsWith "//" && words.any (CliTest.has l ·)
  -- A name in a list reads nothing, and neither does the end of the program.
  let words (text : String) := (text.replace "``IO.FS." "").replace "IO.Process.exit" ""
  for (f, text) in ← texts "lean" ".lean" do unless f == "Disk.lean" do
    expectEq s!"readers/lean/{f} reads through Disk.lean" (ways ["IO.FS.", "pathExists", "IO.Process", "readDir", "isDir", "etadata", "realPath"] (words text) |>.filter (!CliTest.has · "IO.FS.Stream")) []
  for (f, text) in ← texts "ts" ".ts" do unless ["files.ts", "start.ts", "reader.test.ts"].contains f do
    expectEq s!"readers/ts/{f} reads through files.ts" (ways ["child_process", "node:fs/promises", "process.env", "fetch("] text) []
  let known : List (String × Nat × String) := [
    ("index.go", 17, "`go env` once more, go.mod, go.sum and go.work, the list of each go.mod from Git, a folder that `walked` looks through, `go list`, the files of a unit for their words, the head of
      a file that a tool wrote, and the folder of a `replace` (the cases in `askedByGo` are about the last two)"),
    ("leftout.go", 1, "a file that a build tag leaves out, which `asked` has"),
    ("speaks.go", 1, "the source of libraries that are not read, as in `libs.go`"),
    ("libs.go", 3, "the source of libraries, for which the list of them stands (`libWord`), also once more for one that somebody can edit, and `go list` once more"),
    ("linked.go", 1, "assembly of a package"),
    ("read.go", 3, "`go list` once more, and the size of a file that is read"),
    ("unread.go", 3, "the files of a module that Go does not load")]
  for (f, text) in ← texts "go" ".go" do
    let found := (ways ["os.Read", "os.Open", "os.Stat", "os.Lstat", "exec.Command", "filepath.Walk", "filepath.Glob", "filepath.EvalSymlinks", "parser.ParseFile(token", "packages.Load("] text).length
    expectEq s!"readers/go/{f}: each look at the disk has a question, see `noOtherWay`" found ((known.find? (·.1 == f)).elim 0 (·.2.1))

/-- What was kept lost a line, or a part of one. The answer is the same, since the file is read again. -/
private def damaged (c : Context) : CheckM Unit := do
  let p ← c.project "damaged" [("go.mod", "module x\ngo 1.24\n"), ("a.go", "package x\n\nfunc A() { B() }\n\nfunc B() {}\n\nfunc C() { B() }\n")]
  let ask := p.run ["uses", "x.B", "--use", "grpc"]
  let good ← ask
  good.code? 0; good.says ["x.A", "x.C"]
  let kept ← (← (p.dir / ".mitos").walkDir).filterM fun f => return !(← f.isDir) && !((f.fileName.getD "").startsWith "lock-") && f.fileName != some ".gitignore"
  -- The list of the units, each unit, and what was found of them.
  let facts := kept.filter fun f => f.parent == some (p.dir / ".mitos")
  expect "each kind is kept" (kept.size > 2 && facts.size == 1 && kept.any (·.fileName == some "shelf"))
  for file in kept do group (if facts.contains file then "what was found" else if file.fileName == some "shelf" then "the shelf" else "a unit") do
    let bytes ← IO.FS.readBinFile file
    let damage (name : String) (bad : ByteArray) : CheckM Unit := group name do
      IO.FS.writeBinFile file bad
      -- A unit is only read if what was found of them is not there.
      unless facts.contains file do for f in facts do if ← f.pathExists then IO.FS.removeFile f
      let r ← ask
      expectEq "the answer" (r.code, r.out) (good.code, good.out)
      expect "it is whole again" ((← IO.FS.readBinFile file) == bytes)
    damage "an empty file" .empty
    damage "a file that was cut" (bytes.extract 0 (bytes.size / 2))
    damage "one changed byte" (bytes.set! (bytes.size / 2) (bytes.get! (bytes.size / 2) ^^^ 1))
    damage "a missing part" (bytes.extract 0 (bytes.size / 2) ++ bytes.extract (bytes.size / 2 + 5) bytes.size)

/-- A place is a path and a line, but a reader can print any text. The table gives each fact back as it was. -/
private def table : CheckM Unit := do
  let places := ["a.go:1", "a.go:300", "a.go", "", "a:b.go:07", "C:/é/x.go:12", ":", "a.go:0"]
  let big := String.join (List.replicate 40000 "long ")
  let facts : List Fact := places.map (fun at_ => .link "u" ⟨"uses", "a", "b", at_⟩) ++
    [.hole "u" ⟨"uses", .any, .group "g", big⟩, .hole "u" ⟨"uses", .name "a", .name "", "why"⟩, .read "u" "uses" "Go", .name "u" "uses" "a" none none true none,
      .name "u" "uses" "a" (some "a.go") (some "note") false (some ⟨"a", "a.go", 1, 70000, "00ff"⟩), .call "{\"call\":true}", .lostCall "b" "why", .apart "why" ["a", "b"],
      .files ["a.go", "b.go"], .program "cmd/a" ["uses"] ["b"],
      .group { name := "g", under := some ["a/b", "c"], files := some [], registered := true, names := none, words := some ["x"], loosely := true, of := some "h" }]
  let asked : List (Question × UInt64) := [(.file "a", 0), (.there "/b", 18446744073709551615), (.folder "." [".go", ""], 300), (.real "a", 1), (.variable "GO", 2), (.command ["git", "x"] "c", 3)]
  let all : Snapshot := { asked, facts := facts ++ [.asked (some "u") (.file "a"), .asked none (.there "b")] }
  let kept := all.save
  expect "each fact comes back" (Snapshot.load kept == some all)
  expect "a file without facts" (Snapshot.load ({ facts := [] } : Snapshot).save == some { facts := [] })
  expect "every cut is noticed" ((List.range 400).all fun k => (Snapshot.load (kept.extract 0 k)).isNone && (Snapshot.load (kept.extract 0 (kept.size - 1 - k))).isNone)
  expect "a table with something behind it" (Snapshot.load (Sealed.close ((kept.extract 16 kept.size).push 0))).isNone

/-- The reader reads a file that then goes back to what it was. What it read is no answer, and is not kept (`Speak.edits`). -/
private def editedWhileItReads (c : Context) : CheckM Unit := do
  let less := "package x\n\nfunc A() {}\n\nfunc B() {}\n"
  let p ← c.project "race" [("go.mod", "module x\n\ngo 1.24\n"), ("a.go", less.replace "A() {}" "A() { B() }")]
  p.write ".git/less" less
  let bin := c.tmp / "race-bin"
  IO.FS.createDirAll bin
  let real := (← must c.tmp "sh" #["-c", "command -v go"]).trimAscii
  IO.FS.writeFile (bin / "go") ("\n".intercalate ["#!/bin/sh", s!"[ \"$1\" = build ] || exec '{real}' \"$@\"", s!"'{real}' build -o '{bin}/real' . || exit 1",
    s!"printf '#!/bin/sh\\nexec \"%s\" --reader edits \"%s\" \"$@\"\\n' '{← IO.appPath}' '{bin}/real' > reader", "chmod +x reader", ""])
  discard <| must bin "chmod" #["+x", "go"]
  let path := (← IO.getEnv "PATH").getD ""
  let ask := exec p.dir "env" #[s!"PATH={bin}:{path}", s!"XDG_CACHE_HOME={bin / "cache"}", p.mitos.toString, "ask", "x.A", "--use", "grpc"]
  group "an edit while the reader runs" do
    -- The first reading saw the other text, so the file is read once more.
    let r ← ask; r.code? 0; r.says ["x.B"]; r.silent "reach: nothing"
    expectEq "the file is what it was" (← IO.FS.readFile (p.dir / "a.go")) (less.replace "A() {}" "A() { B() }")
    let r ← ask; r.code? 0; r.says ["x.B"]; r.silent "reach: nothing"

private def link := "{\"unit\":\"u\",\"rel\":\"r\",\"from\":\"a\",\"to\":\"b\",\"at\":\"f.go:7\"}\n"
private def hole := "{\"unit\":\"u\",\"rel\":\"r\",\"hole\":\"why\",\"from\":\"a\"}\n"
private def done := "{\"unit\":\"u\",\"rel\":\"r\",\"reader\":\"tool 1\",\"read\":true}\n"

private def parse := Found.parse "go" ["r"]

private def refused (name text why : String) : CheckM Unit :=
  match parse text with
  | .ok _ => expect name false "it was accepted"
  | .error e => expect name (has e why) s!"no \"{why}\" in: {e}"

/-- Go's own source is in GOROOT, and code there is a library for everybody else. Its bodies are read all the same. Here GOMODCACHE stands
for GOROOT, since the reader treats both alike and a GOROOT needs a whole Go. -/
private def inAFolderOfGo (c : Context) : CheckM Unit := do
  let code := "package main\n\nfunc main() { start() }\nfunc start() { target() }\nfunc target() {}\nfunc other() {}\n"
  let p ← c.project "ofgo/app" [("go.mod", "module x\ngo 1.24\n"), ("main.go", code)]
  discard <| p.run ["ask", "x.main", "--use", "grpc"] -- builds the reader with the real folder
  IO.FS.removeDirAll (p.dir / ".mitos")
  let ask (to : String) := exec p.dir "env" #[s!"GOMODCACHE={c.tmp / "ofgo"}", p.mitos.toString, "ask", "x.main", "--to", to, "--use", "grpc"]
  group "a repository in a folder where Go keeps libraries" do
    let r ← ask "x.target"; r.code? 0; r.says ["? yes"]
    let r ← ask "x.other"; r.code? 0; r.says ["? no"]

/-- Two methods of interfaces that can be each other have two places for one link. Go keeps them in no order. -/
private def samePlace (c : Context) : CheckM Unit := do
  let code := (List.range 20).map fun i => s!"type A{i} interface \{ M{i}(fs ...func()) }\ntype B{i} interface \{ M{i}(fs ...func()) }\n" ++
    s!"type C{i} struct \{ A{i} }\ntype D{i} struct \{ B{i} }\nfunc Run{i}(a A{i}, b B{i}) \{ a.M{i}(f); b.M{i}(f) }\n"
  let mut outs := #[]
  for i in [0, 1] do
    let p ← c.project s!"place{i}" [("go.mod", "module example.test/v\n\ngo 1.24\n"), ("v.go", "package v\n\nfunc f() {}\n" ++ String.join code)]
    outs := outs.push (← (List.range 20).mapM fun i => return (← p.answer 0 ["ask", s!"code:v.A{i}.M{i}", "--use", "grpc"]).compress)
  expectEq "two runs give the same answer, with the same places" outs[0]! outs[1]!

def reader : Suite where
  name := "Reader"
  run c := do
    match parse (link ++ hole ++ done) with
    | .error e => expect "a good output" false e
    | .ok f =>
      expectEq "the link" f.links [⟨"r", "a", "b", "f.go:7"⟩]
      expectEq "the hole" f.holes [⟨"r", .name "a", .any, "why"⟩]
      expectEq "who read what" (f.parts.map fun p => (p.unit, p.who, p.read)) [("u", ["tool 1"], ["r"])]
    match parse ("{\"call\":true,\"from\":\"a\"}\n" ++ done) with
    | .error e => expect "a call" false e
    | .ok f => expectEq "a call is kept for the extensions and is no link" (f.calls.length, f.links.length) (1, 0)
    let group (g more : String) := s!"\{\"group\":\"{g}\",{more}}\n"
    let name (n file : String) := s!"\{\"unit\":\"u\",\"rel\":\"r\",\"name\":\"{n}\",\"in\":\"{file}\"}\n"
    let sides := "{\"unit\":\"u\",\"rel\":\"r\",\"hole\":\"why\",\"from-among\":\"p\",\"among\":\"q\"}\n"
    match parse (group "p" "\"under\":[\"a/p\"]" ++ group "q" "\"under\":[\"a/p\",\"b\"],\"in\":[\"b/1.go\"]" ++
        group "w" "\"of\":\"q\",\"words\":[\"Get\"]" ++ name "b.F" "b/1.go" ++ name "b.G" "b/2.go" ++ name "b.T.Get" "b/1.go" ++ sides ++ done) with
    | .error e => expect "a hole with two groups" false e
    | .ok f =>
      expectEq "both ends" f.holes [⟨"r", .group "go: p", .group "go: q", "why"⟩]
      let covers (a b : String) := f.holes.any (·.covers f.inside ⟨"r", a, b, ""⟩)
      expect "from the folder, to the folder" (covers "a/p.F" "b.F")
      expect "a folder below" (covers "a/p/deep.F" "b.F")
      expect "from another folder" (!covers "a/pq.F" "b.F")
      expect "to a file that is not listed in the group" (!covers "a/p.F" "b.G")
      expect "a name whose file nobody knows" (covers "a/p.F" "b.New")
      expectEq "a group of a group" (["b.T.Get", "b.F", "c.T.Get"].map (f.inside "go: w")) [true, false, false]
      expectEq "a name whose file nobody knows still needs the word" (["b.New.Get", "b.New.Put"].map (f.inside "go: w")) [true, false]
      expect "a group that nobody described has every name" (f.inside "go: other" "x")
    -- Two languages that are read apart describe a group with the same words.
    let side (who fn : String) : Except String Found := Found.ofFacts <| Ir.Carry.own who [.read who "r" who, .group { name := "g", names := some [fn] }, .hole who ⟨"r", .group "g", .group "g", "why"⟩]
    match side "go" "a.F", side "ts" "b.g" with
    | .ok a, .ok b =>
      let w := ({ config := { wires := [⟨"code", "r", false, "code"⟩] }, read := (apartFrom [a, b]).map (⟨["r"], ·⟩), wrote := [], files := [] } : Gathered).assemble
      let covers (x y : String) := (w.graph.ledger.holes ["r"]).any (·.covers w.graph.ledger.inGroup ⟨"r", x, y, ""⟩)
      expectEq "each has its own names in its group" [covers "a.F" "a.F", covers "b.g" "b.g", covers "a.F" "b.g"] [true, true, false]
    | .error e, _ | _, .error e => expect "a group of each language" false e
    refused "a group with two meanings" (group "p" "\"in\":[]" ++ group "p" "\"in\":[]") "described twice"
    for f in ["", ".", "a/", "/a", "./a", "a/*"] do
      refused s!"a group under the folder `{f}`" (group "p" s!"\"under\":[\"{f}\"]") "Leave `under` out for every name"
    refused "a group of nothing" (group "p" "\"of\":\"q\"") "is not described before it"
    refused "a hole in a relation that was not read" hole "no line says that r was read in u"
    match parse ("{\"call\":true,\"hole\":\"why\",\"to\":\"b.F\"}\n" ++ done) with
    | .error e => expect "a lost call" false e
    | .ok f => expectEq "a lost call is no call, and no hole of the reader" (f.calls.length, f.lostCalls, f.holes.length) (0, [("b.F", "why")], 0)
    refused "a lost call that does not say of what" "{\"call\":true,\"hole\":\"why\"}\n" "has no `to`"
    refused "a link in a relation that was not read" link "no line says that r was read in u"
    refused "an unknown relation" "{\"unit\":\"u\",\"rel\":\"q\",\"read\":true}\n" "unknown relation"
    refused "no unit" "{\"rel\":\"r\",\"read\":true}\n" "no unit"
    refused "a link without an end" ("{\"unit\":\"u\",\"rel\":\"r\",\"from\":\"a\"}\n" ++ done) "no end"
    refused "no JSON" "panic: out of memory\n" "unexpected input"
    let asked (path : String) := "{\"unit\":\"u\",\"asked\":\"file\",\"path\":\"" ++ path ++ "\"}\n"
    let unit (text : String) := (Fact.parse "go" ["r"] text).bind (Found.ofFacts <| grounded ·) |>.toOption.map fun f => f.holes.map (·.why)
    expectEq "a unit without a file is not read" (unit (link ++ done)) (some ["the reader says that it read u, and it asked for no file of it"])
    expectEq "a unit with a file is" (unit (link ++ done ++ asked "a.go")) (some [])
    refused "a question of a new kind" ("{\"asked\":\"moon\"}\n" ++ done) "nobody can ask for a moon"
    refused "a question with a field too many" ("{\"asked\":\"file\",\"path\":\"a\",\"at\":\"b\"}\n" ++ done) "has `at`"
    expectEq "each word of a line in which Go gives a symbol" (symbolsOfGo "//export Save\n//go:linkname now a/b.time_now\nC.twice\n") ["Save", "now", "a/b.time_now", "time_now", "C.twice", "twice"]
    expectEq "files that change each time are a hole in each relation, and not a failure" (((Found.ofFacts (unsettled "go" ["r", "q"] ["file a"])).toOption.map fun f => f.holes.map (·.rel))) (some ["r", "q"])
    let f := Found.fail "reader" "go" ["r", "q"] "gone"
    expectEq "a reader that failed is a hole in each relation" (f.holes.map (·.rel)) ["r", "q"]
    -- A `go` that builds a reader which the system stops in the middle of its output.
    let p ← c.project "stopped" [("go.mod", "module x\n")]
    let bin := c.tmp / "bin"
    IO.FS.createDirAll bin
    IO.FS.writeFile (bin / "go") "#!/bin/sh\n[ \"$1\" = build ] || exit 0\nprintf '#!/bin/sh\\necho half of a line\\nkill -9 $$\\n' > reader\nchmod +x reader\n"
    discard <| must bin "chmod" #["+x", "go"]
    p.case "a reader that the system stops" do
      let path := (← IO.getEnv "PATH").getD ""
      let r ← exec p.dir "env" #[s!"PATH={bin}:{path}", s!"XDG_CACHE_HOME={c.tmp / "cache"}", p.mitos.toString, "ask", "main", "--use", "grpc"]
      r.code? 1; r.says ["it is not known if anything is named main", "the reader go failed", "was stopped by signal 9", "memory runs out"]
      r.silent "nothing is named"; r.silent "half of a line"
    -- All readers are started in the same way, and this one starts a program itself, as `go list` or Clang is.
    p.case "a reader goes when mitos is killed" do
      let path := (← IO.getEnv "PATH").getD ""
      let pids := c.tmp / "left"
      IO.FS.writeFile (bin / "go") s!"#!/bin/sh\n[ \"$1\" = build ] || exit 0\nprintf '#!/bin/sh\\nsleep 300 &\\necho $$ $! > {pids}\\nwait\\n' > reader\nchmod +x reader\n"
      let r ← exec p.dir "sh" #["-c", s!"PATH={bin}:$1 XDG_CACHE_HOME={c.tmp / "left-cache"} {p.mitos} ask main --use grpc >/dev/null 2>&1 & m=$!
i=0; while [ ! -s {pids} ] && [ $i -lt 100 ]; do sleep 0.1; i=$((i+1)); done; sleep 0.2; kill -0 $(cat {pids}) || exit 7; kill -9 $m; wait $m; sleep 3
for q in $(cat {pids}); do if kill -0 $q 2>/dev/null; then echo left $q; kill -9 $q; fi; done", "sh", path]
      expectEq "it ran before" r.code 0; expectEq "nobody is left" r.out ""
    atOnce c
    samePlace c
    sameOrder c
    newGo c
    oneWorkspace c
    notInTheTree c
    inAFolderOfGo c
    editedWhileItReads c
    noOtherWay c
    damaged c
    table
    askedByGo c
    askedByTypeScript c
    askedByLean c

end CliTest.Suite
