module

public import CliTest.Kit

public section

/-! `mitos impact`: what changed, who comes to it, and what is not known. -/

namespace CliTest.Suite

def impact_ : Suite where
  name := "Impact"
  run c := do
    let p ← c.project "go" [("go.mod", "module x.dev/shop\n\ngo 1.24\n"), ("main.go", "package main\n\nimport \"x.dev/shop/app\"\n\nfunc main() { app.Run() }\n"),
      ("app/app.go", "package app\n\nimport \"fmt\"\n\ntype Shape struct{ A int }\n\nfunc load() int { return 1 }\n\nfunc gone() {}\n\nfunc Run() { fmt.Println(load()) }\n\nfunc Apart() {}\n"),
      ("app/app_test.go", "package app\n\nimport \"testing\"\n\nfunc TestRun(t *testing.T) { Run() }\n\nfunc TestApart(t *testing.T) { Apart() }\n\nfunc TestShape(t *testing.T) { _ = Shape{} }\n"),
      ("e2e/e2e_test.go", "package e2e\n\nimport (\n\t\"os/exec\"\n\t\"testing\"\n)\n\nfunc start() { _ = exec.Command(\"shop\").Run() }\n\nfunc TestProgram(t *testing.T) { start() }\n"), ("docs/a.md", "a\n")]
    p.case "a function of Go" do
      let r ← p.run ["impact"]; r.code? 0; r.says ["Nothing changed in HEAD."]
      p.edit "app/app.go" "return 1" "return 2"; p.append "docs/a.md" "b\n"
      let r ← p.run ["impact"]; r.code? 0
      r.says ["1 declaration changed in 2 files:\n  app/app.go: load", "No code that is read here: docs/a.md", "1 test of Go to run again:\n  app: TestRun\n", "1 program can behave in another way: main.go",
        "NOT KNOWN: 1 file with tests can start a program, and that can be one that changed.", "  e2e: e2e_test.go"]
      r.silent "TestApart"; r.silent "can be left out"
    p.case "a type is used without a step that runs" do
      p.edit "app/app.go" "A int" "A, B int"
      let r ← p.run ["impact"]; r.code? 0; r.says ["app/app.go: Shape", "  app: TestShape\n"]; r.silent "TestRun"; r.silent "can start a program"
    p.case "one that is gone, and a new file" do
      p.edit "app/app.go" "func gone() {}\n\n" ""; p.write "app/new.go" "package app\n\nfunc fresh() {}\n"
      let r ← p.run ["impact"]; r.code? 0; r.says ["1 declaration gone", "app/app.go: app.gone", "app/new.go: fresh"]; r.silent "TestRun"
    p.case "a range of Git" do
      p.edit "app/app.go" "return 1" "return 2"; p.commit
      let r ← p.run ["impact", "HEAD~1..HEAD"]; r.code? 0; r.says ["app: TestRun"]; r.silent "is not as in"
      p.append "app/app.go" "\nfunc later() {}\n"
      let r ← p.run ["impact", "HEAD~1..HEAD", "--json"]; r.code? 0; r.says ["\"app.load\"", "1 file is not as in HEAD here"]
      let r ← p.run ["impact", "nowhere..HEAD"]; r.code? 1
    p.case "no commit yet" do
      discard <| must p.dir "git" #["checkout", "-q", "--orphan", "first"]
      let r ← p.run ["impact"]; r.code? 1; r.says ["no commit yet", "`mitos uses <name>`"]; r.silent "fatal"
    let q ← c.project "ts" [("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"preserve\", \"noEmit\": true}}"), ("a.ts", "export function load() { return 1; }\nexport function other() { return 2; }\n"),
      ("b.ts", "import { load } from \"./a\";\nexport const run = () => load();\n"), ("b.test.ts", "import { run } from \"./b\";\nrun();\n"), ("c.test.ts", "import { other } from \"./a\";\nother();\n")]
    q.case "a file of tests in TypeScript" do
      q.edit "a.ts" "return 1" "return 3"
      let r ← q.run ["impact"]; r.code? 0; r.says ["of TypeScript only who names what was followed", "a.ts: load", "1 file with tests to run again:\n  .: b.test.ts\n"]
    let l ← c.project "lean" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"T\"]\n[[lean_lib]]\nname = \"T\"\n"),
      ("T.lean", "import T.A\nimport T.B\nimport T.Test.C\n"), ("T/A.lean", "def two : Nat := 2\n\ndef three : Nat := 3\n"), ("T/B.lean", "import T.A\n\ntheorem is : two = 2 := rfl\n\ntheorem apart : three = 3 := rfl\n"),
      ("T/Test/C.lean", "import T.A\n\n#guard two == 2\n")]
    l.case "a file whose text Lean takes" do
      l.write "data/rows.txt" "a\n"; l.edit "T/A.lean" "def three : Nat := 3\n" "def three : Nat := 3\n\ndef rows : String := include_str \"..\" / \"data\" / \"rows.txt\"\n"
      l.edit "T/B.lean" "theorem apart" "theorem rest : rows = rows := rfl\n\ntheorem apart"; discard <| must l.dir "lake" #["build"]; l.commit
      l.write "data/rows.txt" "b\n"
      let r ← l.run ["impact"]; r.code? 0; r.says ["The text of a changed file is a part of rows (T/A.lean)", "1 theorem to check again:\n  T/B.lean: rest\n"]
    l.case "a test that calls the change stands before one that only starts the program" do
      l.append "lakefile.toml" "[[lean_exe]]\nname = \"run\"\nroot = \"T.Main\"\n[[check]]\n"; l.edit "lakefile.toml" "[[check]]\n" ""
      l.write "T/Main.lean" "import T.A\n\ndef main : IO Unit := IO.println two\n"; l.append "T.lean" "import T.Main\nimport T.Test.Run\n"
      l.write "T/Test/Run.lean" "def start : IO Unit := do discard <| IO.Process.output { cmd := \"run\" }\n\ndef used : IO Unit := start\n"
      l.write "mitos.toml" "use = [\"lean\"]\n\n[[link]]\nrel = \"computes\"\nfrom = \"start\"\nto = \"main\"\n\n[[check]]\nrun = \"lake build\"\nwhen = \"always\"\n"
      discard <| must l.dir "lake" #["build"]; l.commit; l.edit "T/A.lean" "two : Nat := 2" "two : Nat := 1 + 1"
      let r ← l.run ["impact"]; r.code? 0
      r.says ["1 check to run (`mitos run` does):\n  lake build\n1 theorem to check again:", "1 file with tests to run again:\n  T/Test: C.lean\n1 more file with tests that only start a program with the change:\n  T/Test: Run.lean\n"]
    l.case "one language on request, next to a link of another wiring" do
      l.write "mitos.toml" "use = [\"lean\", \"grpc\"]\n\n[[link]]\nrel = \"computes\"\nfrom = \"two\"\nto = \"three\"\n"; l.write "go.mod" "module a.test/a\n\ngo 1.24\n"; l.write "a.go" "package a\n\nfunc F() { g() }\n\nfunc g() {}\n"
      let r ← l.run ["uses", "a.g"]; r.code? 0 "Go alone"; r.says ["a.F"]
      let r ← l.run ["uses", "three"]; r.code? 0 "Lean alone"; r.says ["two  mitos.toml:"]
      l.edit "mitos.toml" "computes" "compute"; let r ← l.run ["uses", "three"]; r.code? 1 "a slip"; r.says ["a link says `compute`, which no wire follows. Here it can be "]
    l.case "theorems, and a file of tests" do
      discard <| must l.dir "lake" #["build"]; l.commit
      l.edit "T/A.lean" "two : Nat := 2" "two : Nat := 1 + 1"
      let r ← l.run ["impact"]; r.code? 0; r.says ["T/A.lean: two", "1 theorem to check again:\n  T/B.lean: is\n", "  T/Test: C.lean", "NOT KNOWN, for "]; r.silent "apart"

end CliTest.Suite
