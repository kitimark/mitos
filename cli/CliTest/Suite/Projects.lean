module

public import CliTest.Kit
public import Cli.Config
public import Coverage.Project

public section

/-!
# The questions about other projects, in `eval/coverage/projects/`

Only their form is checked here, and that each name has a stored result. Nothing is fetched. `mitos-coverage project <name>` asks the questions.
-/

namespace CliTest.Suite
open Coverage

private def toml (repo commit : String) : String := s!"repo = \"{repo}\"\ncommit = \"{commit}\"\nconfig = '''\nuse = [\"grpc\"]\n'''\n
[[question]]\nask = \"target --back --direct\"\nwhy = \"who?\"\ntruth = \"compiler\"\nhas = [\"a.start\", \"a.lost\"]\nlacks = [\"a.other\"]\n"

private def load (text : String) : IO String := do
  match (← Cli.parseToml "a.toml" text).bind (projectOf "a") with
  | .ok _ => return ""
  | .error e => return e

def projects : Suite where
  name := "Projects"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    let names ← folder.projects
    expect "there are some" (!names.isEmpty)
    for name in names do
      group name do
        let p ← folder.project name
        discard <| Cli.Config.load "mitos.toml" p.config
        let stored ← (folder.projectResults name).load
        let rows := stored.rows.map (·.1)
        expectEq "has no stored result" (p.asked.filter (!rows.contains ·)) []
        expectEq "is stored, and nobody asks it" (rows.filter (!p.asked.contains ·)) []
    let good := toml "https://a.invalid/a" ("".pushn 'a' 40)
    group "a file that is refused" do
      expectEq "the plain one is not" (← load good) ""
      for (old, new, why) in [("https", "http", "`repo` is not an https address"), ("aaaa\"", "\"", "`commit` is not a full commit"), ("compiler", "me", "`truth` is me"),
          ("why", "whi", "unknown key whi"), ("\"a.other\"", "\"a.start\"", "a name is there twice"), ("\"a.start\", \"a.lost\"", "", "nothing in `has`"),
          ("lacks = [\"a.other\"]", "lacks = 1", "`lacks` has to be a list of texts"), ("[[question]]", "[[questions]]", "unknown key questions"),
          ("\n[[question]]", "prepare = 1\n[[question]]", "`prepare` has to be a text")] do
        let e ← load (good.replace old new)
        expect s!"says {why}" (has e why) e
    -- A project of the suite's own. `a.lost` is not in it, so it is a gap.
    let p ← c.project "a" [("go.mod", "module a\n\ngo 1.23\n"), ("a.go", "package main\n\nfunc target() {}\n\nfunc start() { target() }\n\nfunc other() {}\n\nfunc main() { start(); other() }\n")]
    let commit := (← p.git #["rev-parse", "HEAD"]).trimAscii.copy
    let dir := c.tmp / "coverage" / "projects"
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "a.toml") (toml "https://a.invalid/a" commit)
    let call (args : List String) : IO Ran := exec c.tmp (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString
      (args ++ ["--cases", (c.tmp / "coverage").toString]).toArray
    let ask := ["project", "a", "--mitos", p.mitos.toString, "--checkout", p.dir.toString]
    group "a known gap does not fail, and a new one does" do
      let r ← call (ask ++ ["--save", "v"]); r.code? 0
      let file := dir / "a.tsv"
      let q := "target --back --direct"
      expectEq "the file" (← IO.FS.readFile file)
        s!"# v\n# question\tname\tresult\n{q}\tCOMPLETE\treached\n{q}\ta.start\treached\n{q}\ta.lost\tmissed\n{q}\ta.other\tapart\n"
      let r ← call ask; r.code? 0; r.says ["Nothing got worse"]; r.silent "WORSE"
      IO.FS.writeFile file ((← IO.FS.readFile file).replace "a.lost\tmissed" "a.lost\treached")
      let r ← call ask; r.code? 1; r.says ["missed    WORSE   a.lost", "1 result got WORSE"]
      IO.FS.writeFile file ((← IO.FS.readFile file) ++ s!"{q}\ta.old\treached\n")
      let r ← call ask; r.code? 1; r.says [s!"GONE: it is stored, and nobody asks it: {q}: a.old"]
      let stored ← IO.FS.readFile file
      let broken := c.tmp / "broken"
      IO.FS.writeFile broken "#!/bin/sh\n[ \"$1\" = --help ]\n"
      discard <| must c.tmp "chmod" #["+x", broken.toString]
      let r ← call ["project", "a", "--mitos", broken.toString, "--checkout", p.dir.toString, "--save", "v"]; r.code? 1; r.says ["Not saved, because 4 answers cannot be used"]
      expectEq "a program that does not work changes nothing" (← IO.FS.readFile file) stored
      expectEq "the checkout stays" (← p.git #["status", "--short"]) ""
    group "what cannot be asked is an error and no result" do
      IO.FS.writeFile (dir / "a.toml") (toml "https://a.invalid/a" ("".pushn 'a' 40))
      let r ← call ask; r.code? 1; r.says ["git fetch"]; r.silent "missed"
      IO.FS.writeFile (dir / "a.toml") ((toml "https://a.invalid/a" commit).replace "config =" "prepare = \"echo no; exit 3\"\nconfig =")
      let r ← call ask; r.code? 1; r.says ["exit 3: no"]; r.silent "missed"
      let r ← call ["project", "b"]; r.code? 1; r.says ["no project is called b. There are a"]
      let q : Question := { ask := "f", has := ["a"], lacks := ["b"] }
      expectEq "an answer that stopped" ((judgeAnswer q none "{\"reached\": [], \"complete\": true}").map (·.2)) [.error, .error, .error]
      expectEq "an open answer" ((judgeAnswer q (some 3) "{\"reached\": [{\"name\": \"b\"}], \"complete\": false}").map (·.2)) [.open_, .open_, .tooWide]
      let long := "{\"reached\": [{\"name\": \"a\", \"grade\": \"written\"}, {\"name\": \"c\", \"grade\": \"fits\"}, {\"name\": \"d\", \"grade\": \"only by a library\"}], \"complete\": true}"
      expectEq "an answer with more names than it may have" ((judgeAnswer { q with most := some 1 } (some 0) long).map (·.2)) [.reached, .reached, .apart, .tooWide]
      expectEq "what only a library can run does not count" ((judgeAnswer { q with most := some 2 } (some 0) long).map (·.2)) [.reached, .reached, .apart, .apart]

end CliTest.Suite
