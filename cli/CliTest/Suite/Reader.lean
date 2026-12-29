module

public import CliTest.Kit
public import Cli.Reader

public section

/-! The lines that a reader prints. One that is not understood is an error, since a lost line would be a lost link. -/

namespace CliTest.Suite
open Cli Mitos

/-- A `go` that takes its time. While it builds, the program is there and not whole. Its reader knows two functions. Both
write to `log` that they ran. -/
private def slowGo (log : System.FilePath) : String :=
  let line (rest : String) := "{\"unit\":\"u\"," ++ rest ++ "}"
  let out := [line "\"rel\":\"uses\",\"name\":\"p.main\"", line "\"rel\":\"uses\",\"name\":\"p.other\""] ++
    ["uses", "can-be", "takes", "sends", "serves"].map fun r => line s!"\"rel\":\"{r}\",\"read\":true"
  "\n".intercalate ["#!/bin/sh", "[ \"$1\" = build ] || exit 0", s!"echo build >> '{log}'",
    "printf '#!/bin/sh\\nexit 9\\n' > reader", "chmod +x reader", "sleep 1", "cat > reader <<'END'", "#!/bin/sh",
    s!"echo read >> '{log}'", "sleep 1", "cat <<'LINES'"] ++ "\n" ++ "\n".intercalate out ++ "\nLINES\nEND\n"

/-- Questions of several agents, when nothing is built or read yet. -/
private def atOnce (c : Context) : CheckM Unit := do
  let p ← c.project "once" [("go.mod", "module x\n")]
  let bin := c.tmp / "slow"
  let log := c.tmp / "log"
  IO.FS.createDirAll bin
  IO.FS.writeFile (bin / "go") (slowGo log)
  discard <| must bin "chmod" #["+x", "go"]
  let path := (← IO.getEnv "PATH").getD ""
  let ask (name cache : String) := exec p.dir "env"
    #[s!"PATH={bin}:{path}", s!"XDG_CACHE_HOME={c.tmp / cache}", p.mitos.toString, "ask", name, "--use", "grpc"]
  p.case "six questions at once" do
    let tasks ← (List.range 6).mapM fun i => IO.asTask (ask (if i % 2 == 0 then "p.main" else "p.other") "once-cache") .dedicated
    for t in tasks do
      let r ← IO.ofExcept t.get
      r.code? 0; r.says ["COMPLETE"]; r.silent "nothing is named"; r.silent "failed"
    expectEq "one of them builds and reads, and the others wait for it" (← IO.FS.readFile log) "build\nread\n"
    let left := (← (p.dir / ".git/mitos-read").readDir).filter (·.fileName.startsWith "tmp-")
    expectEq "no temporary file is left" (left.map (·.fileName)) #[]
  p.case "an answer that cannot be kept" do
    IO.FS.removeDirAll (p.dir / ".git/mitos-read")
    -- A file in the place of the folder stops root too, and a folder without rights does not.
    p.write ".git/mitos-read" ""
    let r ← ask "p.main" "once-cache"
    r.code? 0; r.says ["COMPLETE", "could not be kept"]

private def link := "{\"unit\":\"u\",\"rel\":\"r\",\"from\":\"a\",\"to\":\"b\",\"at\":\"f.go:7\"}\n"
private def hole := "{\"unit\":\"u\",\"rel\":\"r\",\"hole\":\"why\",\"from\":\"a\"}\n"
private def done := "{\"unit\":\"u\",\"rel\":\"r\",\"reader\":\"tool 1\",\"read\":true}\n"

private def parse := Found.parse "go" ["r"]

private def refused (name text why : String) : CheckM Unit :=
  match parse text with
  | .ok _ => expect name false "it was accepted"
  | .error e => expect name (has e why) s!"no \"{why}\" in: {e}"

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
    atOnce c

end CliTest.Suite
