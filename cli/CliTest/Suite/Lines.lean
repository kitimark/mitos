module

public import CliTest.Kit

public section

/-! From the lines that a reader or an extension prints to an answer. The programs here print what they are told to, so they can
say less than those that come with Mitos. What nobody says was read has to open the answer. -/

namespace CliTest.Suite

private def line (fields : List (String × Lean.Json)) : String := (Lean.Json.mkObj fields).compress

private def link : String := line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("to", "p.f"), ("at", "a.go:1")]

private def reads (unit : String) (rels : List String) : List String := rels.map fun r => line [("unit", unit), ("rel", .str r), ("read", true)]

private def go : List String := ["uses", "can-be", "takes", "sends", "serves"]

/-- `mitos ask p.main`, where the reader for Go prints `reader`, and an extension for the calls of `bus.Publish` prints `extension`. -/
private def ask (c : Context) (name : String) (reader : List String) (extension : Option (List String) := none) (ext : String := "ext") : CheckM Ran := do
  let dir := c.tmp / name
  let bin := dir / "bin"
  IO.FS.createDirAll bin
  let text (f : String) (ls : List String) : IO String := do IO.FS.writeFile (dir / f) (String.join (ls.map (· ++ "\n"))); return (dir / f).toString
  let program (f : System.FilePath) (ls : List String) : IO Unit := do
    IO.FS.writeFile f ("#!/bin/sh\n" ++ "\n".intercalate ls ++ "\n")
    discard <| must dir "chmod" #["+x", f.toString]
  program (bin / "go") ["[ \"$1\" = build ] || exit 0", s!"printf '#!/bin/sh\\ncat {← text "reader.txt" reader}\\n' > reader", "chmod +x reader"]
  program (bin / "lake") ["exit 0"]
  let p ← c.project s!"{name}/project" ([("go.mod", "module x\n"), (".gitignore", ".lake/\n")] ++ if extension.isNone then [("mitos.toml", "use = [\"grpc\"]\n")] else
    [("ext/lakefile.toml", ""), ("mitos.toml", "extensions = [\"ext\"]\nuse = [\"grpc\"]\n[[wire]]\nfrom = \"code\"\nfollow = \"publishes\"\nto = \"topic\"\n")])
  if let some ls := extension then
    let out := p.dir / "ext/.lake/build/bin"
    IO.FS.createDirAll out
    let wants := line [("name", ext), ("files", .arr #[]), ("calls", .arr #["bus.Publish"]), ("rels", .arr #["publishes"]), ("newCode", false)]
    program (out / "extension") [s!"if [ \"$1\" = wants ]; then echo '{wants}'; else cat {← text "extension.txt" ls}; fi"]
  exec p.dir "env" #[s!"PATH={bin}:{(← IO.getEnv "PATH").getD ""}", s!"XDG_CACHE_HOME={dir / "cache"}", p.mitos.toString, "ask", "p.main"]

private def complete (name : String) (r : Ran) : CheckM Unit := group name do r.code? 0; r.says ["COMPLETE"]
private def opened (name : String) (r : Ran) (why : String) : CheckM Unit := group name do r.code? 3; r.says ["OPEN", why]

def lines : Suite where
  name := "Lines"
  run c := do
    complete "each relation is read" (← ask c "all" (link :: reads "u" go))
    opened "a relation of its own that a reader does not name" (← ask c "own" (link :: reads "u" (go.filter (· != "can-be")))) "nobody read `can-be` in u"
    complete "one that this question does not follow" (← ask c "other" (link :: reads "u" (go.filter (· != "serves"))))
    opened "a unit with names only" (← ask c "names" ([link, line [("unit", "v"), ("rel", "uses"), ("name", "q.main")]] ++ reads "u" go)) "nobody read `uses` in v"
    let base := link :: reads "u" go
    complete "an extension that read its relation" (← ask c "ext" base (some (reads "ext" ["publishes"])))
    opened "an extension that prints nothing" (← ask c "nothing" base (some [])) "nobody read `publishes` in ext"

end CliTest.Suite
