module

public import CliTest.Kit

public section

/-! From the lines that an extension prints to an answer. The programs here print what they are told to, so they can
say less than those that come with Mitos. What nobody says was read has to open the answer. -/

namespace CliTest.Suite

private def line (fields : List (String × Lean.Json)) : String := (Lean.Json.mkObj fields).compress

private def link : String := line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("to", "p.f"), ("at", "a.go:1")]

private def reads (unit : String) (rels : List String) : List String := line [("unit", unit), ("asked", "file"), ("path", "a.go")] ::
  rels.map fun r => line [("unit", unit), ("rel", .str r), ("read", true)]

private def go : List String := ["uses", "can-be", "takes", "sends", "serves"]

/-- `mitos ask p.main`, where an extension for the code prints `reader`, and another one for the calls of `bus.Publish` prints `extension`. -/
private def ask (c : Context) (name : String) (reader : List String) (extension : Option (List String) := none) (ext : String := "ext") (args : List String := ["p.main"]) : CheckM Ran := do
  let bin := c.tmp / name / "bin"
  IO.FS.createDirAll bin
  let program (f : System.FilePath) (ls : List String) : IO Unit := do
    IO.FS.writeFile f ("#!/bin/sh\n" ++ "\n".intercalate ls ++ "\n")
    discard <| must c.tmp "chmod" #["+x", f.toString]
  program (bin / "lake") ["exit 0"]
  let wire (rel from_ to : String) (more : String := "") := s!"[[wire]]\nfrom = \"{from_}\"\nfollow = \"{rel}\"\nto = \"{to}\"\n{more}"
  let code := wire "uses" "code" "code" ++ wire "can-be" "code" "code" ++ wire "takes" "code at the start" "code" ++ wire "sends" "code" "operation" ++ wire "serves" "operation" "code" "back = true\n"
  let own := ["code"] ++ if extension.isSome then ["ext"] else []
  let p ← c.project s!"{name}/project" ([(".gitignore", ".lake/\n"), ("a.go", ""), ("mitos.toml", s!"extensions = [{", ".intercalate (own.map fun e => s!"\"{e}\"")}]\n{code}{if extension.isSome then wire "publishes" "code" "topic" else ""}")] ++
    own.map (s!"{·}/lakefile.toml", ""))
  let print (dir called : String) (calls rels ls : List String) : IO Unit := do
    let out := p.dir / dir / ".lake/build/bin"
    IO.FS.createDirAll out
    let text := c.tmp / name / s!"{dir}.txt"
    IO.FS.writeFile text (String.join (ls.map (· ++ "\n")))
    let strs (xs : List String) : Lean.Json := .arr (xs.map .str).toArray
    let wants := line [("name", called), ("files", .arr #[]), ("calls", strs calls), ("rels", strs rels), ("newCode", false)]
    program (out / "extension") [s!"if [ \"$1\" = wants ]; then echo '{wants}'; else cat {text}; fi"]
  -- Its own unit has nothing in it, and it says so.
  let rels := go ++ if extension.isSome then ["publishes"] else []
  print "code" "lines" [] rels (reader ++ reads "lines" rels)
  if let some ls := extension then print "ext" ext ["bus.Publish"] ["publishes"] ls
  exec p.dir "env" (#[s!"PATH={bin}:{(← IO.getEnv "PATH").getD ""}", s!"XDG_CACHE_HOME={c.tmp / name / "cache"}", p.mitos.toString, "ask"] ++ args.toArray)

private def complete (name : String) (r : Ran) : CheckM Unit := group name do r.whole; r.says ["missing: none"]
private def opened (name : String) (r : Ran) (why : String) : CheckM Unit := group name do r.opens; r.says [why]

def lines : Suite where
  name := "Lines"
  run c := do
    complete "each relation is read" (← ask c "all" (link :: reads "u" go))
    opened "a relation of its own that a reader does not name" (← ask c "own" (link :: reads "u" (go.filter (· != "can-be")))) "nobody read `can-be` in u"
    complete "one that this question does not follow" (← ask c "other" (link :: reads "u" (go.filter (· != "serves"))))
    opened "a unit with names only" (← ask c "names" ([link, line [("unit", "v"), ("rel", "uses"), ("name", "q.main")]] ++ reads "u" go)) "nobody read `uses` in v"
    let base := link :: reads "u" go
    complete "an extension that read its relation" (← ask c "ext" (base ++ (reads "u" ["publishes"]).drop 1) (some (reads "ext" ["publishes"])))
    opened "an extension that prints nothing" (← ask c "nothing" base (some [])) "nobody read `publishes` in ext"
    -- A line with two meanings would lose one of them.
    let two (name : String) (fields : List (String × Lean.Json)) (kind field : String) : CheckM Unit := do
      let r ← ask c s!"two-{field}-{kind}" (line (("unit", "u") :: ("rel", "uses") :: fields) :: base)
      group name do r.code? 1; r.says ["the extension lines failed", s!"a line is a {kind} and has `{field}`"]
    two "a name with a hole" [("name", "p.main"), ("in", "a.go"), ("hole", "cannot read a call"), ("from", "p.main")] "name" "from"
    two "a relation that was read, with a link" [("read", true), ("from", "p.main"), ("to", "p.lost"), ("at", "a.go:2")] "read" "at"
    two "a hole with a place" [("hole", "why"), ("at", "a.go:2")] "hole" "at"
    two "a link with a group" [("from", "p.main"), ("to", "p.g"), ("among", "g")] "link" "among"
    let bad (name why : String) (fields : List (String × Lean.Json)) : CheckM Unit := do
      let r ← ask c (name.replace " " "-") (line fields :: base)
      group name do r.code? 1; r.says ["the extension lines failed", why]
    bad "a flag as a text" "Bool" [("group", "g"), ("words", .arr #["f"]), ("loosely", "true")]
    bad "a hole with two starts" "both `from` and `from-among`" [("unit", "u"), ("rel", "uses"), ("hole", "why"), ("from", "p.main"), ("from-among", "g")]
    complete "a list of names apart" (← ask c "apart" (line [("apart", "why"), ("names", .arr #["p.f"])] :: base))
    bad "a list apart with a unit" "a line is a list apart and has `unit`" [("apart", "why"), ("names", .arr #["p.f"]), ("unit", "u")]
    bad "a list apart without names" "a list apart has no names" [("apart", "why")]
    bad "a sentence without words" "a sentence has to be one line" [("unless", " "), ("holes", .arr #["why"])]
    bad "a sentence without holes" "a sentence has no holes" [("unless", "a cast lies")]
    bad "a sentence with a unit" "a line is a sentence and has `unit`" [("unless", "a cast lies"), ("holes", .arr #["why"]), ("unit", "u")]
    let r ← ask c "same-name" base (some (reads "go" ["publishes"])) "go"
    group "an extension with the name of a reader" do r.code? 1; r.says ["the extension go has the name of a reader"]

end CliTest.Suite
