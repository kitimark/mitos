module

public import CliTest.Kit
public import Cli.Reader

public section

/-!
What the reader for TypeScript says of small pages that send HTTP requests, against what a server saw when they ran in Node.

`testdata/pages/pages.ts` makes the pages, one for each form that real code has and then some by chance, and `run.ts` runs them. Two things count. An operation that is
called known has to be among the requests of its page, or to be one that its code writes: a variable that is set twice has both addresses, since the core has no order. So each part
of its path, and its method, has to stand in the code. A request that is not among the known ones has to be under a hole. How many are known is no matter here.
-/

namespace CliTest.Suite
open Cli

/-- Whether a request `GET /k1/a` is this operation, which can have `{}` and `{prefix}`. -/
private partial def isIt (op seen : List String) : Bool :=
  match op, seen with
  | "{prefix}" :: os, ss => isIt os ss || match ss with | _ :: more => isIt op more | [] => false
  | "{}" :: os, s :: ss => s != "" && isIt os ss
  | o :: os, s :: ss => o == s && isIt os ss
  | [], [] => true
  | _, _ => false

private def fits (op seen : String) : Bool :=
  let parts (x : String) := (x.splitOn "/").drop 1
  (op.splitOn " ").head? == (seen.splitOn " ").head? && isIt (parts op) (parts seen)

#guard fits "GET /{prefix}/a/{}" "GET /x/y/a/1" && fits "GET /{prefix}/a" "GET /a" && !fits "GET /a" "GET /a/" && !fits "GET /a/{}" "GET /a/1/2" && !fits "GET /a" "PUT /a"

/-- `k3` for `src/k3.page`. -/
private def pageOf (name : String) : Option String :=
  (name.dropPrefix? "src/").map fun rest => (rest.takeWhile fun c => c.isAlphanum).copy

/-- Whether the code of a page writes each part of this operation. `code k` is the text of its files. -/
private def written (code : String) (op : String) : Bool :=
  let inCode (x : String) : Bool := (code.splitOn x).length > 1
  match op.splitOn " " with
  | [m, path] => (m == "GET" || inCode m || inCode m.toLower) && ((path.splitOn "/").all fun s => s == "" || s == "{}" || s == "{prefix}" || inCode s)
  | _ => false
#guard written "fetch('/k1/' + 'a', { method: 'PUT' })" "PUT /k1/a" && !written "fetch('/k1/a')" "GET /k1/b" && !written "fetch('/k1/a')" "PUT /k1/a"

/-- What is wrong with what `mitos` says of these pages, and how many requests it knows. -/
private def compare (found : Found) (code : String → String) (seen : List (String × String)) : List String × Nat :=
  let sends := found.links.filter fun l => l.rel == "sends"
  let holes := found.holes.filter fun h => h.rel == "sends"
  let known (k : String) := unique ((sends.filter fun l => pageOf l.src == some k).map (·.dst))
  let covers (k op : String) := holes.any fun h => h.src.name?.any (pageOf · == some k) && match h.dst with
    | .group g => g == "ts: operations of HTTP" || g == s!"ts: {(op.splitOn " ").head!} operations of HTTP"
    | .any => true
    | .name n => fits n op
  let pages := unique (seen.map (·.1) ++ sends.filterMap (pageOf ·.src))
  let wrong := pages.flatMap fun k => ((known k).filter fun op => !written (code k) op && !seen.any fun (p, s) => p == k && fits op s).map fun op => s!"{k}: {op} is said to be sent, and it never was"
  let silent := (seen.filter fun (k, s) => !(known k).any (fits · s) && !covers k s).map fun (k, s) => s!"{k}: {s} was sent, and nothing says so"
  (wrong ++ silent, (seen.filter fun (k, s) => (known k).any (fits · s)).length)

private def packages : List String := ["package.json", "package-lock.json"]

def pages : Suite where
  name := "Pages"
  run c := do
    let at_ := c.cli / "CliTest/testdata/pages"
    let some ts := readers.find? (·.name == "ts") | throw (.userError "there is no reader for TypeScript")
    let p ← c.project "pages" ([(".gitignore", "node_modules\n")] ++ (← packages.mapM (m := IO) fun (f : String) => return (f, ← IO.FS.readFile (at_ / f))))
    discard <| must p.dir "npm" #["ci", "--ignore-scripts", "--no-audit", "--no-fund"]
    let try_ (name : String) (args : List String) (least : Nat) : CheckM Unit := p.case name do
      discard <| must p.dir "node" (#[(at_ / "pages.ts").toString, "."] ++ args.toArray)
      let ran ← exec p.dir "node" #[(at_ / "run.ts").toString, "."]
      ran.code? 0 "the pages run"
      expectEq "no page lacks a name" ((ran.err.splitOn "\n").filter (·.contains "is not defined")) []
      let seen := (ran.out.splitOn "\n").filterMap fun l => match l.splitOn " " with | k :: rest@(_ :: _) => some (k, " ".intercalate rest) | _ => none
      let onDisk := ((← p.git #["ls-files", "-co", "--exclude-standard"]).splitOn "\n").filter (· != "")
      let [(_, found)] ← readCore [ts] p.dir.toString onDisk [] false false | throw (.userError "the reader says more than one thing")
      expectEq "it is read" found.failed none
      let src := p.dir / "src"
      let files ← (← src.readDir).toList.mapM (m := IO) fun f => return (f.fileName, ← if ← f.path.isDir then pure "" else IO.FS.readFile f.path)
      let code := Std.HashMap.ofList ((unique (files.filterMap fun (f, _) => pageOf ("src/" ++ f))).map fun k => (k, String.join ((files.filter fun (f, _) => pageOf ("src/" ++ f) == some k).map (·.2))))
      let (bad, known) := compare found (code.getD · "") seen
      expectEq "nothing silent, and nothing that the code does not write" bad []
      expect s!"it knows some" (known ≥ least) s!"{known} of {seen.length} requests are known, and {least} were"
    try_ "one page for each form" ["0"] 100
    for (files, what) in [("2", "in another file"), ("3", "behind an index file"), ("4", "behind an index file, and each class in a file of its own")] do
      try_ s!"the same pages, with what they use {what}" ["0", files] 100
    try_ "one page for each form that writes to an object without the name of a member" ["0", "fills"] 0
    for seed in ["11", "12"] do try_ s!"by chance, seed {seed}" [seed, "120"] 50
    for (what, least) in [("interceptorUrl", 0), ("interceptorOther", 0), ("interceptorKeeps", 1), ("interceptorCopies", 1), ("interceptorForgets", 0), ("interceptorReplaces", 0),
        ("interceptorReplacesBehind", 0), ("interceptorReplacesOther", 1), ("interceptorsApart", 0), ("interceptorsKept", 0), ("defaultsBase", 1), ("defaultsAssigned", 1), ("defaultsApart", 1), ("defaultsReplaced", 1), ("fetchReplaced", 0), ("fetchAssigned", 0), ("fetchPassedOn", 1), ("fetchPassedOnNamed", 1), ("fetchPassedOnProxy", 1),
        ("fetchPassedOnOther", 0), ("fetchPassedOnTurned", 0), ("swrGiven", 1), ("swrGivenTwo", 0)] do
      try_ s!"code that changes a client: {what}" ["0", what] least

end CliTest.Suite
