module

public import CliTest.Kit

public section

/-! From the lines that a reader or an extension prints to an answer. The programs here print what they are told to, so they can
say less than those that come with Mitos. What nobody says was read has to open the answer. -/

namespace CliTest.Suite

private def line (fields : List (String × Lean.Json)) : String := (Lean.Json.mkObj fields).compress

private def link : String := line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("to", "p.f"), ("at", "a.go:1")]

private def reads (unit : String) (rels : List String) : List String := line [("unit", unit), ("asked", "file"), ("path", "a.go")] ::
  rels.map fun r => line [("unit", unit), ("rel", .str r), ("read", true)]

private def go : List String := ["uses", "can-be", "takes", "sends", "serves"]

/-- `mitos ask p.main`, where the reader for Go prints `reader`, and an extension for the calls of `bus.Publish` prints `extension`. -/
private def ask (c : Context) (name : String) (reader : List String) (extension : Option (List String) := none) (ext : String := "ext") (args : List String := ["p.main"]) : CheckM Ran := do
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
  exec p.dir "env" (#[s!"PATH={bin}:{(← IO.getEnv "PATH").getD ""}", s!"XDG_CACHE_HOME={dir / "cache"}", p.mitos.toString, "ask"] ++ args.toArray)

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
    complete "an extension that read its relation" (← ask c "ext" base (some (reads "ext" ["publishes"])))
    opened "an extension that prints nothing" (← ask c "nothing" base (some [])) "nobody read `publishes` in ext"
    -- A line with two meanings would lose one of them.
    let two (name : String) (fields : List (String × Lean.Json)) (kind field : String) : CheckM Unit := do
      let r ← ask c s!"two-{field}-{kind}" (line (("unit", "u") :: ("rel", "uses") :: fields) :: base)
      group name do r.code? 1; r.says ["the reader go failed", s!"a line is a {kind} and has `{field}`"]
    two "a name with a hole" [("name", "p.main"), ("in", "a.go"), ("hole", "cannot read a call"), ("from", "p.main")] "name" "from"
    two "a relation that was read, with a link" [("read", true), ("from", "p.main"), ("to", "p.lost"), ("at", "a.go:2")] "read" "at"
    two "a hole with a place" [("hole", "why"), ("at", "a.go:2")] "hole" "at"
    two "a link with a group" [("from", "p.main"), ("to", "p.g"), ("among", "g")] "link" "among"
    let bad (name why : String) (fields : List (String × Lean.Json)) : CheckM Unit := do
      let r ← ask c (name.replace " " "-") (line fields :: base)
      group name do r.code? 1; r.says ["the reader go failed", why]
    bad "a flag as a text" "Bool" [("group", "g"), ("words", .arr #["f"]), ("loosely", "true")]
    bad "a hole with two starts" "both `from` and `from-among`" [("unit", "u"), ("rel", "uses"), ("hole", "why"), ("from", "p.main"), ("from-among", "g")]
    complete "a list of names apart" (← ask c "apart" (line [("apart", "why"), ("names", .arr #["p.f"])] :: base))
    bad "a list apart with a unit" "a line is a list apart and has `unit`" [("apart", "why"), ("names", .arr #["p.f"]), ("unit", "u")]
    bad "a list apart without names" "a list apart has no names" [("apart", "why")]
    -- The sentence of a reader changes how an answer says it, and nothing of the answer.
    let hole (why : String) := line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("hole", .str why)]
    let says := line [("unless", "a cast lies"), ("holes", .arr #["a.go:2 casts", "a.go:3 casts"])]
    let casts := hole "a.go:2 casts" :: hole "a.go:3 casts" :: line [("unit", "u"), ("rel", "uses"), ("name", "p.far")] :: base
    group "a sentence for each hole" do (← ask c "sentence" (says :: casts)).says ["missing: none, unless a cast lies (2 places)\n"]
    group "a sentence for some holes" do
      (← ask c "sentence-some" (says :: hole "a.go:4 calls h" :: casts)).says ["missing: can be, for this reason. Else none, unless a cast lies (2 places)\n  ? a.go:4 calls h\n"]
    group "a no with a sentence" do (← ask c "sentence-no" (says :: casts) none "ext" ["p.main", "--to", "p.far"]).says ["no, unless a cast lies (2 places)"]
    group "without it" do (← ask c "sentence-without" casts none "ext" ["p.main", "--to", "p.far"]).says ["not known. No way is found"]
    for (name, args) in [("all", ["p.main"]), ("uses", ["p.main", "--direct"]), ("leads", ["p.main", "--to", "p.f"]), ("not", ["p.f", "--to", "p.main"]), ("unknown", ["p.main", "--to", "p.far"])] do
      group s!"with a sentence and without one: {name}" do
        let json (dir : String) (ls : List String) : CheckM Lean.Json := do IO.ofExcept (Lean.Json.parse (← ask c s!"sentence-{name}-{dir}" ls none "ext" (args ++ ["--json"])).out)
        let (without, with_) := (← json "without" casts, ← json "with" (says :: casts))
        let rest (j : Lean.Json) := ((j.getObj?.toOption.map (·.toList)).getD []).filter fun (k, _) => !["missing", "next", "result"].contains k
        expect "it has the answer" ((rest without).length > 3) without.compress
        expectEq "the rest is the same" ((rest with_).map fun (k, v) => (k, v.compress)) ((rest without).map fun (k, v) => (k, v.compress))
    bad "a sentence without words" "a sentence has to be one line" [("unless", " "), ("holes", .arr #["why"])]
    bad "a sentence without holes" "a sentence has no holes" [("unless", "a cast lies")]
    bad "a sentence with a unit" "a line is a sentence and has `unit`" [("unless", "a cast lies"), ("holes", .arr #["why"]), ("unit", "u")]
    -- A call that can be missing.
    let lost (name : String) (more : List (String × Lean.Json)) := ask c name (line (("unit", "u") :: ("call", true) :: more) :: base) (some (reads "ext" ["publishes"]))
    opened "a lost call by the end of its name" (← lost "end" [("hole", "cannot follow it"), ("to", "bus.Publish")]) "cannot follow it"
    opened "a lost call by its whole name" (← lost "whole" [("hole", "cannot follow it"), ("to", "a/bus.Publish")]) "cannot follow it"
    complete "a lost call of something else" (← lost "else" [("hole", "cannot follow it"), ("to", "a/omnibus.Publish")])
    group "a lost call without its reason" do (← lost "reason" [("hole", .mkObj [("why", "x")]), ("to", "bus.Publish")]).says ["the reader go failed"]
    opened "a call without its function" (← lost "to" [("from", "p.main")]) "gives a call and does not say of what"
    -- A hole for one file, and a name that was listed with two.
    let name (file : String) := line [("unit", "u"), ("rel", "uses"), ("name", "p.f"), ("in", file)]
    let hole := [line [("group", "g"), ("in", .arr #["a.go"])], line [("unit", "u"), ("rel", "uses"), ("from-among", "g"), ("hole", "a.go is not built")]]
    let main := line [("unit", "u"), ("rel", "uses"), ("name", "p.main"), ("in", "b.go")]
    complete "a name in the other file" (← ask c "other-file" (main :: name "b.go" :: hole ++ base))
    opened "a name in both files" (← ask c "both-files" (main :: name "a.go" :: name "b.go" :: hole ++ base)) "a.go is not built"
    opened "a name in both files, the other way round" (← ask c "both-files-2" (main :: name "b.go" :: name "a.go" :: hole ++ base)) "a.go is not built"
    let r ← ask c "same-name" base (some (reads "go" ["publishes"])) "go"
    group "an extension with the name of a reader" do r.code? 1; r.says ["the extension go has the name of a reader"]
    -- Holes at both ends: one after `p.main`, to `ga`, and one before `p.goal`, from `gb`.
    let group_ (g : String) (names : List String) := line [("group", g), ("names", .arr (names.map Lean.Json.str).toArray)]
    let listed := ["p.a", "p.b", "p.goal"].map fun (n : String) => line [("unit", "u"), ("rel", "uses"), ("name", n), ("in", "a.go")]
    let ends (name : String) (a b : List String) (more : List String) := ask c name (base ++ listed ++ [group_ "ga" a, group_ "gb" b,
      line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("among", "ga"), ("hole", "one end")],
      line [("unit", "u"), ("rel", "uses"), ("from-among", "gb"), ("to", "p.goal"), ("hole", "other end")]] ++ more) none "ext" ["p.main", "--to", "p.goal"]
    let all := line [("unit", "u"), ("listed", true)]
    group "holes that cannot meet" do (← ends "ends-apart" ["p.a"] ["p.b"] [all]).says ["p.goal? no"]
    let open_ (name file : String) (a b more : List String) : CheckM Unit := do
      let r ← ends file a b more
      group name do r.says ["not known", "one end"]
    open_ "holes that meet" "ends-meet" ["p.a"] ["p.a"] [all]
    open_ "holes with a known link between them" "ends-link" ["p.a"] ["p.b"] [all, line [("unit", "u"), ("rel", "uses"), ("from", "p.a"), ("to", "p.b"), ("at", "a.go:3")]]
    open_ "a name that nobody listed can be between them" "ends-unlisted" ["p.a"] ["p.b"] []
    open_ "another unit without its whole list" "ends-unit" ["p.a"] ["p.b"] (all :: reads "v" go)
    -- Teleport has 5,000 groups and 27,000 names in one answer. To ask of each name if it is in each group took minutes (#1916).
    let many := (List.range 20000).map fun i => line [("unit", "u"), ("rel", "uses"), ("from", "p.main"), ("to", s!"p.f{i}"), ("at", "a.go:1")]
    let groups := (List.range 3000).flatMap fun i =>
      let g := s!"g{i}"
      -- Only the last one has a name that is there: `under` and `words` both have to fit.
      let word := if i == 2999 then "f7" else s!"h{i}"
      [line [("group", g), ("under", .arr #["p", "q"]), ("words", .arr #[.str word, "f8x"])],
        line [("unit", "u"), ("rel", "uses"), ("from-among", g), ("hole", s!"nobody read {g}.")]]
    let start ← IO.monoMsNow
    let r ← ask c "many" (many ++ groups ++ base)
    let took := (← IO.monoMsNow) - start
    opened "a group that has one of many names" r "nobody read g2999."
    group "groups that have none of them" do
      r.silent "nobody read g0."
      expect "takes less than 15 s" (took < 15000) s!"it took {took} ms"

end CliTest.Suite
