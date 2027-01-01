module

public import CliTest.Kit
public import Coverage.RandomLean

public section

/-!
# Programs that a seed makes

Only that the same seed gives the same program, that each part is used, and that the command works. The rate itself is measured by hand
(`eval/coverage/README.md`), because 300 programs take minutes.
-/

namespace CliTest.Suite
open Coverage Coverage.Random

def random : Suite where
  name := "Random"
  run c := do
    let parts (places steps lasts : List String) := places.map (s!"place: {·}") ++ steps ++ lasts.map (s!"end: {·}")
    let allOf := fun (v : Vocabulary) => parts (v.places.toList.map (·.name)) (v.steps.toList.map (·.name)) (v.lasts.toList.map (·.name))
    let all := (goMore :: vocabularies).map allOf ++
      [parts (leanPlaces.toList.map (·.name)) (leanSteps.toList.map (·.name)) (leanLasts.toList.map (·.name) ++ leanPlaces.toList.filterMap fun p => p.proof.map (·.replace "¹" "")).eraseDups] ++ cVocabularies.map allOf
    for (v, all) in makers.zip all do
      group v.language do
        let made := (List.range 3000).map v.program
        let used := (made.flatMap (·.steps)).eraseDups
        expectEq "each part is used" (all.filter (!used.contains ·)) []
        expect "no two parts have one name" (decide all.Nodup)
        let lines (m : Made) := m.files.flatMap (·.lines)
        let signs := if v.language == "lean" then "¹²³⁴" else if v.language == "c" || v.language == "cpp" then "@¤" else "#%@"
        let left := made.zipIdx.filter fun (m, _) => (lines m).any fun l => signs.toList.any (l.contains ·)
        expectEq "a sign that is not filled in" (left.map (·.2)) []
        expectEq "is no case" ((List.range 100).filter fun n => (caseOf v n).toOption.isNone) []
        let texts := (made.take 300).map lines
        expect "most programs are new" (texts.eraseDups.length > 250) (toString texts.eraseDups.length)
    group "the calls of the compiled code" do
      let code := "package main\n\nimport \"example.test/v/p\"\n\ntype T struct{ p.Box[int] }\n\nfunc (T) Do() { func() { made() }() }\nfunc made() { T{}.Get() }\nfunc main() { T{}.Do() }\n"
      let p ← c.project "compiled" [("go.mod", "module example.test/v\n\ngo 1.24\n"), ("a.go", code), ("p/p.go", "package p\n\ntype Box[V any] struct{ v V }\n\nfunc (b Box[V]) Get() V { return b.v }\n")]
      let compiled := exec p.dir (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString #["compiled", "go", "."]
      let r ← compiled; r.code? 0; r.says ["3 direct calls in compiled code, 0 of them the reader lacks"]
      p.write "a.go" "package main\n\nfunc main() {}\n"
      let r ← compiled; r.code? 1; r.says ["nothing was compared"]
    let mitos := (c.cli / ".lake" / "build" / "bin" / "mitos").toString
    let call (args : List String) : IO Ran := exec c.tmp (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString ("random" :: args).toArray
    group "the command" do
      let keep := c.tmp / "keep"
      let ask := ["go", "--seed", "7", "--count", "8", "--mitos", mitos, "--keep", keep.toString]
      let r ← call ask; r.code? 0; r.says ["## go", "| all, ask start --to target | 8 |", "8 programs, seeds 7 to 14"]
      let table (r : Ran) := (r.out.splitOn "\n\n").dropLast
      expectEq "the same seeds give the same table" (table (← call ask)) (table r)
      -- What it keeps is a case, and its `true:` is what the program does.
      for e in ← keep.readDir do
        match readCase s!"go/{e.fileName}" (← IO.FS.readFile e.path) with
        | .error why => expect s!"{e.fileName} is a case" false why
        | .ok c =>
          let ran ← runCase mitos c
          expect s!"{e.fileName} is right about itself" ran.results.isOk (match ran.results with | .error why => why | .ok _ => "")
      for (args, why) in [(["java"], "no programs are made for java"), ([], "say one language"), (["go", "--count", "0"], "--count needs a number above 0"), (["go", "--seed"], "the value of --seed is missing")] do
        let r ← call args; r.code? 1; r.says [why]

end CliTest.Suite
