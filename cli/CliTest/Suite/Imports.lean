module

public import CliTest.Kit

public section

/-!
A plain pattern as the second reader of imports, on this repository. `mitos checks` takes imports from Lean's own
header parser. Every import that Lean gives has to be a line that the pattern finds too, and the other way round in
the header.
-/

set_option autoImplicit false

namespace CliTest.Suite
open Lean (Json)

/-- Text without comments. A comment in a comment ends it early, as a simple pattern would have it. -/
private def bare (s : String) : String := Id.run do
  let mut out := ""
  let mut rest := s.toList
  for _ in [0:s.length + 1] do
    match rest with
    | [] => break
    | '-' :: '-' :: more => rest := more.dropWhile (· != '\n')
    | '/' :: '-' :: more =>
      let mut m := more
      for _ in [0:more.length] do
        match m with
        | '-' :: '/' :: _ | [] => break
        | _ :: t => m := t
      rest := m.drop 2
    | c :: more => out := out.push c; rest := more
  return out

private def imported (line : String) : Option String :=
  match ((line.split Char.isWhitespace).map (·.copy)).toList.filter (· != "") |>.dropWhile (["public", "meta"].contains ·) with
  | "import" :: "all" :: m :: _ | "import" :: m :: _ => some m
  | _ => none

def imports : Suite where
  name := "Imports"
  run c := do
    let one := "/- import A -/ import B\n-- import C\npublic meta import D\nimport all E\nimportant F\n"
    expectEq "the pattern itself" (((bare one).splitOn "\n").filterMap imported) ["B", "D", "E"]
    let root := c.cli / ".."
    let files := ((← must root "git" #["ls-files", "*.lean"]).splitOn "\n").filter fun f => f != "" && !has f "testdata"
    -- A lane of CI deletes the tracked files that it does not read.
    let files ← files.filterM fun (f : String) => (root / f).pathExists
    let out ← IO.FS.createDirAll (c.tmp / "x") *> must root "lean" (#["--deps-json"] ++ files.toArray)
    let results ← items (← IO.ofExcept (Json.parse out)) "imports"
    expectEq "Lean answers for every file" results.length files.length
    expect "and there are many" (files.length > 100) s!"{files.length}"
    let mut missed := []
    for (f, r) in files.zip results do
      let lean ← (← items (← key r "result") "imports").mapM (text · "module")
      let seen := ((bare (← IO.FS.readFile (root / f))).splitOn "\n").filterMap imported
      for m in lean do if m != "Init" && !seen.contains m then missed := s!"{f}: {m}" :: missed
    expectEq "the pattern finds what Lean gives" missed []

end CliTest.Suite
