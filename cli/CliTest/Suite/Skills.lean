module

public import CliTest.Kit

public section

/-! The skills for agents stay small, and say nothing that the program does not have. -/

set_option autoImplicit false

namespace CliTest.Suite

/-- Every second part between two marks. -/
private def between (mark text : String) : List String :=
  let rec odd : List String → List String
    | _ :: x :: xs => x :: odd xs
    | _ => []
  odd (text.splitOn mark)

private def field (text key : String) : Option String :=
  (text.splitOn "\n").findSome? fun l => if l.startsWith s!"{key}: " then some ((l.drop (key.length + 2)).copy) else none

/-- What is wrong with one skill. -/
private def wrong (name text usage source : String) (files : List String) : List String := Id.run do
  let mut out := []
  if field text "name" != some name then out := out ++ ["its name is not its folder"]
  if ((field text "description").getD "").length > 330 then out := out ++ ["its description is long, and every session pays for it"]
  if text.utf8ByteSize > 1700 then out := out ++ [s!"{text.utf8ByteSize} bytes. Split it by what an agent wants to do"]
  for l in (text.splitOn "](../").drop 1 do
    let f := (l.splitOn ")").headD ""
    unless files.contains f do out := out ++ [s!"no file {f}"]
  let fences := between "```" text
  let spans := between "`" (text.replace "```" "")
  let lines := fences.flatMap (·.splitOn "\n") ++ spans
  for l in lines do
    if l.startsWith "mitos " then
      let c := ((l.splitOn " ").getD 1 "")
      unless has usage s!"mitos {c}" do out := out ++ [s!"no command {c}"]
  let captions := spans.filter fun s => (s.length > 3 && s.any (·.isUpper) && s.all fun ch => ch.isUpper || ch == ' ') || s == "look first at" || s == "Further away"
  for s in captions do unless has source s do out := out ++ [s!"the program never says {s}"]
  -- The keys that are explained in a list.
  for l in (text.splitOn "   - `").drop 1 do
    let k := (l.splitOn "`").headD ""
    unless has source s!"`{k}" do out := out ++ [s!"mitos.toml has no key {k}"]
  return out

def skills : Suite where
  name := "Skills"
  run c := do
    let dir := c.cli / "skills"
    let names := (← dir.readDir).toList.map (·.fileName)
    let files := names.map (· ++ "/SKILL.md")
    let usage := (← exec c.tmp (c.cli / ".lake/build/bin/mitos").toString #["--help"]).out
    let mut source := ""
    for f in ← (c.cli / "Cli").readDir do
      if f.path.extension == some "lean" then source := source ++ (← IO.FS.readFile f.path)
    let setup ← IO.FS.readFile (c.cli / "Cli" / "Setup.lean")
    expect "there are skills" (names.length ≥ 3)
    for n in names do
      let text ← IO.FS.readFile (dir / n / "SKILL.md")
      expectEq n (wrong n text usage source files) []
      expect s!"setup installs {n}" (has setup s!"skills/{n}/SKILL.md")
    group "it finds each mistake" do
      let good ← IO.FS.readFile (dir / "mitos-checks" / "SKILL.md")
      let bad (what text part : String) :=
        let got := wrong "mitos-checks" text usage source files
        expect what (got.any (has · part)) s!"{got}"
      bad "a name" (good.replace "name: mitos-checks" "name: mitos") "not its folder"
      bad "a long text" (good ++ good) "Split it"
      bad "a long description" (good.replace "Lists" (String.join (List.replicate 60 "Lists "))) "every session"
      bad "a dead link" (good.replace "../mitos-setup" "../mitos-gone") "no file mitos-gone"
      bad "a command" (good.replace "mitos run" "mitos walk") "no command walk"
      bad "a caption" (good.replace "NO CHECK BUILDS" "NOTHING BUILDS") "never says NOTHING"
      bad "a key" (good ++ "\n   - `colour`: x\n") "no key colour"

end CliTest.Suite
