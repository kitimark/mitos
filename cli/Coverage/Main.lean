module

public import Coverage.Compiled
public import Coverage.Ran
public import Coverage.Forms
public import Coverage.RandomLean
public import Coverage.StaleWorlds

public section

/-!
# `mitos-coverage`

What `mitos` can follow and what it cannot. `eval/coverage/README.md` says how to use it.
-/

namespace Coverage
open System (FilePath)

def usage : String := "mitos-coverage: what `mitos` can follow and what it cannot, one small program for each form of code

  mitos-coverage run [<word>...] [--mitos <program>] [--save <version>]
      Run the cases with one of these words in the name, such as `go/` or `iterator`, or all, and compare with today.tsv.
      --mitos tests another program than the first `mitos` on PATH. --save writes the results of all cases to today.tsv, with the name of the version.
  mitos-coverage project <name>... [--checkout <folder>] [--mitos <program>] [--save <version>]
      Ask the questions about a project of somebody else, such as `raft`, and compare with its stored results. The project is fetched at one
      commit. With --checkout it is taken from a checkout that has this commit, and that one is not changed.
  mitos-coverage list [--gaps]
      What is stored, without running anything. --gaps shows only what mitos cannot do.

  mitos-coverage gaps
      The same in numbers, as Markdown: how much is right for each language and question, and the gaps in groups by their cause.
  mitos-coverage forms [go|ts|lean]
      Ask the compilers of this machine which forms of code they know, and compare with forms/. Exits 1 if one of them has no row there.
  mitos-coverage random <go|ts|lean|c|cpp> [--seed <number>] [--count <number>] [--keep <folder>] [--mitos <program>]
      Make programs that nobody chose, 300 of them if --count does not say another number, run each to see what is true, and ask mitos.
      The same seed gives the same programs. --keep writes each program with a wrong or open answer to a folder, as a case.
  mitos-coverage stale <go|ts|pnpm|yarn|lean|c> [--while] [--seed <number>] [--count <number>] [--steps <number>] [--mitos <program>]
      Change a project by chance, and ask after each step if the answers are those of a `mitos` that kept nothing. 20 projects with 10 steps each
      if nothing else is said. Exits 1 if an old answer stayed. --while: somebody edits while `mitos` reads, and the answer has to be for one state or to say so.
  mitos-coverage compiled <go|lean> <checkout>
      Compare the links of the reader with the direct calls that the compiler wrote into its files. Exits 1 if the reader lacks one and has no hole for it.
  mitos-coverage ran <checkout> <folder>... --tests '<command>'
      Run the tests of a TypeScript project in a copy where each function in these folders, but for the tests themselves, writes down who called it,
      and compare with the links of the reader. Exits 1 if an answer that says it is complete lacks a call that ran. The packages of the project have to be installed.

All take --cases <folder> for another folder than eval/coverage/ of this checkout.
`run` and `project` exit 1 if a result got worse, if a case is bad, if something is stored that nobody asks any more, or on an error.
--save does not write an `error` that is not stored already, since a program that does not work would replace each result."

structure Options where
  words : List String := []
  mitos : String := "mitos"
  save : Option String := none
  gaps : Bool := false
  during : Bool := false
  cases : Option String := none
  checkout : Option String := none
  seed : Nat := 1
  count : Option Nat := none
  steps : Nat := 10
  keep : Option String := none
  tests : Option String := none

private def options (o : Options) : List String → Except String Options
  | [] => pure o
  | "--gaps" :: as => options { o with gaps := true } as
  | "--while" :: as => options { o with during := true } as
  | a :: as => do
    if !a.startsWith "-" then return ← options { o with words := o.words ++ [a] } as
    let number (v : String) : Except String Nat := match v.toNat? with
      | some (n + 1) => pure (n + 1)
      | _ => throw s!"{a} needs a number above 0, and not {v}"
    if a == "--seed" || a == "--count" || a == "--steps" then
      let v :: rest := as | throw s!"the value of {a} is missing"
      let n ← number v
      return ← options (if a == "--seed" then { o with seed := n } else if a == "--steps" then { o with steps := n } else { o with count := some n }) rest
    let set : String → Options ← match a with
      | "--keep" => pure fun v => { o with keep := some v }
      | "--tests" => pure fun v => { o with tests := some v }
      | "--mitos" => pure fun v => { o with mitos := v }
      | "--save" => pure fun v => { o with save := some v }
      | "--cases" => pure fun v => { o with cases := some v }
      | "--checkout" => pure fun v => { o with checkout := some v }
      | _ => throw s!"{a} is no option"
    match as with
    -- Another option here means that the value was forgotten.
    | v :: as => if v.startsWith "-" then throw s!"the value of {a} is missing" else options (set v) as
    | [] => throw s!"the value of {a} is missing"

private def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

private def Change.word : Change → String
  | .new => "NEW" | .same => "" | .better => "BETTER" | .worse => "WORSE" | .other => "OTHER"

/-- How many of each result a language has in one direction. -/
private def count (way : String) (rs : List Result) : String :=
  let each := Result.all.filterMap fun r => let n := rs.count r; if n == 0 then none else some s!"{n} {r.word}"
  s!"{pad 6 way} right {rs.countP (·.right)} of {rs.length}: {", ".intercalate each}"

/-- The programs run in other folders, where a path from here would lead to nothing. -/
private def Options.program (o : Options) : IO String := do
  if o.mitos.contains '/' then return (← IO.FS.realPath o.mitos).toString else return o.mitos

/-- What must not be saved: an `error` that is not stored already. Each line names what was asked. -/
private def newErrors (before now : List (String × List Result)) : List String :=
  (now.filter fun (asked, rs) => rs.contains .error && !((before.lookup asked).getD []).contains .error).map (·.1)

/-- Whether the results can be saved, and why not. -/
private def maySave {α : Type} (format : Format α) (before now : List (String × α)) : IO Bool := do
  let plain := List.map fun (asked, r) => (asked, format.write r)
  let bad := newErrors (plain before) (plain now)
  if bad.isEmpty then return true
  IO.println s!"Not saved, because {Cli.many bad.length "answer"} cannot be used, and before there was none like it. If `mitos` really has this fault, write the line by hand."
  return false

private def run (f : Folder) (o : Options) : IO UInt32 := do
  if o.save.isSome && !o.words.isEmpty then throw (.userError "--save needs all cases, so it takes no word")
  let before ← f.today.load
  let began ← IO.monoMsNow
  let all ← f.names []
  let ran ← f.run (← o.program) (← f.names o.words)
  let mut worse := []
  for r in ran do
    match r.results with
    | .error why => worse := r.name :: worse; IO.println s!"{pad 34 r.name} BAD CASE: {why}"
    | .ok now =>
      let c := change (before.rows.lookup r.name) now
      if c == .worse then worse := r.name :: worse
      IO.println s!"{pad 34 r.name} {pad 9 now.to.word} {pad 9 now.back.word} {pad 7 c.word} {r.form}"
      for w in r.why do IO.println s!"    {w}"
  let gone := (before.rows.map (·.1)).filter (!all.contains ·)
  for name in gone do IO.println s!"{pad 34 name} GONE: it is stored, and there is no such case"
  IO.println ""
  for l in languages do
    let mine := (ran.filter (·.name.startsWith (l.name ++ "/"))).filterMap (·.results.toOption)
    unless mine.isEmpty do
      IO.println s!"{l.name} {count "--to" (mine.map (·.to))}"
      IO.println s!"{l.name} {count "--back" (mine.map (·.back))}"
  worse := gone.reverse ++ worse
  let verdict := if worse.isEmpty then "Nothing got worse." else s!"WORSE, bad or gone: {", ".intercalate worse.reverse}"
  IO.println s!"{Cli.many ran.length "case"} in {((← IO.monoMsNow) - began) / 1000} s. {verdict}"
  let some version := o.save | return if worse.isEmpty then 0 else 1
  let rows := ran.filterMap fun r => r.results.toOption.map (r.name, ·)
  if rows.length != ran.length then IO.println "Not saved, because a case is bad."; return 1
  unless ← maySave casesFormat before.rows rows do return 1
  f.today.save ⟨version, rows⟩
  return 0

/-- A change of one result. -/
private def changeOf (before : Option Result) (now : Result) : Change := change (before.map fun r => ⟨r, r⟩) ⟨now, now⟩

private def project (f : Folder) (o : Options) : IO UInt32 := do
  if o.words.isEmpty then throw (.userError s!"say which project. There are {", ".intercalate (← f.projects)}")
  if o.checkout.isSome && o.words.length != 1 then throw (.userError "--checkout is for one project")
  let mitos ← o.program
  let worse ← IO.mkRef 0
  let failed ← IO.mkRef false
  for p in ← o.words.mapM f.project do
    let file := f.projectResults p.name
    let before ← file.load
    let all ← IO.mkRef []
    p.run mitos (o.checkout.map (⟨·⟩)) fun rs why => do
      all.modify (· ++ rs)
      if let some (asked, _) := rs.head? then IO.println s!"{p.name}: mitos ask {(asked.splitOn "\t").headD ""}"
      for w in why do IO.println s!"    {w}"
      for (asked, now) in rs do
        let c := changeOf (before.rows.lookup asked) now
        if c == .worse then worse.modify (· + 1)
        IO.println s!"  {pad 9 now.word} {pad 7 c.word} {(asked.splitOn "\t").getLastD ""}"
    let rs ← all.get
    IO.println s!"{p.name} {count "names" (rs.map (·.2))}"
    let gone := (before.rows.map (·.1)).filter (!p.asked.contains ·)
    for asked in gone do IO.println s!"  GONE: it is stored, and nobody asks it: {asked.replace "\t" ": "}"
    worse.modify (· + gone.length)
    if let some version := o.save then
      if ← maySave projectFormat before.rows rs then file.save ⟨version, rs⟩ else failed.set true
  let n ← worse.get
  IO.println (if n == 0 then "Nothing got worse." else s!"{Cli.many n "result"} got WORSE or are gone.")
  return if ← failed.get then 1 else if n == 0 || o.save.isSome then 0 else 1

private def list (f : Folder) (gaps : Bool) : IO UInt32 := do
  let before ← f.today.load
  for name in ← f.names [] do
    let c ← match ← f.load name with
      | .ok c => pure c
      | .error e => throw (.userError s!"{name}: {e}")
    let got := before.rows.lookup name
    unless gaps && got.any fun r => r.to.right && r.back.right do
      let word (way : Results → Result) := (got.map fun r => (way r).word).getD "not run"
      IO.println s!"{pad 34 name} {pad 9 (word (·.to))} {pad 9 (word (·.back))} {c.form}{((c.cause <|> c.issue).map (s!" ({·})")).getD ""}"
  for name in ← f.projects do
    let p ← f.project name
    let before ← (f.projectResults name).load
    for asked in p.asked do
      let got := before.rows.lookup asked
      unless gaps && got.any (·.right) do
        IO.println s!"{pad 34 name} {pad 9 ((got.map (·.word)).getD "not run")} {" of ".intercalate (asked.splitOn "\t").reverse}"
  return 0

private def random (o : Options) : IO UInt32 := do
  let [language] := o.words | throw (.userError "say one language: go, ts, lean, c or cpp")
  let some v := Random.makers.find? (·.language == language) | throw (.userError s!"no programs are made for {language}. There are {", ".intercalate (Random.makers.map (·.language))}")
  let began ← IO.monoMsNow
  let count := o.count.getD 300
  let (ran, bad) ← Random.tryAll (← o.program) v o.seed count
  if let some dir := o.keep then
    IO.FS.createDirAll (dir : FilePath)
    for t in ran do
      unless t.results.worst.right do IO.FS.writeFile ((dir : FilePath) / s!"{(t.name.splitOn "/").getLastD ""}.txt") t.text
  IO.println (Random.report language ran)
  for b in bad do IO.println s!"BAD PROGRAM: {b}"
  IO.println s!"{Cli.many ran.length "program"}, seeds {o.seed} to {o.seed + count - 1}, in {((← IO.monoMsNow) - began) / 1000} s."
  return if bad.isEmpty then 0 else 1

private def stale (o : Options) : IO UInt32 := do
  let some cli := (List.range 4).foldlM (fun (p : FilePath) _ => p.parent) (← IO.appPath) | throw (.userError "this program is not in a checkout")
  let all ← Stale.worlds cli
  let [language] := o.words | throw (.userError s!"say one project: {", ".intercalate (all.map (·.name))}")
  let some w := all.find? (·.name == language) | throw (.userError s!"no project {language}. There are {", ".intercalate (all.map (·.name))}")
  let began ← IO.monoMsNow
  let program ← o.program
  IO.println s!"The program: {(← Cli.sh "sh" #["-c", "command -v \"$1\"", "sh", program]).trimAscii}\n"
  let hs ← Stale.tryAll program w o.seed (o.count.getD 20) o.steps (during := o.during)
  IO.print (Stale.report language hs)
  IO.println s!"\nSeeds {o.seed} to {o.seed + hs.length - 1}, in {((← IO.monoMsNow) - began) / 1000} s."
  return if hs.all (·.found.isEmpty) then 0 else 1

end Coverage

open Coverage in
public def main (args : List String) : IO UInt32 := do
  try
    let folder (o : Options) : IO Folder := do
      if let some c := o.cases then return ⟨c⟩
      -- `<checkout>/cli/.lake/build/bin/mitos-coverage`
      let some repo := (List.range 5).foldlM (fun (p : System.FilePath) _ => p.parent) (← IO.appPath)
        | throw (.userError "this program is not in a checkout, so --cases has to name the folder")
      return ⟨repo / "eval" / "coverage"⟩
    match args with
    | "run" :: as => let o ← IO.ofExcept (options {} as); run (← folder o) o
    | "project" :: as => let o ← IO.ofExcept (options {} as); project (← folder o) o
    | "random" :: as => random (← IO.ofExcept (options {} as))
    | "stale" :: as => stale (← IO.ofExcept (options {} as))
    | "list" :: as => let o ← IO.ofExcept (options {} as); list (← folder o) o.gaps
    | "gaps" :: as => let f ← folder (← IO.ofExcept (options {} as)); IO.print ((← f.gaps) ++ (← f.formsText)); return 0
    | "forms" :: as =>
      let o ← IO.ofExcept (options {} as)
      if let some w := o.words.find? fun w => listers.all (·.language != w) then throw (.userError s!"{w} is none of {", ".intercalate (listers.map (·.language))}")
      let f ← folder o
      let wrong ← f.checkForms o.words
      IO.println (← f.formsText)
      for w in wrong do IO.println w
      IO.println (if wrong.isEmpty then "Each form that a compiler knows has a row." else s!"{Cli.many wrong.length "row"} missing or wrong.")
      return if wrong.isEmpty then 0 else 1
    | "ran" :: as =>
      let o ← IO.ofExcept (options {} as)
      let (root :: folder :: folders, some tests) := (o.words, o.tests) | throw (.userError "say a checkout, at least one folder in it, and --tests '<command>'")
      Ran.compare root (folder :: folders) tests
    | ["compiled", language, root] => Compiled.compare language root
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos-coverage: {e}"; return 1
