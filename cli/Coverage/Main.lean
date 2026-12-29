module

public import Coverage.Project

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

All take --cases <folder> for another folder than eval/coverage/ of this checkout.
`run` and `project` exit 1 if a result got worse, if a case is bad or on an error."

structure Options where
  words : List String := []
  mitos : String := "mitos"
  save : Option String := none
  gaps : Bool := false
  cases : Option String := none
  checkout : Option String := none

private def options (o : Options) : List String → Except String Options
  | [] => pure o
  | "--gaps" :: as => options { o with gaps := true } as
  | "--mitos" :: v :: as => options { o with mitos := v } as
  | "--save" :: v :: as => options { o with save := some v } as
  | "--cases" :: v :: as => options { o with cases := some v } as
  | "--checkout" :: v :: as => options { o with checkout := some v } as
  | a :: as => if a.startsWith "-" then throw s!"{a} is no option, or its value is missing" else options { o with words := o.words ++ [a] } as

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

private def run (f : Folder) (o : Options) : IO UInt32 := do
  if o.save.isSome && !o.words.isEmpty then throw (.userError "--save needs all cases, so it takes no word")
  let before ← f.today.load
  let began ← IO.monoMsNow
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
  IO.println ""
  for l in languages do
    let mine := (ran.filter (·.name.startsWith (l.name ++ "/"))).filterMap (·.results.toOption)
    unless mine.isEmpty do
      IO.println s!"{l.name} {count "--to" (mine.map (·.to))}"
      IO.println s!"{l.name} {count "--back" (mine.map (·.back))}"
  let verdict := if worse.isEmpty then "Nothing got worse." else s!"WORSE or bad: {", ".intercalate worse.reverse}"
  IO.println s!"{Cli.many ran.length "case"} in {((← IO.monoMsNow) - began) / 1000} s. {verdict}"
  let some version := o.save | return if worse.isEmpty then 0 else 1
  let rows := ran.filterMap fun r => r.results.toOption.map (r.name, ·)
  if rows.length != ran.length then IO.println "Not saved, because a case is bad."; return 1
  f.today.save ⟨version, rows⟩
  return 0

/-- A change of one result. -/
private def changeOf (before : Option Result) (now : Result) : Change := change (before.map fun r => ⟨r, r⟩) ⟨now, now⟩

private def project (f : Folder) (o : Options) : IO UInt32 := do
  if o.words.isEmpty then throw (.userError s!"say which project. There are {", ".intercalate (← f.projects)}")
  if o.checkout.isSome && o.words.length != 1 then throw (.userError "--checkout is for one project")
  let mitos ← o.program
  let worse ← IO.mkRef 0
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
    if let some version := o.save then file.save ⟨version, rs⟩
  let n ← worse.get
  IO.println (if n == 0 then "Nothing got worse." else s!"{Cli.many n "result"} got WORSE.")
  return if n == 0 || o.save.isSome then 0 else 1

private def list (f : Folder) (gaps : Bool) : IO UInt32 := do
  let before ← f.today.load
  for name in ← f.names [] do
    let c ← match ← f.load name with
      | .ok c => pure c
      | .error e => throw (.userError s!"{name}: {e}")
    let got := before.rows.lookup name
    unless gaps && got.any fun r => r.to.right && r.back.right do
      let word (way : Results → Result) := (got.map fun r => (way r).word).getD "not run"
      IO.println s!"{pad 34 name} {pad 9 (word (·.to))} {pad 9 (word (·.back))} {c.form}{(c.issue.map (s!" ({·})")).getD ""}"
  for name in ← f.projects do
    let p ← f.project name
    let before ← (f.projectResults name).load
    for asked in p.asked do
      let got := before.rows.lookup asked
      unless gaps && got.any (·.right) do
        IO.println s!"{pad 34 name} {pad 9 ((got.map (·.word)).getD "not run")} {" of ".intercalate (asked.splitOn "\t").reverse}"
  return 0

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
    | "list" :: as => let o ← IO.ofExcept (options {} as); list (← folder o) o.gaps
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos-coverage: {e}"; return 1
