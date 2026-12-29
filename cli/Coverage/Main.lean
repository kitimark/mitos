module

public import Coverage.Run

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
  mitos-coverage list [--gaps]
      What is stored, without running anything. --gaps shows only what mitos cannot do.

Both take --cases <folder> for another folder than eval/coverage/ of this checkout.
`run` exits 1 if a result got worse, if a case is bad or on an error."

structure Options where
  words : List String := []
  mitos : String := "mitos"
  save : Option String := none
  gaps : Bool := false
  cases : Option String := none

private def options (o : Options) : List String → Except String Options
  | [] => pure o
  | "--gaps" :: as => options { o with gaps := true } as
  | "--mitos" :: v :: as => options { o with mitos := v } as
  | "--save" :: v :: as => options { o with save := some v } as
  | "--cases" :: v :: as => options { o with cases := some v } as
  | a :: as => if a.startsWith "-" then throw s!"{a} is no option, or its value is missing" else options { o with words := o.words ++ [a] } as

private def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

private def Change.word : Change → String
  | .new => "NEW" | .same => "" | .better => "BETTER" | .worse => "WORSE" | .other => "OTHER"

/-- How many of each result a language has in one direction. -/
private def count (way : String) (rs : List Result) : String :=
  let each := Result.all.filterMap fun r => let n := rs.count r; if n == 0 then none else some s!"{n} {r.word}"
  s!"{pad 6 way} right {rs.countP (·.right)} of {rs.length}: {", ".intercalate each}"

private def run (f : Folder) (o : Options) : IO UInt32 := do
  if o.save.isSome && !o.words.isEmpty then throw (.userError "--save needs all cases, so it takes no word")
  -- The cases run in other folders, where a path from here would lead to nothing.
  let mitos ← if o.mitos.contains '/' then pure (← IO.FS.realPath o.mitos).toString else pure o.mitos
  let before ← f.stored
  let began ← IO.monoMsNow
  let ran ← f.run mitos (← f.names o.words)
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
  IO.FS.writeFile f.today (Stored.text ⟨version, rows⟩)
  return 0

private def list (f : Folder) (gaps : Bool) : IO UInt32 := do
  let before ← f.stored
  for name in ← f.names [] do
    let c ← match ← f.load name with
      | .ok c => pure c
      | .error e => throw (.userError s!"{name}: {e}")
    let got := before.rows.lookup name
    unless gaps && got.any fun r => r.to.right && r.back.right do
      let word (way : Results → Result) := (got.map fun r => (way r).word).getD "not run"
      IO.println s!"{pad 34 name} {pad 9 (word (·.to))} {pad 9 (word (·.back))} {c.form}{(c.issue.map (s!" ({·})")).getD ""}"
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
    | "list" :: as => let o ← IO.ofExcept (options {} as); list (← folder o) o.gaps
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos-coverage: {e}"; return 1
