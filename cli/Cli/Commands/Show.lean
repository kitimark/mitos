module

public import Cli.Commands.Forms
public import Cli.Commands.At.Hit
import Cli.Code

public section

/-!
# `mitos show`

It needs no facts of a reader. Git finds the files with the word, their text is parsed as it is now, and nothing is kept.
-/

namespace Cli.Commands
open Decl

/-- The submodules right in this one, or in the repository itself, that have their files here. -/
private def submodules (root folder : String) : IO (List String) := do
  let here := if folder == "" then root else s!"{root}/{folder}"
  unless ← System.FilePath.pathExists s!"{here}/.gitmodules" do return []
  let out ← IO.Process.output { cmd := "git", cwd := some here, args := #["config", "-z", "-f", ".gitmodules", "--get-regexp", "^submodule\\..*\\.path$"] }
  let paths := (out.stdout.splitOn "\x00").filterMap fun l => match l.splitOn "\n" with | _ :: path@(_ :: _) => some (join folder ("\n".intercalate path)) | _ => none
  paths.filterM fun p => System.FilePath.pathExists s!"{root}/{p}/.git"

/-- All files, with those of the submodules. -/
private partial def allFiles (root : String) (folder : String := "") : IO (List String) := do
  let own ← files (if folder == "" then root else s!"{root}/{folder}")
  return own.map (join folder) ++ (← (← submodules root folder).mapM (allFiles root ·)).flatten

/-- The files with this word that `show` can read, tracked or new, also in each submodule that is here. A file that Git takes for a binary one can be
code that a program made. -/
private partial def withWord (root : String) (pattern : Bool) (word : String) (folder : String := "") : IO (List String) := do
  let ends := showers.flatMap (·.endings.map ("*" ++ ·))
  let here := if folder == "" then root else s!"{root}/{folder}"
  let out ← IO.Process.output { cmd := "git", cwd := some here, args := #["grep", "--untracked", "-alzF"] ++ (if pattern then #[] else #["-w"]) ++ #["-e", word, "--"] ++ ends.toArray }
  -- Git ends with 1 if it found nothing.
  if out.exitCode > 1 then throw (.userError s!"git grep: {out.stderr.trimAscii}")
  let own := ((out.stdout.splitOn "\x00").filter (· != "")).map (join folder)
  let inside ← (← submodules root folder).mapM (withWord root pattern word ·)
  return own ++ inside.flatten

/-- Where `show` looks. -/
private structure Where where
  root : String
  readers : List String
  folders : List String

private def Where.has (w : Where) (f : String) : Bool := ofLangs w.readers f && inFolders w.folders f

private def placeOf (d : Decl) : String := s!"{d.file}:{d.first}" ++ if d.last == d.first then "" else s!"-{d.last}"

private def list (ds : List Decl) (limit : Nat := 20) : List String :=
  (ds.take limit).map (fun d => s!"  {d.name}  {placeOf d}") ++ if ds.length > limit then [s!"  … and {ds.length - limit} more"] else []

/-- One question: what to show, and what to say before it. -/
private def atLine (root file : String) (line last : Nat) : IO (List Decl × List String) := do
  let here := (← (fromRoot root file).toBaseIO).toOption.getD file
  let file ← if ← System.FilePath.pathExists s!"{root}/{here}" then pure here else
    match (← allFiles root).filter (·.endsWith ("/" ++ clean file)) with
    | [f] => pure f
    | [] => throw (.userError s!"there is no file {file}")
    | fs => throw (.userError ("\n".intercalate (s!"{fs.length} files end with {file}. Which one?" :: (fs.take 20).map ("  " ++ ·))))
  unless showers.any (·.reads file) do throw (.userError s!"{file} is in no language that `mitos show` reads: {shownLanguages}")
  let all ← declsOf root [file]
  unless all.unread.isEmpty do throw (.userError ("\n".intercalate all.unread))
  let here := (List.range (last + 1 - line)).filterMap fun i => around all.decls (line + i)
  unless here.isEmpty do return (here.foldl (fun out d => if out.contains d then out else out ++ [d]) [], [])
  let count := ((← IO.FS.readFile s!"{root}/{file}").splitOn "\n").length
  if line > count then throw (.userError s!"{file} has {count} lines, and no line {line}")
  let next := (all.decls.filter fun d => d.kind != .part && d.first > line).minOn? (·.first)
  throw (.userError (s!"no declaration has line {line} of {file}" ++ match next with | some d => s!". The next one is {d.name}  {placeOf d}" | none => ""))

private def called (w : Where) (asked : String) : IO (List Decl × List String) := do
  let root := w.root
  let withWord root pattern word := return (← withWord root pattern word).filter w.has
  if (← (fromRoot root asked).toBaseIO).toOption.any (· != "") && (← System.FilePath.pathExists asked) then
    throw (.userError s!"{asked} is a file or a folder. Give a line of it, as in {asked}:120, or a name. `mitos outline {asked}` says what is in it")
  let word := wordOf asked
  if word == "" then throw (.userError s!"{asked} is no name")
  let files ← withWord root (asked.contains '*') word
  let parts := ((withDots (tidy asked)).splitOn ".").filter (· != "")
  let owner := ".".intercalate parts.dropLast
  -- A type, a class or a namespace has its name in the same file, and a folder or a module in its path. Only a package at the root has it in neither.
  let near ← if owner == "" || asked.contains '*' then pure files else do
    let own := Std.HashSet.ofList (← withWord root false (wordOf owner))
    pure (files.filter fun f => !f.contains '/' || own.contains f || (f.splitOn (wordOf owner)).length > 1)
  let ends := if asked.contains '*' then "" else word
  let all ← declsOf root near ends
  let mods ← if !asked.contains '/' && owner == "" then pure [] else
    (lines (← sh "git" #["ls-files", "-co", "--exclude-standard", "--", "go.mod", "*/go.mod"] root)).filterMapM fun f =>
      return (((← (IO.FS.readFile s!"{root}/{f}").toBaseIO).toOption).bind modulePath).map (·, folderOf f)
  let own (ds : List Decl) := match ds.filter (!inTest ·.file) with | [] => ds | own => own
  let rs := readings mods asked
  let found := own (meant rs all.decls)
  let kinds := unique (found.map (·.name))
  let notes := all.unread.map ("? " ++ ·)
  -- A name can have several declarations: one for each system in Go, a type and a value in TypeScript.
  if kinds.length == 1 && found.length ≤ 4 then return (found, notes)
  -- To ask again costs more than to read one that was not meant.
  if !found.isEmpty && kinds.length ≤ 3 && found.length ≤ 4 then return (found, s!"{kinds.length} things are named {asked}, and here is each: {", ".intercalate kinds}" :: notes)
  if !found.isEmpty then throw (.userError ("\n".intercalate (s!"{found.length} declarations are named {asked}. Which one? Give more of its name, or its line." :: list found ++ notes)))
  -- A constructor of Lean or a function behind `where` has no place of its own here. It is in what it belongs to.
  if owner != "" then
    if let [d] := own (meant (readings mods owner) (← declsOf root (← withWord root (asked.contains '*') (wordOf owner)) (if asked.contains '*' then "" else wordOf owner)).decls) then
      let has := (d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")).any (hasWord word ·.2)
      if has || d.file.endsWith ".lean" && word == "mk" then return ([d], s!"nothing is declared as {asked}. This is what it can be a part of:" :: notes)
  let all ← if near.length == files.length then pure all else declsOf root files ends
  let broken := unique (all.decls.filterMap fun d => d.broken.map fun n => s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so {asked} can be in it")
  let alike := own (all.decls.filter fun d => d.kind != .unnamed && lastPart (plain d.name) == word)
  let why := if files.isEmpty then [s!"No file of {shownLanguages} that Git knows here has the word {word}."]
    else if !alike.isEmpty then "Named alike:" :: list alike 5
    else [s!"{many files.length "file"} {if files.length == 1 then "has" else "have"} the word {word}, and none declares it: {", ".intercalate (files.take 3)}{if files.length > 3 then ", …" else ""}"]
  throw (.userError ("\n".intercalate (s!"nothing is named {asked}" :: notes ++ broken ++ why)))

/-- More lines than this are not shown. In Prometheus, raft, Renovate and zod one of 200 declarations is longer. -/
private def limit : Nat := 400

private def print (root : String) (d : Decl) : IO String := do
  let ls := d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")
  let guess := match d.broken with
    | some n => [s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so these lines can be wrong"]
    | none => []
  return "\n".intercalate (s!"{d.name}  {placeOf d}" :: guess ++ ls.map fun (i, l) => s!"{i}\t{l}")

/-- The ones that have room, one after the other, and those that have none. -/
def fits (size : Decl → Nat) : (room : Nat) → List Decl → List Decl × List Decl
  | _, [] => ([], [])
  | room, d :: ds => if size d ≤ room then let (a, b) := fits size (room - size d) ds; (d :: a, b) else let (a, b) := fits size room ds; (a, d :: b)

/-- A name from standard input: a line of `mitos outline -o line` or of `rg -n` means its place, and else the line is the name. -/
private def asks (l : String) : String := match hitOf l with
  | some (f, a, b) => s!"{f}:{a}-{b}"
  | none => l.trimAscii.copy

def showNamed (args : List String) : IO UInt32 := do
  let o ← options "show" args
  if o.names.isEmpty then throw (.userError "show takes a name, or a file with a line, as in a.go:120")
  let root ← root
  let w : Where := { root, readers := ← readersOf o.lang, folders := ← o.within.mapM (fromRoot root) }
  let given ← if o.names.contains "-" then pure (o.names.filter (· != "-") ++ (lines (← (← IO.getStdin).readToEnd)).map asks) else pure o.names
  let mut (found, notes, lost) := ([], [], [])
  for asked in unique given do
    match ← (match hitOf asked with | some (f, a, b) => atLine root f a b | none => called w asked).toBaseIO with
    | .ok (ds, more) => (found, notes) := (found ++ ds, notes ++ more)
    | .error e => lost := lost ++ [toString e]
  let most := if o.all then 100000000 else o.max.getD limit
  -- One line can be longer than all that somebody reads, as in a file that a program made small. So 50 signs are a line at least, and 400 lines are 20,000 signs.
  let sizes := Std.HashMap.ofList (← found.mapM fun d => return (d.place, max (d.last + 1 - d.first) ((((d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")).map (·.2.length + 1)).sum) / 50)))
  let size (d : Decl) := sizes.getD d.place 0
  -- One inside of another that has no room is still shown.
  let (_, big) := fits size most (once [] found)
  let (shown, left) := fits size most (once (big.map (·.place)) found)
  let texts ← shown.mapM (print root)
  let without ← left.mapM fun d => do
    let h := Head.of d.file false d.first ((d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")).map (·.2))
    return s!"  {d.name}  {placeOf d}  {d.last + 1 - d.first} lines  {h.text}"
  let rest := if left.isEmpty then [] else ["\n".intercalate (s!"Not shown, for more than {most} lines in all (--max {((shown ++ left).map size).sum} shows all):" :: without)]
  IO.println ("\n\n".intercalate ((if notes.isEmpty then [] else ["\n".intercalate (unique notes)]) ++ texts ++ rest ++ lost))
  return if lost.isEmpty then 0 else 1

end Cli.Commands
