module

public import Cli.Commands.Options
public import Cli.DeclaredIn
public import Cli.Report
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

/-- `a.go:120`, also as `a.go:120:5` and `a.go:120-140`. -/
private def lineOf (asked : String) : Option (String × Nat) :=
  let number (s : String) := ((s.splitOn "-").headD "").toNat?
  match (asked.splitOn ":").reverse with
  | a :: b :: rest@(_ :: _) => match number b, number a with
    | some n, some _ => some (":".intercalate rest.reverse, n)
    | _, some n => some (":".intercalate (b :: rest).reverse, n)
    | _, _ => none
  | [a, file] => (number a).map (file, ·)
  | _ => none

#guard lineOf "a/b.go:12" == some ("a/b.go", 12) && lineOf "b.go:12:5" == some ("b.go", 12) && lineOf "b.go:12-20" == some ("b.go", 12)
#guard lineOf "b.go:Server.Get" == none && lineOf "Server.Get" == none

/-- A test has names of its own, and few questions are about them. -/
private def inTest (file : String) : Bool :=
  file.endsWith "_test.go" || ([".test.", ".spec."].any fun e => (((file.splitOn "/").getLastD "").splitOn e).length > 1) || (file.splitOn "/").contains "__tests__"

private def placeOf (d : Decl) : String := s!"{d.file}:{d.first}" ++ if d.last == d.first then "" else s!"-{d.last}"

private def list (ds : List Decl) (limit : Nat := 20) : List String :=
  (ds.take limit).map (fun d => s!"  {d.name}  {placeOf d}") ++ if ds.length > limit then [s!"  … and {ds.length - limit} more"] else []

/-- One question: what to show, and what to say before it. -/
private def atLine (root file : String) (line : Nat) : IO (List Decl × List String) := do
  let here := (← (fromRoot root file).toBaseIO).toOption.getD file
  let file ← if ← System.FilePath.pathExists s!"{root}/{here}" then pure here else
    match (← allFiles root).filter (·.endsWith ("/" ++ clean file)) with
    | [f] => pure f
    | [] => throw (.userError s!"there is no file {file}")
    | fs => throw (.userError ("\n".intercalate (s!"{fs.length} files end with {file}. Which one?" :: (fs.take 20).map ("  " ++ ·))))
  unless showers.any (·.reads file) do throw (.userError s!"{file} is in no language that `mitos show` reads: {shownLanguages}")
  let all ← declsOf root [file]
  unless all.unread.isEmpty do throw (.userError ("\n".intercalate all.unread))
  if let some d := around all.decls line then return ([d], [])
  let count := ((← IO.FS.readFile s!"{root}/{file}").splitOn "\n").length
  if line > count then throw (.userError s!"{file} has {count} lines, and no line {line}")
  let next := (all.decls.filter fun d => d.kind != .part && d.first > line).minOn? (·.first)
  throw (.userError (s!"no declaration has line {line} of {file}" ++ match next with | some d => s!". The next one is {d.name}  {placeOf d}" | none => ""))

private def called (root asked : String) : IO (List Decl × List String) := do
  if (← (fromRoot root asked).toBaseIO).toOption.any (· != "") && (← System.FilePath.pathExists asked) then
    throw (.userError s!"{asked} is a file or a folder. Give a line of it, as in {asked}:120, or a name")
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
  let mods ← if !asked.contains '/' then pure [] else
    (lines (← sh "git" #["ls-files", "-co", "--exclude-standard", "--", "go.mod", "*/go.mod"] root)).filterMapM fun f =>
      return (((← (IO.FS.readFile s!"{root}/{f}").toBaseIO).toOption).bind modulePath).map (·, folderOf f)
  let own (ds : List Decl) := match ds.filter (!inTest ·.file) with | [] => ds | own => own
  let rs := readings mods asked
  let found := own (meant rs all.decls)
  let kinds := unique (found.map (·.name))
  let notes := all.unread.map ("? " ++ ·)
  -- A name can have several declarations: one for each system in Go, a type and a value in TypeScript.
  if kinds.length == 1 && found.length ≤ 4 then return (found, notes)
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

/-- More lines than this are cut. In Prometheus, raft, Renovate and zod one of 200 declarations is longer. -/
private def limit : Nat := 400

/-- What is shown of one, in lines and in signs, as in an answer of `ask` (`mostRead`). -/
private def shorten (ls : List (Nat × String)) : List (Nat × String) × Nat := cut (·.2.length) limit mostRead ls

private def linesOf (root : String) (d : Decl) : IO (List (Nat × String)) := return d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")

private def print (root : String) (all : Bool) (d : Decl) : IO String := do
  let ls ← linesOf root d
  let (shown, left) := if all then (ls, 0) else shorten ls
  -- One line can be longer than all that is shown, as in a file that a program made small.
  let start := match shown, ls with
    | [], (i, l) :: _ => [s!"{i}\t{l.take 2000} … and {l.length - 2000} more signs in this line"]
    | _, _ => shown.map fun (i, l) => s!"{i}\t{l}"
  let guess := match d.broken with
    | some n => [s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so these lines can be wrong"]
    | none => []
  let more := match left, shown with
    | 0, _ => []
    | 1, [] => ["… --all shows it"]
    | _, [] => [s!"… and {left - 1} more lines, up to line {d.last}. --all shows them"]
    | _, _ => [s!"… {left} more lines, up to line {d.last}. --all shows them"]
  return "\n".intercalate (s!"{d.name}  {placeOf d}" :: guess ++ start ++ more)

def showNamed (args : List String) : IO UInt32 := do
  let o ← options "show" args
  if o.names.isEmpty then throw (.userError "show takes a name, or a file with a line, as in a.go:120")
  let root ← root
  let mut (found, notes, lost) := ([], [], [])
  for asked in unique o.names do
    match ← (match lineOf asked with | some (f, n) => atLine root f n | none => called root asked).toBaseIO with
    | .ok (ds, more) => (found, notes) := (found ++ ds, notes ++ more)
    | .error e => lost := lost ++ [toString e]
  let cuts ← if o.all then pure [] else found.filterMapM fun d => return if (shorten (← linesOf root d)).2 == 0 then none else some d.place
  let texts ← (once cuts found).mapM (print root o.all)
  IO.println ("\n\n".intercalate ((if notes.isEmpty then [] else ["\n".intercalate (unique notes)]) ++ texts ++ lost))
  return if lost.isEmpty then 0 else 1

end Cli.Commands
