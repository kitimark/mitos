module

public import Cli.Commands.Forms
public import Cli.Commands.At.Hit
import Cli.Code
public import Cli.Commands.Show.Window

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

private def list (ds : List Decl) (limit : Nat := 20) : List String :=
  (ds.take limit).map (fun d => s!"  {d.name}  {placeOf d}") ++ if ds.length > limit then [s!"  … and {ds.length - limit} more"] else []

/-- What one question gives. -/
private structure Shows where
  found : List Decl := []
  /-- Said before the code. -/
  notes : List String := []
  /-- The lines that were asked for, if they are a part of one of these. -/
  asked : List (Decl × Nat × Nat) := []
  /-- Found too, and only named. -/
  rest : List String := []

private def textOf (root file : String) : IO (List String) := do
  let .ok text ← (IO.FS.readFile s!"{root}/{file}").toBaseIO | throw (.userError s!"{file} cannot be read as text")
  let ls := text.splitOn "\n"
  return if ls.getLast? == some "" then ls.dropLast else ls

/-- Lines that are in no declaration, as one of their own. -/
private def bare (file : String) (a b : Nat) : Decl := { kind := .unnamed, name := "", file, first := a, last := b }

/-- The file that a question with a line means. -/
private def fileOf (root file : String) : IO String := do
  let here := (← (fromRoot root file).toBaseIO).toOption.getD file
  if ← System.FilePath.pathExists s!"{root}/{here}" then return here
  match (← allFiles root).filter (·.endsWith ("/" ++ clean file)) with
  | [f] => pure f
  | [] => throw (.userError s!"there is no file {file}")
  | fs => throw (.userError ("\n".intercalate (s!"{fs.length} files end with {file}. Which one?" :: (fs.take 20).map ("  " ++ ·))))

/-- The declarations that have these lines, and each other line of them that is not empty. So nobody has to ask for the imports with another program. -/
private def atLine (root file : String) (line last : Nat) : IO Shows := do
  let file ← fileOf root file
  let text ← textOf root file
  if line > text.length then throw (.userError s!"{file} has {many text.length "line"}, and no line {line}")
  let last := min last text.length
  unless showers.any (·.reads file) do return { found := [bare file (if line == last then line - 10 |> max 1 else line) (if line == last then min text.length (line + 10) else last)] }
  let all ← declsOf root [file] "" true
  unless all.unread.isEmpty do return { found := [bare file line last], notes := all.unread.map ("? " ++ ·) }
  let lines := (List.range (last + 1 - line)).map (line + ·)
  let ds := (lines.filterMap (aroundIn all.decls)).foldl (fun out d => if out.contains d then out else out ++ [d]) []
  let ts := text.toArray
  let blank (n : Nat) := (ts.getD (n - 1) "").trimAscii.isEmpty
  let out := (runs (lines.filter fun n => !ds.any (·.has n))).filterMap fun (a, b) =>
    match ((List.range (b + 1 - a)).map (a + ·)).filter (!blank ·) with | [] => none | n :: ns => some (n, (n :: ns).getLastD n)
  -- One line in no declaration says little without the ones around it.
  let out := if ds.isEmpty && line == last then [(max 1 (line - 10), min text.length (line + 10))] else out
  let found := (ds ++ out.map fun (a, b) => bare file a b).mergeSort fun a b => a.first ≤ b.first
  return { found, asked := ds.map fun d => (d, max line d.first, min last d.last) }

/-- A file without a line: all of it if it is short, else what is in it. -/
private def wholeFile (root asked file : String) (room : Nat) : IO Shows := do
  if ← System.FilePath.isDir s!"{root}/{file}" then throw (.userError s!"{asked} is a folder. `mitos outline {asked}` says what is in it")
  let text ← textOf root file
  if text.length ≤ room && (text.map (·.length + 1)).sum ≤ 50 * room then return { found := [bare file 1 text.length] }
  throw (.userError s!"{file} has {many text.length "line"}. Give some of them, as in {file}:120-180, or a name. `mitos outline {file}` says what is in it")

private def called (w : Where) (asked : String) (room : Nat) : IO Shows := do
  let root := w.root
  let withWord root pattern word := return (← withWord root pattern word).filter w.has
  if let some f := (← (fromRoot root asked).toBaseIO).toOption then if f != "" && (← System.FilePath.pathExists s!"{root}/{f}") then return ← wholeFile root asked f room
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
  let all ← declsOf root near ends true
  let mods ← if !asked.contains '/' && owner == "" then pure [] else
    (lines (← sh "git" #["ls-files", "-co", "--exclude-standard", "--", "go.mod", "*/go.mod"] root)).filterMapM fun f =>
      return (((← (IO.FS.readFile s!"{root}/{f}").toBaseIO).toOption).bind modulePath).map (·, folderOf f)
  let own (ds : List Decl) := match ds.filter (!inTest ·.file) with | [] => ds | own => own
  let rs := readings mods asked
  -- One that stands for itself is meant first.
  let (inner, outer) := all.decls.partition (·.kind == .inner)
  let found := match own (meant rs outer) with | [] => own (meant rs inner) | ds => ds
  let kinds := unique (found.map (·.name))
  let notes := all.unread.map ("? " ++ ·)
  let hidden := if found.any (·.kind == .inner) then [] else own (meant rs inner)
  let also := if hidden.isEmpty then [] else ["Inside of a function too:\n" ++ "\n".intercalate (list hidden 5)]
  -- A name can have several declarations: one for each system in Go, a type and a value in TypeScript.
  if kinds.length == 1 && found.length ≤ 4 then return { found, notes, rest := also }
  -- To ask again costs more than to read one that was not meant.
  if !found.isEmpty && kinds.length ≤ 3 && found.length ≤ 4 then return { found, notes := s!"{kinds.length} things are named {asked}. Here is each." :: notes, rest := also }
  if !found.isEmpty then
    let (near, far) := fits (fun d => d.last + 1 - d.first) (min room many_) found
    let left := if far.isEmpty then [] else [s!"Also named {asked}:" ++ "\n" ++ "\n".intercalate (list far)]
    return { found := near, rest := left ++ also, notes := s!"{found.length} declarations are named {asked}. {if far.isEmpty then "Here is each." else s!"Here {if near.length == 1 then "is" else "are"} {near.length}, and the others are named at the end."}" :: notes }
  -- A constructor of Lean or a function behind `where` has no place of its own here. It is in what it belongs to.
  if owner != "" then
    if let [d] := own (meant (readings mods owner) (← declsOf root (← withWord root (asked.contains '*') (wordOf owner)) (if asked.contains '*' then "" else wordOf owner)).decls) then
      let has := (d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")).any (hasWord word ·.2)
      if has || d.file.endsWith ".lean" && word == "mk" then return { found := [d], notes := s!"nothing is declared as {asked}. This is what it can be a part of:" :: notes }
  let all ← if near.length == files.length then pure all else declsOf root files ends true
  let broken := unique (all.decls.filterMap fun d => d.broken.map fun n => s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so {asked} can be in it")
  let alike := own (all.decls.filter fun d => d.kind != .unnamed && lastPart d.said == word)
  -- A part in the middle was left out, such as a namespace. Each name that has all the others is shown, and never one that only looks like it.
  let full := alike.filter fun d => fuller (withDots (tidy asked)) (plain d.name)
  if !full.isEmpty && full.length ≤ 3 && broken.isEmpty && notes.isEmpty then
    return { found := full, notes := [s!"nothing is named {asked}. {if full.length == 1 then "One name has" else s!"{full.length} names have"} all its parts: {", ".intercalate (full.map (·.name))}"] }
  let alike := full ++ alike.filter (!full.contains ·)
  -- A slip of the pen: what is a letter away is meant, and a few others are named.
  let near ← if alike.length == 1 then pure alike else if asked.contains '*' then pure [] else do
    nearDecls root asked ((← allFiles root).filter w.has)
  let away (d : Decl) := (far? (withDots (tidy asked)) (plain d.name)).getD 9
  -- Two letters that changed places are two edits. In a short name that is another name.
  let close := match near with
    | d :: more => if alike == near || away d ≤ (if (tidy asked).length < 5 then 0 else if (tidy asked).length < 8 then 1 else 2) && more.all (away d < away ·) then [d] else []
    | [] => []
  if let [d] := close then if broken.isEmpty && notes.isEmpty then
    return { found := [d], notes := [s!"nothing is named {asked}. This is the nearest name, {d.name}:"], rest := if near.length > 1 then ["Near it too:\n" ++ "\n".intercalate (list (near.filter (· != d)))] else [] }
  let why := if !alike.isEmpty then "Named alike:" :: list alike 5
    else (if files.isEmpty then s!"No file of {shownLanguages} that Git knows here has the word {word}."
      else s!"{many files.length "file"} {if files.length == 1 then "has" else "have"} the word {word}, and none declares it: {", ".intercalate (files.take 3)}{if files.length > 3 then ", …" else ""}") ::
      if near.isEmpty then [] else "The nearest names:" :: list near
  throw (.userError ("\n".intercalate (s!"nothing is named {asked}" :: notes ++ broken ++ why)))

/-- More lines than this are not shown. In Prometheus, raft, Renovate and zod one of 200 declarations is longer. -/
private def limit : Nat := 400

private def print (root : String) (all : Bool) (d : Decl) (asked : Option (Nat × Nat)) (room : Option Nat) : IO String := do
  let ls := d.text (← textOf root d.file)
  let guess := match d.broken with
    | some n => [s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so these lines can be wrong"]
    | none => []
  let rows (ls : List (Nat × String)) := ls.map fun (i, l) => s!"{i}\t{if all then l else narrow l}"
  let body := match room with
    | none => rows ls
    | some room =>
      let x := window sizeOf room d.first asked ls
      let head := if x.before == 0 then [] else
        [s!"{(Head.of d.file (d.kind == .part) d.first (ls.map (·.2))).text}", s!"… {many x.before "line"} before these: mitos show {d.file}:{d.first}-{d.first + x.before - 1}"]
      head ++ rows x.lines ++ if x.after == 0 then [] else [s!"… {many x.after "more line"}: mitos show {d.file}:{d.last + 1 - x.after}-{d.last}"]
  return "\n".intercalate ((if d.name == "" then placeOf d else s!"{d.name}  {placeOf d}") :: guess ++ body)

/-- A name from standard input: a line of `mitos outline -o line` or of `rg -n` means its place, a line of an answer of `mitos` its name, and else the line is the name. -/
private def asks (l : String) : String := match hitOf l with
  | some (f, a, b) => if (f.splitOn "  ").length > 1 then ((l.trimAscii.copy.splitOn "  ").headD "") else s!"{f}:{a}-{b}"
  | none => l.trimAscii.copy

def showNamed (args : List String) : IO UInt32 := do
  let o ← options "show" args
  if o.names.isEmpty then throw (.userError "show takes a name, or a file with a line, as in a.go:120")
  let root ← root
  let w : Where := { root, readers := ← readersOf o.lang, folders := ← o.within.mapM (fromRoot root) }
  let given ← if o.names.contains "-" then pure (o.names.filter (· != "-") ++ (lines (← (← IO.getStdin).readToEnd)).map asks) else pure (o.names.map fun n => if (n.splitOn "  ").length > 1 then asks n else n)
  let most := if o.all then 100000000 else o.max.getD limit
  noEmpty "show" given
  let mut (all, lost) := (({} : Shows), [])
  for asked in unique given do
    match ← (match hitOf asked with | some (f, a, b) => atLine root f a b | none => called w asked most).toBaseIO with
    | .ok x => all := { found := all.found ++ x.found, notes := all.notes ++ x.notes, asked := all.asked ++ x.asked, rest := all.rest ++ x.rest }
    | .error e => lost := lost ++ [toString e]
  -- One line can be longer than all that somebody reads, as in a file that a program made small. So 50 signs are a line at least, and 400 lines are 20,000 signs.
  let sizes := Std.HashMap.ofList (← all.found.mapM fun d => return (d.place, ((d.text (← textOf root d.file)).map fun (_, l) => sizeOf (if o.all then l else narrow l)).sum / 50 + 1 |> max (d.last + 1 - d.first)))
  let size (d : Decl) := sizes.getD d.place 0
  -- One inside of another that has no room is still shown.
  let (_, big) := fits size most (once [] all.found)
  let ds := once (big.map (·.place)) all.found
  let (shown, left) := fits size most ds
  -- The first that has no room is shown as far as there is room.
  let room := most - (shown.map size).sum
  let part := if room < 10 then none else left.head?
  let texts ← (ds.filter fun d => shown.contains d || part == some d).mapM fun d =>
    print root o.all d ((all.asked.find? (·.1 == d)).map (·.2)) (if shown.contains d then none else some room)
  let without ← (left.filter (part != some ·)).mapM fun d => do
    let h := Head.of d.file false d.first ((d.text (← textOf root d.file)).map (·.2))
    return s!"  {d.name}  {placeOf d}  {many (d.last + 1 - d.first) "line"}  {h.text}"
  let rest := if without.isEmpty then [] else ["\n".intercalate (s!"Not shown, for more than {many most "line"} in all (--max {(ds.map size).sum} shows all):" :: without)]
  IO.println ("\n\n".intercalate ((if all.notes.isEmpty then [] else ["\n".intercalate (unique all.notes)]) ++ texts ++ rest ++ all.rest ++ lost))
  return if lost.isEmpty then 0 else 1

end Cli.Commands
