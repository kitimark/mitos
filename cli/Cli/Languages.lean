module

public import Cli.Code
public import Cli.Config
public import Cli.Reader
meta import Cli.Code
meta import Cli.Config
meta import Cli.Reader

public section

/-!
# Which languages are here, and which of them a question is about if nobody says so

`mitos setup` writes it down (`usesFor`). A question before that takes each language that has a fair part of the code (`took`). A few helper files in another
one would only make it wait. If it asks for a name that is not there, `mitos ask` reads these too.
-/

namespace Cli

/-- Whether the repository has a file that turns this reader on. -/
def reads (onDisk : List String) (reader : String) : Bool :=
  readers.any fun r => r.name == reader && onDisk.any (named r)

/-- Whether the repository has Lean code that some command would need `lean` for. -/
def hasLean (onDisk : List String) : Bool :=
  onDisk.any fun f => ["lean-toolchain", "lakefile.toml", "lakefile.lean"].contains (f.splitOn "/").getLast!

/-- Whether a `go.mod` asks for gRPC itself, and not only through something else. -/
def needsGrpc (goMod : String) : Bool :=
  (goMod.splitOn "\n").any fun l =>
    let ws := (l.replace "\t" " ").splitOn " " |>.filter (· != "")
    (if ws.head? == some "require" then ws.drop 1 else ws).head? == some "google.golang.org/grpc" && !ws.contains "indirect"

/-- The wirings for the languages and protocols that are there. -/
def usesFor (root : String) (onDisk : List String) : IO (List String) := do
  let mods ← (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.mod").mapM fun f => IO.FS.readFile s!"{root}/{f}"
  -- `grpc` also follows Go code without gRPC. In a Lean project a small Go program is no reason for each question to need Go.
  let grpc := reads onDisk "go" && (!hasLean onDisk || mods.any needsGrpc) || reads onDisk "ts" && !hasLean onDisk
  -- The same for C, which needs Clang.
  let c := reads onDisk "c" && !reads onDisk "lean" && !reads onDisk "go" && !reads onDisk "ts"
  return (if reads onDisk "lean" then ["lean"] else []) ++ (if grpc then ["grpc"] else []) ++ if c then ["c"] else []

/-- Each reader with what people call its languages, and the wiring that brings it. -/
def spoken : List (String × String × String) := [("go", "Go", "grpc"), ("ts", "TypeScript or JavaScript", "grpc"), ("lean", "Lean", "lean"), ("c", "C or C++", "c")]

#guard readers.all fun r => spoken.any (·.1 == r.name)

/-- Every wiring that has something to read here. -/
def usesHere (onDisk : List String) : List String := (spoken.filter fun (r, _, _) => reads onDisk r).map (·.2.2) |>.eraseDups

/-- A translation of Qt ends like TypeScript, and is XML. -/
def isXml (file text : String) : Bool := file.endsWith ".ts" && ["<?xml", "<!DOCTYPE"].any (text.trimAsciiStart.startsWith ·)

def ending (file : String) : String := ((file.splitOn "/").getLastD "").splitOn "." |>.getLastD ""

/-- Endings of files, and whole names, that are no code. All else can use a function. -/
def noCode (file : String) : Bool :=
  ["md", "markdown", "mdx", "rst", "adoc", "txt", "json", "jsonl", "json5", "jsonc", "yaml", "yml", "toml", "ini", "cfg", "conf", "lock", "sum", "mod", "work", "csv", "tsv", "log", "pdf", "proto",
    "css", "scss", "svg", "png", "jpg", "jpeg", "gif", "ico", "webp", "woff", "woff2", "ttf", "zip", "gz", "license", "licence", "copying", "notice", "readme", "changelog", "authors", "contributors",
    "codeowners", "owners", "version", "lean-toolchain", "gitignore", "gitattributes", "gitmodules", "gitkeep", "dockerignore", "editorconfig", "npmrc", "nvmrc", "npmignore", "prettierrc", "prettierignore"].contains (ending file).toLower

/-- Whether a file is code of the languages of this reader. -/
def codeFor (reader file : String) : Bool := ((endingsOf.lookup reader).getD []).contains (ending file)

/-- Whether a file is code that this wiring reads. -/
def codeOfUse (use file : String) : Bool := (spoken.filter (·.2.2 == use)).any fun (r, _, _) => codeFor r file

/-- Code that others wrote, and test data. -/
def aside (file : String) : Bool := (file.splitOn "/").any ["node_modules", "testdata", "vendor"].contains

/-- Languages for which there is no reader. The list is not complete, and it only finds the word for them. -/
def noReader : List (String × List String) := [("Python", ["py", "pyi"]), ("Rust", ["rs"]), ("Java", ["java"]), ("Kotlin", ["kt", "kts"]), ("Scala", ["scala"]), 
  ("C#", ["cs"]), ("Swift", ["swift"]), ("Ruby", ["rb"]), ("PHP", ["php"]), ("Dart", ["dart"]), ("Elixir", ["ex", "exs"]), ("Haskell", ["hs"]),
  ("OCaml", ["ml", "mli"]), ("Lua", ["lua"]), ("Zig", ["zig"]), ("shell", ["sh", "bash"]), ("Vue", ["vue"]), ("Svelte", ["svelte"]), ("Astro", ["astro"])]

/-- The readers that nothing here turns on, with their language and what is not there. -/
def stopped (onDisk : List String) : List (String × String × String) :=
  spoken.filterMap fun (r, language, _) => if reads onDisk r then none else some (r, language, s!"no {((readers.find? (·.name == r)).map (·.file)).getD r}")

/-- Why no reader reads this file, with its language. It is `none` for a file of a language that is read, or that is no code. -/
def whyNot (stopped : List (String × String × String)) (file : String) : Option (String × String) :=
  if spoken.any (codeFor ·.1 file) then (stopped.find? fun x => codeFor x.1 file).map (·.2) else if noCode file then none else some (((noReader.find? (·.2.contains (ending file).toLower)).map (·.1)).getD (if ((file.splitOn "/").getLastD "").contains '.' then s!"{ending file} files" else "a file without an ending"), "mitos has no reader for it")

/-- What is here and no reader reads, although there is one for it. -/
def offOf (onDisk : List String) : List (String × String) :=
  ((stopped onDisk).filter fun x => onDisk.any fun f => !aside f && codeFor x.1 f).map (·.2)

/-- How many files of code each of these wirings has to read. Code that others wrote does not count, and neither does test data. -/
def sizes (onDisk : List String) (uses : List String) : List (String × Nat) :=
  let own := onDisk.filter (!aside ·)
  uses.map fun u => (u, (own.filter (codeOfUse u)).length)

/-- What a question takes when nobody says how the project is wired. -/
structure Took where
  uses : List String
  /-- It is here too, and was not read. -/
  rest : List String
  /-- Languages that are here and that nothing turns on, with the reason. -/
  off : List (String × String) := []
  deriving BEq, Repr

/-- `asked` is `--use`, `own` is `mitos.toml`, and `here` all that can be read, with its size. What has less than a tenth of the files of the largest one waits. -/
def took (asked : List String) (own : Config) (here : List (String × Nat)) : Option Took :=
  if asked.isEmpty && own.uses.isEmpty && own.wires.isEmpty then
    let fair (x : String × Nat) := here.all fun y => y.2 ≤ 10 * x.2
    some ⟨(here.filter fair).map (·.1), (here.filter (!fair ·)).map (·.1), []⟩
  else none

/-- **What a person says wins**, on the command line or in `mitos.toml`. -/
theorem took_none {asked : List String} {own : Config} {here : List (String × Nat)} :
    took asked own here = none ↔ asked ≠ [] ∨ own.uses ≠ [] ∨ own.wires ≠ [] := by
  unfold took; split <;> simp_all [Classical.or_iff_not_imp_left]

/-- **Nothing that is here is left out without a word**: it is read, or it is in `rest`. This says nothing about a language for which there is no reader. -/
theorem took_all {asked : List String} {own : Config} {here : List (String × Nat)} {t : Took} (h : took asked own here = some t) (u : String) :
    u ∈ here.map (·.1) ↔ u ∈ t.uses ∨ u ∈ t.rest := by
  unfold took at h
  split at h <;> cases h
  simp only [List.mem_map, List.mem_filter, ← exists_or]
  refine exists_congr fun x => ?_
  cases (here.all fun y => decide (y.2 ≤ 10 * x.2)) <;> simp

private theorem largest : ∀ {xs : List (String × Nat)}, xs ≠ [] → ∃ x ∈ xs, ∀ y ∈ xs, y.2 ≤ x.2
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp⟩
  | a :: b :: xs, _ => by
    obtain ⟨x, hx, hm⟩ := largest (xs := b :: xs) (by simp)
    by_cases hl : a.2 ≤ x.2
    · exact ⟨x, List.mem_cons_of_mem _ hx, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hl) (hm y)⟩
    · exact ⟨a, List.mem_cons_self, fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ Nat.le_refl _) fun h => by have := hm y h; omega⟩

/-- If there is anything to read, something is read. -/
theorem took_some {asked : List String} {own : Config} {here : List (String × Nat)} {t : Took} (h : took asked own here = some t) (hn : here ≠ []) :
    t.uses ≠ [] := by
  unfold took at h
  split at h <;> cases h
  obtain ⟨x, hx, hm⟩ := largest hn
  simp only [ne_eq, List.map_eq_nil_iff]
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, List.all_eq_true.2 fun y hy => by have := hm y hy; simp; omega⟩)

/-- The same from the files. -/
def tookFrom (asked : List String) (own : Config) (onDisk : List String) : Option Took :=
  (took asked own (sizes onDisk (usesHere onDisk))).map ({ · with off := offOf onDisk })

/-- **No file of a language that has a reader is left out without a word**: its wiring is read, or waits and is in `rest`, or its language is in `off` with a reason. It
is about each file that is not `aside`. A language without a reader is not in it: see `Cli/Unread.lean`. -/
theorem tookFrom_all {asked : List String} {own : Config} {onDisk : List String} {t : Took} (h : tookFrom asked own onDisk = some t) {r language use f : String}
    (hs : (r, language, use) ∈ spoken) (hf : f ∈ onDisk) (ha : aside f = false) (hc : codeFor r f = true) :
    use ∈ t.uses ∨ use ∈ t.rest ∨ language ∈ t.off.map (·.1) := by
  simp only [tookFrom, Option.map_eq_some_iff] at h
  obtain ⟨t', ht, rfl⟩ := h
  by_cases hr : reads onDisk r = true
  · have hu : use ∈ (sizes onDisk (usesHere onDisk)).map (·.1) := by
      simp only [sizes, List.map_map, List.mem_map, Function.comp]
      exact ⟨use, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hs, hr⟩, rfl⟩), rfl⟩
    exact ((took_all ht use).1 hu).imp id .inl
  · refine .inr (.inr ?_)
    simp only [offOf, List.map_map, List.mem_map, List.mem_filter, Function.comp]
    refine ⟨(r, language, s!"no {((readers.find? (·.name == r)).map (·.file)).getD r}"), ⟨List.mem_filterMap.2 ⟨_, hs, by simp [hr]⟩, ?_⟩, rfl⟩
    exact List.any_eq_true.2 ⟨f, hf, by simp [ha, hc]⟩

/-- Read the rest too. -/
def Took.all (t : Took) : Took := { t with uses := t.uses ++ t.rest, rest := [] }

/-- Who names a folder says where to look. So if it has a file of a language that would wait, nothing waits. -/
def Took.within (t : Took) (inside : String → Bool) (onDisk : List String) : Took :=
  if t.rest.any fun u => onDisk.any fun f => inside f && codeOfUse u f then t.all else t

/-- **What still waits has no file in the folders of the question.** A file is known by its ending, and one that Git ignores is not in `onDisk`. -/
theorem Took.within_rest {t : Took} {inside : String → Bool} {onDisk : List String} {u f : String} (h : u ∈ (t.within inside onDisk).rest)
    (hf : f ∈ onDisk) (hi : inside f = true) : codeOfUse u f = false := by
  unfold within at h
  split at h
  · simp [all] at h
  · next hn => exact Bool.eq_false_iff.2 fun hc => hn (List.any_eq_true.2 ⟨u, h, List.any_eq_true.2 ⟨f, hf, by simp [hi, hc]⟩⟩)

/-- And it leaves nothing out: all is still read or named. -/
theorem Took.within_all {t : Took} {inside : String → Bool} {onDisk : List String} {u : String} (h : u ∈ t.uses ∨ u ∈ t.rest) :
    u ∈ (t.within inside onDisk).uses ∨ u ∈ (t.within inside onDisk).rest := by
  unfold within; split
  · exact .inl (List.mem_append.2 h)
  · exact h

/-- The files that have this word, with one of these endings if there are any, in code or in a comment. Git ends with 1 if there is none, and with more if it could not look. -/
def having (root word : String) (ends : List String) : IO (Option (List String)) := do
  let out ← IO.Process.output { cmd := "git", cwd := some root, args := #["-c", "core.quotePath=false", "grep", "--untracked", "--full-name", "-lzwFI", "-e", word] ++ if ends.isEmpty then #[] else #["--"] ++ (ends.map ("*." ++ ·)).toArray }
  return if out.exitCode == 0 then some ((out.stdout.splitOn "\x00").filter (· != "")) else if out.exitCode == 1 then some [] else none

/-- How the files of what waits end. -/
def Took.ends (t : Took) : List String := (spoken.filter fun x => t.rest.contains x.2.2).flatMap fun (r, _, _) => (endingsOf.lookup r).getD []

/-- `TypeScript (no tsconfig.json), Go (no go.mod)`. -/
def reasons (off : List (String × String)) : String := ", ".intercalate (off.map fun (l, why) => s!"{l} ({why})")

/-- `seen` has the words of the question that also stand in files of what was not read. -/
def Took.line (t : Took) (onDisk : List String) (seen : List (String × List String) := []) : String :=
  let called (us : List String) := ", ".intercalate ((spoken.filter fun (r, _, u) => us.contains u && reads onDisk r).map (·.2.1))
  let row := s!"use = [{", ".intercalate (t.uses.map fun u => s!"\"{u}\"")}]"
  s!"no mitos.toml says what to read, so this took {called t.uses} (`{row}`)." ++
    (if t.rest.isEmpty then "" else s!" Here too and not read: {called t.rest} (--use {" --use ".intercalate t.rest})." ++
      String.join (seen.filterMap fun (w, fs) => fs.head?.map fun f => s!" The word {w} is there too, in {f}{if fs.length > 1 then s!" and {fs.length - 1} more" else ""}.")) ++
    if t.off.isEmpty then "" else s!" Not read: {reasons t.off}."

#guard (⟨["grpc"], [], [("Lean", "no lean-toolchain")]⟩ : Took).line ["go.mod"] ==
  "no mitos.toml says what to read, so this took Go (`use = [\"grpc\"]`). Not read: Lean (no lean-toolchain)."
#guard tookFrom [] {} ["go.mod", "a.go", "b.ts", "c.lean", "d.py"] == some ⟨["grpc"], [], [("Lean", "no lean-toolchain")]⟩ && offOf ["go.mod", "testdata/c.lean"] == []
private meta def someFiles := ["lean-toolchain", "a/go.mod"]
#guard (⟨["lean"], ["grpc"], []⟩ : Took).line someFiles ==
  "no mitos.toml says what to read, so this took Lean (`use = [\"lean\"]`). Here too and not read: Go (--use grpc)."
#guard (⟨["lean"], ["grpc"], []⟩ : Took).line someFiles [("x", []), ("f", ["a/b.go", "a/c.go"])] ==
  "no mitos.toml says what to read, so this took Lean (`use = [\"lean\"]`). Here too and not read: Go (--use grpc). The word f is there too, in a/b.go and 1 more."

#guard took [] {} [("grpc", 9), ("lean", 100)] == some ⟨["lean"], ["grpc"], []⟩ && took [] {} [("grpc", 10), ("lean", 100)] == some ⟨["grpc", "lean"], [], []⟩ && took ["go"] {} [("grpc", 9)] == none

/-- What to read, if neither `asked` nor `mitos.toml` says it. -/
def tookAt (root : String) (asked : List String) (inside : String → Bool := fun _ => false) : IO (Option Took) := do
  unless asked.isEmpty do return none
  let file := s!"{root}/mitos.toml"
  let own ← Config.said "mitos.toml" (← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure "")
  unless own.uses.isEmpty && own.wires.isEmpty do return none
  let onDisk ← files root
  let some t := tookFrom asked own onDisk | return none
  if t.uses.isEmpty then
    let here := t.off ++ unique ((onDisk.filter (!aside ·)).filterMap (whyNot [] ·))
    throw (.userError s!"there is nothing here that mitos reads. {if here.isEmpty then "It reads Go, Lean, TypeScript and JavaScript." else s!"Not read: {reasons here}."} \
      Another language needs a [[wire]] in mitos.toml and an extension")
  return some (t.within inside onDisk)

end Cli
