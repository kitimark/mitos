module

public import Cli.Code
public import Cli.Config
public import Cli.Reader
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
  return (if reads onDisk "lean" then ["lean"] else []) ++ if grpc then ["grpc"] else []

/-- Each reader with what people call its languages, and the wiring that brings it. -/
def spoken : List (String × String × String) := [("go", "Go", "grpc"), ("ts", "TypeScript or JavaScript", "grpc"), ("lean", "Lean", "lean")]

#guard readers.all fun r => spoken.any (·.1 == r.name)

/-- Every wiring that has something to read here. -/
def usesHere (onDisk : List String) : List String := (spoken.filter fun (r, _, _) => reads onDisk r).map (·.2.2) |>.eraseDups

/-- Whether a file is code that this wiring reads. -/
def codeOfUse (use file : String) : Bool :=
  let ends := (spoken.filter (·.2.2 == use)).flatMap fun (r, _, _) => (endingsOf.lookup r).getD []
  ends.contains (((file.splitOn "/").getLastD "").splitOn "." |>.getLastD "")

/-- How many files of code each of these wirings has to read. Code that others wrote does not count, and neither does test data. -/
def sizes (onDisk : List String) (uses : List String) : List (String × Nat) :=
  let own := onDisk.filter fun f => !(f.splitOn "/").any ["node_modules", "testdata", "vendor"].contains
  uses.map fun u => (u, (own.filter (codeOfUse u)).length)

/-- What a question takes when nobody says how the project is wired. -/
structure Took where
  uses : List String
  /-- It is here too, and was not read. -/
  rest : List String
  deriving BEq, Repr

/-- `asked` is `--use`, `own` is `mitos.toml`, and `here` all that can be read, with its size. What has less than a tenth of the files of the largest one waits. -/
def took (asked : List String) (own : Config) (here : List (String × Nat)) : Option Took :=
  if asked.isEmpty && own.uses.isEmpty && own.wires.isEmpty then
    let fair (x : String × Nat) := here.all fun y => y.2 ≤ 10 * x.2
    some ⟨(here.filter fair).map (·.1), (here.filter (!fair ·)).map (·.1)⟩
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

/-- Read the rest too. -/
def Took.all (t : Took) : Took := ⟨t.uses ++ t.rest, []⟩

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

/-- The files of what waits that have this word, in code or in a comment. Git ends with 1 if there is none, and with more if it could not look. -/
def Took.having (t : Took) (root word : String) : IO (Option (List String)) := do
  let ends := (spoken.filter fun x => t.rest.contains x.2.2).flatMap fun (r, _, _) => (endingsOf.lookup r).getD []
  let out ← IO.Process.output { cmd := "git", cwd := some root, args := #["-c", "core.quotePath=false", "grep", "--untracked", "--full-name", "-lwF", "-e", word, "--"] ++ (ends.map ("*." ++ ·)).toArray }
  return if out.exitCode == 0 then some (lines out.stdout) else if out.exitCode == 1 then some [] else none

/-- `seen` has the words of the question that also stand in files of what was not read. -/
def Took.line (t : Took) (onDisk : List String) (seen : List (String × List String) := []) : String :=
  let called (us : List String) := ", ".intercalate ((spoken.filter fun (r, _, u) => us.contains u && reads onDisk r).map (·.2.1))
  let row := s!"use = [{", ".intercalate (t.uses.map fun u => s!"\"{u}\"")}]"
  s!"no mitos.toml says what to read, so this took {called t.uses} (`{row}`)." ++
    if t.rest.isEmpty then "" else s!" Here too and not read: {called t.rest} (--use {" --use ".intercalate t.rest})." ++
      String.join (seen.filterMap fun (w, fs) => fs.head?.map fun f => s!" The word {w} is there too, in {f}{if fs.length > 1 then s!" and {fs.length - 1} more" else ""}.")

private meta def someFiles := ["lean-toolchain", "a/go.mod"]
#guard (⟨["lean"], ["grpc"]⟩ : Took).line someFiles ==
  "no mitos.toml says what to read, so this took Lean (`use = [\"lean\"]`). Here too and not read: Go (--use grpc)."
#guard (⟨["lean"], ["grpc"]⟩ : Took).line someFiles [("x", []), ("f", ["a/b.go", "a/c.go"])] ==
  "no mitos.toml says what to read, so this took Lean (`use = [\"lean\"]`). Here too and not read: Go (--use grpc). The word f is there too, in a/b.go and 1 more."

#guard took [] {} [("grpc", 9), ("lean", 100)] == some ⟨["lean"], ["grpc"]⟩ && took [] {} [("grpc", 10), ("lean", 100)] == some ⟨["grpc", "lean"], []⟩ && took ["go"] {} [("grpc", 9)] == none

/-- What to read, if neither `asked` nor `mitos.toml` says it. -/
def tookAt (root : String) (asked : List String) (inside : String → Bool := fun _ => false) : IO (Option Took) := do
  unless asked.isEmpty do return none
  let file := s!"{root}/mitos.toml"
  let own ← Config.said "mitos.toml" (← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure "")
  unless own.uses.isEmpty && own.wires.isEmpty do return none
  let onDisk ← files root
  return (took asked own (sizes onDisk (usesHere onDisk))).map (·.within inside onDisk)

end Cli
