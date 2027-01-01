module

public import Cli.Direct
public import Cli.Languages
public import Cli.RuleBook
import all Cli.Assemble
meta import Cli.Homes
meta import Cli.Languages

public section

/-!
# Files that nobody read, where somebody asks about them

A folder can have code in Python, or Lean that is not built. `mitos uses Save --in py` is then no question that Go can answer: `missing: none` would say that
somebody looked. So this does not ask which languages are off. It asks of each file in the folder if a reader has read it. If not, and the file has the word, it
is a place where a use can be missing. Only what is no code at all is left out (`noCode`).
-/

namespace Cli
open Mitos Std

/-- Each file that a reader gives a name of, or says that it has read. -/
def Wired.namedFiles (w : Wired) : HashSet String := w.read.foldl (init := ∅) fun s f =>
  f.also.fold (fun s _ files => s.insertMany files) (f.homes.fold (fun s _ file => s.insert file) (s.insertMany f.files))

/-- Each file with a link. Links of one file stand together, so the path is taken out of the first of them. -/
def Wired.linkedFiles (w : Wired) : HashSet String := (w.read.foldl (init := (∅, "\n")) fun a f => f.links.foldl (init := a) fun (s, last) l =>
  if l.at_.startsWith last then (s, last) else let path := l.place.path; (s.insert path, path ++ ":")).1

/-- Files that a reader looked at and could not read, such as one that is not built, with what it says. -/
def Wired.skipped (w : Wired) : HashMap String String :=
  let onDisk := HashSet.ofList w.files
  let folders : Thunk (HashMap String (List String)) := .mk fun _ => w.files.foldl (init := ∅) fun m f => m.insert (folderOf f) (f :: m.getD (folderOf f) [])
  w.read.foldl (init := ∅) fun m f =>
    -- A project can have half a million holes, and few are at a file. To read each reason would take a second.
    let holes := f.parts.foldl (init := #[]) fun a p => p.holes.foldl (init := a) fun a h => match h.src with
      | .name n => if onDisk.contains n then a.push h else a
      | .group _ => a.push h
      | .any => a
    let reasons := (holes.foldl (init := (∅ : HashSet String)) (·.insert ·.why)).toList.filter fun why => ["not-built", "broken", "not-loaded"].contains (Book.ofReason why).id
    if reasons.isEmpty then m else
    let reasons := HashSet.ofList reasons
    (unique ((holes.toList.filter fun h => reasons.contains h.why).map fun h => (h.src, h.why))).foldl (init := m) fun m (src, why) =>
    let there := match src with
      | .name n => [n]
      | .group g => match f.groups[g]? with
        | some g => (g.files.elim [] (·.toList.filter onDisk.contains)) ++ g.under.flatten.flatMap fun d => folders.get.getD d []
        | none => []
      | .any => []
    there.foldl (fun m x => m.insertIfNew x why) m

/-- The languages whose reader failed. -/
def Wired.lost (w : Wired) : List (String × String × String) :=
  spoken.filterMap fun (r, language, _) => if w.failed.any (·.startsWith s!"the reader {r} failed") then some (r, language, "its reader failed, see `mitos doctor`") else none

/-- The languages that nobody read: nothing turned their reader on, it failed, or `mitos.toml` or `--use` names others. -/
def Wired.dark (w : Wired) : List (String × String × String) :=
  stopped w.files ++ w.lost ++ spoken.filterMap fun (r, language, use) => if w.config.readers.contains r || !reads w.files r then none else some (r, language, s!"--use {use} reads it")

/-- Those of them that have a file here. -/
def Wired.darkHere (w : Wired) : List (String × String) := unique ((w.dark.filter fun x => w.files.any fun f => !aside f && codeFor x.1 f).map (·.2))

/-- Why nobody has read this file, or `none` if somebody has, or if it is no code. -/
def whyUnread (read : String → Bool) (skipped : String → Option String) (language : String → Option (String × String)) (f : String) : Option String :=
  if noCode f then none else
  match skipped f with
  | some why => some (((why.dropPrefix? (f ++ " ")).map fun rest => s!"it {rest}").getD why)
  | none => if read f then none else some (match language f with
    | some (l, why) => s!"{l} ({why})"
    | none => "this question does not read it, such as a test or a file with a build tag")

/-- **A file goes without a word only if it is no code or a reader has read it.** -/
theorem whyUnread_none {read : String → Bool} {skipped : String → Option String} {language : String → Option (String × String)} {f : String} :
    whyUnread read skipped language f = none ↔ noCode f = true ∨ skipped f = none ∧ read f = true := by
  unfold whyUnread
  split
  · simp_all
  · split <;> (try split) <;> simp_all

/-- What was read, found once for all files and names, and only if somebody asks. Few questions have a word in a file without a name. -/
structure Reading where
  named : Thunk (HashSet String)
  linked : Thunk (HashSet String)
  skipped : Thunk (HashMap String String)
  dark : Thunk (List (String × String × String))
  /-- An extension of the project can read any file, so then nothing is said of one. -/
  silent : Bool

def Wired.reading (w : Wired) : Reading :=
  { named := .mk fun _ => w.namedFiles, linked := .mk fun _ => w.linkedFiles, skipped := .mk fun _ => w.skipped, dark := .mk fun _ => w.dark, silent := !w.config.extensions.isEmpty }

def Reading.why (r : Reading) (f : String) : Option String :=
  if r.silent then none else whyUnread (fun f => r.named.get.contains f || r.linked.get.contains f) (r.skipped.get[·]?) (fun f => whyNot r.dark.get f) f

/-- Whether a file can hide something from this question. Without `tests` the tests of Go stay out on purpose, and the last line of the answer says so. -/
def meant (tests : Bool) (f : String) : Bool := tests || !f.endsWith "_test.go"

def wordText (word f why : String) : String := s!"{f} has the word {word}, and no reader says anything of it: {why}"

/-- The files of these folders that can hide a use of the word, each with the reason. If nobody read any file of a folder, one of them speaks for all. -/
def unreadIn (why : String → Option String) (onDisk : List String) (areas : List Area) (word : String) (has : String → Bool) : List (String × String) :=
  areas.flatMap fun a =>
    let files := onDisk.filter fun f => a.hasFile f && !noCode f
    let dark := files.filterMap fun f => (why f).map (f, ·)
    (if files.all fun f => (why f).isSome then (dark.take 1).map fun (f, _) =>
        (f, s!"{if a.at_ == "" then "the repository" else a.at_} has code, and no reader says anything of it: {"; ".intercalate ((unique (dark.map (·.2))).take 5)}") else []) ++
      (dark.filter (has ·.1)).map fun (f, y) => (f, wordText word f y)

/-- **Each file of the folders that nobody read and that has the word is named**, whatever else is in the folder. -/
theorem unreadIn_word {why : String → Option String} {onDisk : List String} {areas : List Area} {word y : String} {has : String → Bool} {a : Area} {f : String}
    (ha : a ∈ areas) (hf : f ∈ onDisk) (hi : a.hasFile f = true) (hc : noCode f = false) (hw : why f = some y) (hh : has f = true) :
    (f, wordText word f y) ∈ unreadIn why onDisk areas word has := by
  refine List.mem_flatMap.2 ⟨a, ha, List.mem_append_right _ (List.mem_map.2 ⟨(f, y), ?_, rfl⟩)⟩
  exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hi, hc]⟩, by simp [hw]⟩, hh⟩

/-- **A folder with code of which nobody read a file opens the answer**, also if the word is not there. -/
theorem unreadIn_folder {why : String → Option String} {onDisk : List String} {areas : List Area} {word : String} {has : String → Bool} {a : Area} {f : String}
    (ha : a ∈ areas) (hf : f ∈ onDisk) (hi : a.hasFile f = true) (hc : noCode f = false)
    (h : ∀ g ∈ onDisk, a.hasFile g = true → noCode g = false → (why g).isSome = true) : unreadIn why onDisk areas word has ≠ [] := by
  intro hn
  have hn := List.flatMap_eq_nil_iff.1 hn a ha
  have hall : ((onDisk.filter fun f => a.hasFile f && !noCode f).all fun f => (why f).isSome) = true := by
    simp only [List.all_eq_true, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact fun g hg => h g hg.1 hg.2.1 hg.2.2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h f hf hi hc)
  have hm : (f, y) ∈ (onDisk.filter fun f => a.hasFile f && !noCode f).filterMap fun f => (why f).map (f, ·) :=
    List.mem_filterMap.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hi, hc]⟩, by simp [hy]⟩
  simp only [hall, ite_true, List.append_eq_nil_iff, List.map_eq_nil_iff, List.take_eq_nil_iff] at hn
  rcases hn.1 with h | h
  · simp at h
  · simp [h] at hm

/-- What a question about a word can miss in these folders. One that goes forward does not depend on who writes the name, so there only a folder of which nobody
read a file can hide what it would list. -/
def missedIn (tests back : Bool) (why : String → Option String) (onDisk : List String) (areas : List Area) (word : String) (has : String → Bool) : List (String × String) :=
  unreadIn why (onDisk.filter (meant tests)) areas word fun f => back && has f

/-- **If the question is who uses the name, each file that is meant and that nobody read is named**, as in `unreadIn_word`. -/
theorem missedIn_back {tests : Bool} {why : String → Option String} {onDisk : List String} {areas : List Area} {word y : String} {has : String → Bool} {a : Area} {f : String}
    (ha : a ∈ areas) (hf : f ∈ onDisk) (hi : a.hasFile f = true) (hc : noCode f = false) (hm : meant tests f = true) (hw : why f = some y) (hh : has f = true) :
    (f, wordText word f y) ∈ missedIn tests true why onDisk areas word has :=
  unreadIn_word ha (List.mem_filter.2 ⟨hf, hm⟩) hi hc hw (by simp [hh])

/-- A hole at each of these files, from both sides. -/
def unreadHoles (rels : List String) (files : List (String × String)) : Part where
  unit := "code that no reader reads"
  holes := files.flatMap fun (f, why) => rels.flatMap fun rel => [{ rel, src := .name f, why }, { rel, dst := .name f, why }]

/-- The same links, and more that is not known, with HTTP and without. -/
def Wired.blind (w : Wired) (files : List (String × String)) : Wired :=
  if files.isEmpty then w else
    let more (g : Graph) := g.more (unreadHoles (w.config.wires.map (·.rel)).eraseDups files) rfl
    { w with graph := more w.graph, still := w.still.map more }

/-- **What is not known of a file is not known without HTTP either**: the first part of an answer has these doubts too. -/
theorem blind_butHttp {w : Wired} {files : List (String × String)} : (w.blind files).butHttp.graph = (w.butHttp.blind files).graph := by
  unfold Wired.blind Wired.butHttp
  cases h : w.still <;> by_cases f : files.isEmpty = true <;> simp [h, f]

/-- Whether a reader that reads files like this one gives things of this kind. Then its own holes speak of the file. -/
def sameKind (point file : String) : Bool := codeOfUse (if point == "declaration" then "lean" else "grpc") file

/-- The line on stderr. A reader that failed took nothing. -/
def Took.said (t : Took) (w : Wired) (seen : List (String × List String) := []) : String :=
  let off := t.off ++ w.lost.map (·.2)
  { t with off }.line w.files seen

private def why_ : String → Option String :=
  whyUnread ["a/a.go", "c/c.lean"].contains (fun f => if f == "c/c.lean" then some "c/c.lean is not built" else none) (whyNot (stopped ["go.mod"]))
private def in_ (at_ : String) (has : List String) := (unreadIn why_ ["go.mod", "a/a.go", "a/b.py", "a/run", "c/c.lean", "docs/d.md"] [⟨at_, false⟩] "F" has.contains).map (·.1)
#guard why_ "c/c.lean" == some "it is not built" && why_ "X.PY" == some "Python (mitos has no reader for it)" && why_ "x.jl" == some "jl files (mitos has no reader for it)" && why_ "d.lean" == some "Lean (no lean-toolchain)"
private def missed_ (tests back : Bool) := (missedIn tests back why_ ["go.mod", "a/a.go", "a/a_test.go", "a/b.py", "t/t_test.go", "p/p.py", "p/p_test.go"] [⟨"a", false⟩, ⟨"t", false⟩, ⟨"p", false⟩] "F" fun f => !f.startsWith "p").map (·.1)
#guard missed_ false true == ["a/b.py", "p/p.py"] && missed_ false false == ["p/p.py"] && missed_ true true == ["a/a_test.go", "a/b.py", "t/t_test.go", "t/t_test.go", "p/p.py"]
#guard in_ "a" ["a/a.go", "a/b.py", "a/run"] == ["a/b.py", "a/run"] && in_ "a" [] == [] && in_ "c" [] == ["c/c.lean"] && in_ "docs" ["docs/d.md"] == []

end Cli
