module

public import Cli.Repo

public section

/-!
# What a reader asked the disk

A reader lists each question that it asked: a file that it read, a path that it looked for, a folder that it listed, a command that it ran. The
answers of now decide whether what it found is still true. `same_answers` says why that is enough, also for a reader that asks the next thing only because of the
last answer, and that needs no list of what a language can read.
-/

namespace Cli

/-- A path is from the root of the repository, or a whole one. -/
inductive Question where
  /-- The text of a file, or that it cannot be read. -/
  | file (path : String)
  /-- Whether there is a file or a folder. An absent one is a question too: a new file there can be the one that an import means. -/
  | there (path : String)
  /-- The folders in this folder, and its files whose name ends with one of these. -/
  | folder (path : String) (ends : List String)
  /-- The files in the folder of this path that have its name and an ending: `web/app.ts` for `web/app`. -/
  | beside (path : String)
  /-- Where a path leads through links. -/
  | real (path : String)
  | variable (name : String)
  /-- What a command prints, run in a folder. -/
  | command (run : List String) (dir : String)
  deriving DecidableEq, Hashable, Repr

/-- `h` is the hash of an answer. A disk gives an answer to each question. -/
def unchanged {A : Type} (h : A → UInt64) (asked : List (Question × UInt64)) (disk : Question → A) : Bool :=
  asked.all fun a => h (disk a.1) == a.2

/-! ### Why the same answers are enough -/

/-- A program that knows only what it asks. What it asks next can depend on each answer so far. -/
inductive Asks (A R : Type) where
  | done (r : R)
  | ask (q : Question) (next : A → Asks A R)

namespace Asks
variable {A R : Type}

/-- What it finds on this disk. -/
def finds (disk : Question → A) : Asks A R → R
  | done r => r
  | ask q next => (next (disk q)).finds disk

/-- What it asks there. -/
def asked (disk : Question → A) : Asks A R → List Question
  | done _ => []
  | ask q next => q :: (next (disk q)).asked disk

/-- What is kept beside what it found. -/
def kept (h : A → UInt64) (disk : Question → A) (p : Asks A R) : List (Question × UInt64) :=
  (p.asked disk).map fun q => (q, h (disk q))

/-- **If nothing that was asked has changed, a new run would find the same.** So what is kept can be used. `inj` is what is trusted of the hash: it tells
the two answers to one question apart. That a real reader lists all that it asked is trusted too, and tested. -/
theorem same_answers {h : A → UInt64} {old new : Question → A} {p : Asks A R}
    (inj : ∀ q ∈ p.asked old, h (new q) = h (old q) → new q = old q)
    (same : unchanged h (p.kept h old) new = true) : p.finds new = p.finds old := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [kept, asked, List.map_cons, unchanged, List.all_cons, Bool.and_eq_true, beq_iff_eq] at same
    have e := inj q List.mem_cons_self same.1
    simp only [finds, e]
    exact ih _ (fun q' hq => inj q' (List.mem_cons_of_mem _ hq)) same.2

/-- **If one answer is another one, what is kept is not used.** -/
theorem changed {h : A → UInt64} {old new : Question → A} {p : Asks A R} {q : Question} (hq : q ∈ p.asked old)
    (other : h (new q) ≠ h (old q)) : unchanged h (p.kept h old) new = false := by
  rw [unchanged, List.all_eq_false]
  exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, by simpa using other⟩

/-- info: 'Cli.Asks.same_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_answers

end Asks

/-! ### The disk -/

private def quiet {α : Type} (act : IO α) : IO (Option α) := try some <$> act catch _ => pure none

/-- What is at a path, behind each link: nothing, a file or a folder. -/
private def kindAt (path : System.FilePath) : IO Nat := do
  match ← quiet path.metadata with
  | none => return 0
  | some m => return if m.type == .dir then 2 else 1

private def inRoot (root path : String) : System.FilePath := if path.startsWith "/" then path else System.FilePath.mk root / path

/-- The hash of the answer of now. A question that cannot be answered has an answer too. -/
def Question.now (root : String) : Question → IO UInt64
  | .file p => return hash ((← quiet (IO.FS.readBinFile (inRoot root p))).map hash)
  | .there p => return hash (← kindAt (inRoot root p))
  | .folder p ends => do
    let some es := ← quiet (inRoot root p).readDir | return hash "no folder"
    let mut names := #[]
    for e in es do
      if ← (inRoot root p / e.fileName).isDir then names := names.push (e.fileName, true)
      else if ends.any (e.fileName.endsWith ·) then names := names.push (e.fileName, false)
    return hash (names.qsort (·.1 < ·.1))
  | .beside p => do
    let name := (p.splitOn "/").getLastD "" ++ "."
    let mut names := #[]
    for e in (← quiet ((inRoot root p).parent.getD root).readDir).getD #[] do
      if e.fileName.startsWith name && !(← e.path.isDir) then names := names.push e.fileName
    return hash (names.qsort (· < ·))
  | .real p => return hash ((← quiet (IO.FS.realPath (inRoot root p))).map toString)
  | .variable n => return hash (← IO.getEnv n)
  | .command [] _ => return 0
  | .command (c :: as) dir => do
    let o ← quiet (IO.Process.output { cmd := c, args := as.toArray, cwd := some (inRoot root dir) })
    return hash (o.map fun o => (o.exitCode, o.stdout))

/-- The answers of now, a few at a time. -/
def answers (root : String) (qs : List Question) : IO (List UInt64) := do
  let (slow, fast) := qs.toArray.zipIdx.partition fun (q, _) => q matches .command ..
  let size := max 1 ((fast.size + 7) / 8)
  let parts := slow.map (#[·]) ++ (Array.range 8).map fun i => fast.extract (i * size) ((i + 1) * size)
  let tasks ← parts.mapM fun part => IO.asTask (part.mapM fun (q, i) => return (i, ← q.now root))
  let mut out := Array.replicate qs.length 0
  for t in tasks do
    for (i, x) in ← IO.ofExcept (← IO.wait t) do out := out.set! i x
  return out.toList

/-- The questions whose answer can have been another one for a while in this time, both ends included.

`before` has the answers of its start and `after` those of its end. If a question has both, two answers that differ say it, and the time of the file says if it only came back. Of
another question nobody knows the answer at the start, so the folder of its path counts too: a file that is put in the place of another one keeps its own time, and its folder has
the new one. A path where nothing is counts as not written, and so does a folder if only its being there was asked for: it can be one like `/tmp`, where others write all the time. -/
def movedIn (root : String) (before after : Std.HashMap Question UInt64) (qs : List Question) (first last : IO.FS.SystemTime) : IO (List Question) := do
  let known ← IO.mkRef (∅ : Std.HashMap String Bool)
  let written (f : System.FilePath) : IO Bool := do
    if let some b := (← known.get)[f.toString]? then return b
    let b := (← quiet f.metadata).any fun m => first ≤ m.modified && m.modified ≤ last
    known.modify (·.insert f.toString b)
    return b
  qs.filterM fun q => do
    let old := before[q]?
    if old.isSome && old != after[q]? then return true
    let some p := (match q with | .file p | .there p | .folder p _ | .real p => some p | _ => none) | return false
    let at_ := inRoot root p
    for f in at_ :: (← quiet (IO.FS.realPath at_)).toList do
      let some m ← quiet f.metadata | continue
      if m.type == .dir && !(q matches .folder ..) then continue
      for d in f :: (if old.isSome then [] else f.parent.toList) do if ← written d then return true
    return false

end Cli
