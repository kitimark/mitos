module
public import Cli.Run
import all Cli.Run
meta import Cli.Repo

/-!
# Prototype: `mitos run` says PASSED only if every asked command passed on these files

The decisions of `Cli/Run.lean` and `Cli/Passed.lean` without processes and files. A driver would only read and write
what these functions say. `history` is what really happened, so the last theorem is about the runs and not about the notes.
-/

namespace Cli.Pure

/-! ### Which passes are kept: the text of `.git/mitos-passed` -/

/-- A command that does not fit on one line of the file is not kept, so it only runs again. -/
def fits (s : String) : Bool := !s.toList.contains '\n' && !s.toList.contains '\t'

def lineOf (p : String × String) : String := "\t".intercalate [p.1, p.2]

def parseLine (l : String) : Option (String × String) :=
  match (l.split '\t').toList.map (·.copy) with
  | [t, c] => some (t, c)
  | _ => none

def readPasses (text : String) : List (String × String) :=
  ((text.split '\n').toList.map (·.copy)).filterMap parseLine

def addPass (text : String) (p : String × String) : String :=
  let all := ((readPasses text).filter (· != p) ++ [p]).filter fun q => fits q.1 && fits q.2
  "\n".intercalate ((all.reverse.take 200).reverse.map lineOf)

/-! ### One run: its folder under `.git/mitos-run` -/

structure Folder where
  tree : String
  /-- What the caller asked for. Today only `todo` is written down. -/
  asked : List String
  /-- Those of them that had not passed on this tree. -/
  todo : List String
  ends : List Ended := []
  stopped : Bool := false

def Folder.new (passes tree : String) (asked : List String) : Folder :=
  { tree, asked, todo := asked.filter fun c => !(readPasses passes).contains (tree, c) }

inductive Next where
  | run (command : String) | stop | nothing

/-- What the worker does, when the files are `now`. -/
def Folder.next (f : Folder) (now : String) : Next :=
  if f.stopped then .nothing else match f.todo[f.ends.length]? with
  | none => .nothing
  | some c => if now == f.tree then .run c else .stop

def Folder.record (f : Folder) (code seconds : Nat) (after : String) : Folder :=
  { f with ends := f.ends ++ [⟨code, seconds, after == f.tree⟩] }

/-- What the caller gets to know. A folder that is for another question says nothing. -/
def Folder.verdict (f : Folder) (tree : String) (asked : List String) : Verdict :=
  if f.tree != tree || f.asked != asked then .unknown
  else if f.ends.any (·.code != 0) then .failed
  else if f.ends.length == f.todo.length && f.ends.all (·.good) then .passed
  else .unknown

/-! ### All that can happen -/

/-- A command that ran to its end, with the files before and after it. -/
structure Ran where
  before : String
  command : String
  code : Nat
  after : String

structure World where
  passes : String := ""
  folders : String → Option Folder := fun _ => none
  history : List Ran := []

def set (fs : String → Option Folder) (name : String) (f : Option Folder) : String → Option Folder :=
  fun n => if n = name then f else fs n

inductive Step : World → World → Prop
  /-- A call that finds no folder makes one. -/
  | call (w name tree asked) : Step w { w with folders := set w.folders name (some (.new w.passes tree asked)) }
  /-- The worker runs the next command and writes the result down. -/
  | work (w name f now c code seconds after) (hf : w.folders name = some f) (hn : f.next now = .run c) :
      Step w { passes := if code == 0 && after == f.tree then addPass w.passes (f.tree, c) else w.passes
               folders := set w.folders name (some (f.record code seconds after)), history := ⟨now, c, code, after⟩ :: w.history }
  /-- It is killed before that. The command may have ended. -/
  | killed (w r) : Step w { w with history := r :: w.history }
  /-- The files changed. -/
  | stop (w name f) (hf : w.folders name = some f) : Step w { w with folders := set w.folders name (some { f with stopped := true }) }
  /-- The folder of a run that somebody has read is deleted. -/
  | drop (w name) : Step w { w with folders := set w.folders name none }

inductive Reachable : World → Prop
  | init : Reachable {}
  | step {w w'} : Reachable w → Step w w' → Reachable w'

/-- The command really ended with 0, on files that were `tree` before it and after it. -/
def Passed (w : World) (tree c : String) : Prop := ⟨tree, c, 0, tree⟩ ∈ w.history

/-! ### Proofs -/

private theorem parse_line {p : String × String} (h : fits p.1 = true ∧ fits p.2 = true) : parseLine (lineOf p) = some p := by
  have := String.toList_split_intercalate (c := '\t') (l := [p.1, p.2]) (by simp_all [fits])
  rw [show String.singleton '\t' = "\t" from rfl] at this
  rw [parseLine, lineOf, this]; rfl

private theorem parse_empty : parseLine "" = none := by
  simp [parseLine]

/-- What is read back is what was written, for lines that fit. -/
theorem read_write {ps : List (String × String)} (h : ∀ p ∈ ps, fits p.1 = true ∧ fits p.2 = true) :
    readPasses ("\n".intercalate (ps.map lineOf)) = ps := by
  have := String.toList_split_intercalate (c := '\n') (l := ps.map lineOf) (by
    intro s hs hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    have := h p hp
    simp_all [fits, lineOf])
  rw [show String.singleton '\n' = "\n" from rfl] at this
  rw [readPasses, this]
  split
  · simp_all [parse_empty]
  · clear this
    induction ps with
    | nil => rfl
    | cons p ps ih => cases ps <;> simp_all [parse_line (h p (.head _))]

/-- Keeping one pass adds no other one. -/
theorem read_add {text : String} {p q : String × String} (h : q ∈ readPasses (addPass text p)) : q = p ∨ q ∈ readPasses text := by
  simp only [addPass] at h
  rw [read_write] at h
  · have := List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 h))
    simp only [List.mem_filter, List.mem_append, List.mem_singleton] at this
    rcases this.1 with h | h
    · exact .inr h.1
    · exact .inl h
  · intro r hr
    have := List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 hr))
    simpa using (List.mem_filter.1 this).2

/-- What the notes say has happened. -/
structure Good (w : World) : Prop where
  passes : ∀ t c, (t, c) ∈ readPasses w.passes → Passed w t c
  before : ∀ n f, w.folders n = some f → ∀ c ∈ f.asked, c ∉ f.todo → Passed w f.tree c
  ends : ∀ n f, w.folders n = some f → ∀ (i : Nat) (e : Ended), f.ends[i]? = some e → e.good = true → ∀ c, f.todo[i]? = some c → Passed w f.tree c

theorem good {w : World} (h : Reachable w) : Good w := by
  induction h with
  | init => exact ⟨by simp [readPasses, parse_empty], by simp, by simp⟩
  | step _ s ih =>
    obtain ⟨hp, hb, he⟩ := ih
    cases s with
    | call name tree asked =>
      refine ⟨hp, fun n f hf => ?_, fun n f hf => ?_⟩ <;> simp only [set] at hf <;> split at hf
      · cases hf; intro c hc hn; exact hp _ _ (by simpa [Folder.new, show c ∈ asked from hc] using hn)
      · exact hb n f hf
      · cases hf; simp [Folder.new]
      · exact he n f hf
    | work name f now c code seconds after hf hn =>
      have hc : f.todo[f.ends.length]? = some c ∧ now = f.tree := by
        simp only [Folder.next] at hn; grind
      have new : code = 0 → after = f.tree → ⟨f.tree, c, 0, f.tree⟩ ∈ (⟨now, c, code, after⟩ : Ran) :: ‹World›.history := by
        rintro rfl rfl; rw [hc.2]; exact .head _
      refine ⟨fun t d h => ?_, fun n g hg => ?_, fun n g hg => ?_⟩
      · simp only at h; split at h
        · rcases read_add h with h | h
          · cases h; exact new (by simp_all) (by simp_all)
          · exact .tail _ (hp _ _ h)
        · exact .tail _ (hp _ _ h)
      · simp only [set] at hg; split at hg
        · cases hg; exact fun d h h' => .tail _ (hb _ f hf d h h')
        · exact fun d h h' => .tail _ (hb _ g hg d h h')
      · simp only [set] at hg; split at hg
        · cases hg; intro i e hi hgood d hd
          simp only [Folder.record, List.getElem?_append] at hi hd
          split at hi
          · exact .tail _ (he _ f hf i e hi hgood d hd)
          · have : i = f.ends.length := by grind
            subst this; simp at hi; subst hi
            simp [Ended.good] at hgood
            cases hc.1.symm.trans hd
            exact new hgood.1 hgood.2
        · exact fun i e hi hgood d hd => .tail _ (he _ g hg i e hi hgood d hd)
    | killed r => exact ⟨fun t c h => .tail _ (hp t c h), fun n f hf c h h' => .tail _ (hb n f hf c h h'),
        fun n f hf i e h h' c h'' => .tail _ (he n f hf i e h h' c h'')⟩
    | stop name f hf =>
      refine ⟨hp, fun n g hg => ?_, fun n g hg => ?_⟩ <;> simp only [set] at hg <;> split at hg
      · cases hg; exact hb _ f hf
      · exact hb n g hg
      · cases hg; exact he _ f hf
      · exact he n g hg
    | drop name =>
      refine ⟨hp, fun n g hg => ?_, fun n g hg => ?_⟩ <;> simp only [set] at hg <;> split at hg
      · cases hg
      · exact hb n g hg
      · cases hg
      · exact he n g hg

/-- **PASSED is true.** Whatever happened before, with any number of calls, edits and killed processes: each command that
was asked for has ended with 0, on exactly these files. -/
theorem passed_true {w : World} (h : Reachable w) {n f tree asked} (hf : w.folders n = some f)
    (hv : f.verdict tree asked = .passed) : ∀ c ∈ asked, Passed w tree c := by
  intro c hc
  simp only [Folder.verdict] at hv
  split at hv; · cases hv
  rename_i hq
  split at hv; · cases hv
  split at hv
  · rename_i hall
    simp at hq hall
    obtain ⟨rfl, rfl⟩ := hq
    by_cases ht : c ∈ f.todo
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi' : i < f.ends.length := by omega
      exact (good h).ends n f hf i f.ends[i] (by simp) (hall.2 _ (List.getElem_mem _)) _ (by simp [hi])
    · exact (good h).before n f hf c hc ht
  · cases hv

/-- And a run in which all pass on the same files says so. -/
theorem passed_said {f : Folder} (hn : f.ends.length = f.todo.length) (h : ∀ e ∈ f.ends, e.good = true) :
    f.verdict f.tree f.asked = .passed := by
  have : ∀ e ∈ f.ends, e.code = 0 := fun e he => by have := h e he; simp [Ended.good] at this; exact this.1
  simp [Folder.verdict, hn]; grind

/-! ### The same file as `Cli/Passed.lean` writes and reads it now -/

meta def nowRead (text : String) : List (String × String) := (lines text).filterMap fun l => match l.splitOn "\t" with
  | [t, c] => some (t, c)
  | _ => none
meta def nowAdd (text : String) (p : String × String) : String :=
  let old := lines text
  let new := s!"{p.1}\t{p.2}"
  "\n".intercalate (((old.filter (· != new)) ++ [new]).reverse.take 200).reverse ++ "\n"

-- `read_add` is false for it: a pass of two lines is a pass of the first one alone.
#guard nowRead (nowAdd "" ("T", "./bad.sh\ntrue")) == [("T", "./bad.sh")]
#guard readPasses (addPass "" ("T", "./bad.sh\ntrue")) == []
#guard readPasses (addPass (addPass "" ("T", "a")) ("T", "b c")) == [("T", "a"), ("T", "b c")]

#print axioms passed_true
#print axioms passed_said

end Cli.Pure
