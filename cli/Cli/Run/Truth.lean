module

public import Cli.Run.Verdict
import all Cli.Run.Verdict
import all Cli.Passed

public section

/-!
# `PASSED` is true

`mitos run` says `PASSED` only if each command that was asked for has ended with 0, on exactly these files (`passed_true`). The
decisions are the functions of `Run.Verdict` and `Passed`, which the program runs. The processes and the disk around them are a
model here, `Step`: calls, workers that are killed at any time, edits and deleted folders, in any order.

Not in the model, and so trusted: `treeOf` gives two names to two states of the files that Git can tell apart. A file that Git
ignores, or that changed and changed back while a command ran, is not seen. The lock lets one worker run at a time.
-/

namespace Cli.Truth

/-! ### All that can happen -/

/-- A command that ran to its end, with the files before and after it. -/
structure Ran where
  before : String
  command : String
  code : Nat
  after : String

/-- What `Job.record` writes. -/
def _root_.Cli.Folder.record (f : Folder) (e : Ended) : Folder := { f with ends := f.ends ++ [e] }

/-- The file of passes, the folders of runs by their name, and all commands that ended. -/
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
      Step w { passes := f.pass w.passes c (f.ended code seconds after)
               folders := set w.folders name (some (f.record (f.ended code seconds after))), history := ⟨now, c, code, after⟩ :: w.history }
  /-- It is killed after it kept the pass and before it wrote the end. -/
  | half (w name f now c code seconds after) (hf : w.folders name = some f) (hn : f.next now = .run c) :
      Step w { w with passes := f.pass w.passes c (f.ended code seconds after), history := ⟨now, c, code, after⟩ :: w.history }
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

private theorem parse_line {p : String × String} (h : fits p.1 = true ∧ fits p.2 = true) : parsePass (lineOfPass p) = some p := by
  have := String.toList_split_intercalate (c := '\t') (l := [p.1, p.2]) (by simp_all [fits])
  rw [show String.singleton '\t' = "\t" from rfl] at this
  rw [parsePass, lineOfPass, this]; rfl

private theorem parse_empty : parsePass "" = none := by
  simp [parsePass]

/-- What is read back is what was written, for lines that fit. -/
theorem read_write {ps : List (String × String)} (h : ∀ p ∈ ps, fits p.1 = true ∧ fits p.2 = true) :
    readPasses ("\n".intercalate (ps.map lineOfPass)) = ps := by
  have := String.toList_split_intercalate (c := '\n') (l := ps.map lineOfPass) (by
    intro s hs hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    have := h p hp
    simp_all [fits, lineOfPass])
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
private structure Good (w : World) : Prop where
  passes : ∀ t c, (t, c) ∈ readPasses w.passes → Passed w t c
  before : ∀ n f, w.folders n = some f → ∀ c ∈ f.asked, c ∉ f.todo → Passed w f.tree c
  ends : ∀ n f, w.folders n = some f → ∀ (i : Nat) (e : Ended), f.ends[i]? = some e → e.good = true → ∀ c, f.todo[i]? = some c → Passed w f.tree c

/-- What the worker runs next is the next command, and a good end of it is a pass on these files. -/
private theorem ran_new {f : Folder} {now c : String} (hn : f.next now = .run c) (code seconds : Nat) (after : String) (h : List Ran) :
    f.todo[f.ends.length]? = some c ∧ ((f.ended code seconds after).good = true → ⟨f.tree, c, 0, f.tree⟩ ∈ (⟨now, c, code, after⟩ : Ran) :: h) := by
  have hc : f.todo[f.ends.length]? = some c ∧ now = f.tree := by simp only [Folder.next] at hn; grind
  refine ⟨hc.1, fun hg => ?_⟩
  simp [Folder.ended, Ended.good] at hg
  obtain ⟨rfl, rfl⟩ := hg
  rw [hc.2]; exact .head _

private theorem kept {passes c : String} {f : Folder} {e : Ended} {r : Ran} {h : List Ran}
    (hp : ∀ t c, (t, c) ∈ readPasses passes → (⟨t, c, 0, t⟩ : Ran) ∈ h) (new : e.good = true → (⟨f.tree, c, 0, f.tree⟩ : Ran) ∈ r :: h) :
    ∀ t d, (t, d) ∈ readPasses (f.pass passes c e) → (⟨t, d, 0, t⟩ : Ran) ∈ r :: h := by
  intro t d hd
  unfold Folder.pass at hd; split at hd
  · rename_i hg
    rcases read_add hd with h | h
    · cases h; exact new hg
    · exact .tail _ (hp _ _ h)
  · exact .tail _ (hp _ _ hd)

private theorem good {w : World} (h : Reachable w) : Good w := by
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
      obtain ⟨hc, new⟩ := ran_new hn code seconds after ‹World›.history
      refine ⟨kept hp new, fun n g hg => ?_, fun n g hg => ?_⟩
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
            cases hc.symm.trans hd
            exact new hgood
        · exact fun i e hi hgood d hd => .tail _ (he _ g hg i e hi hgood d hd)
    | half name f now c code seconds after hf hn =>
      obtain ⟨-, new⟩ := ran_new hn code seconds after ‹World›.history
      exact ⟨kept hp new, fun n g hg d h h' => .tail _ (hb _ g hg d h h'), fun n g hg i e hi hgood d hd => .tail _ (he _ g hg i e hi hgood d hd)⟩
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

end Cli.Truth
