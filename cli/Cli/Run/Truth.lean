module

public import Cli.Run.Verdict
import all Cli.Run.Verdict
import all Cli.Run.Held
import all Cli.Passed

public section

/-!
# `PASSED` is true

`mitos run` says `PASSED` only if each command that was asked for has ended with 0, on exactly these files and with the same variables, and nobody wrote one of
them while it ran, also not with an edit that was taken back (`passed_true`). The decisions are the functions of `Run.Verdict`,
`Run.Held` and `Passed`, which the program runs. The processes and the disk around them are a model here, `Step`: calls, workers that are
killed at any time, edits and deleted folders, in any order.

Not in the model, and so trusted: `envName` names all variables that matter, `lookAt` gives two names to two states of the files, and what `Run.Held` lists. A file that Git ignores is
not seen, and no new file that was gone again when a command ended. The lock lets one worker run at a time.
-/

namespace Cli.Truth
open Held

-- How Git names and lists the files.
variable (G : Git)

/-! ### All that can happen -/

/-- A command that ran to its end. The stamps of the files were taken at `before`, and their name at `named`. Then the command ran,
and the second look has the stamps of `after`. -/
structure Ran where
  before : Disk
  named : Disk
  /-- What `envName` calls the variables that it got. -/
  env : String
  command : String
  code : Nat
  after : Disk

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
  | call (w name tree env asked) : Step w { w with folders := set w.folders name (some (.new w.passes tree env asked)) }
  /-- The worker runs the next command and writes the result down. -/
  | work (w name f before named env c code seconds after last) (hf : w.folders name = some f) (hn : f.next (G.name named) env = .run c) (hs : before.Sound) :
      Step w { passes := f.pass w.passes c (f.ended code seconds (G.look before named) (G.look after last))
               folders := set w.folders name (some (f.record (f.ended code seconds (G.look before named) (G.look after last))))
               history := ⟨before, named, env, c, code, after⟩ :: w.history }
  /-- It is killed after it kept the pass and before it wrote the end. -/
  | half (w name f before named env c code seconds after last) (hf : w.folders name = some f) (hn : f.next (G.name named) env = .run c) (hs : before.Sound) :
      Step w { w with passes := f.pass w.passes c (f.ended code seconds (G.look before named) (G.look after last))
                      history := ⟨before, named, env, c, code, after⟩ :: w.history }
  /-- It is killed before that. The command may have ended. -/
  | killed (w r) : Step w { w with history := r :: w.history }
  /-- The files changed. -/
  | stop (w name f) (hf : w.folders name = some f) : Step w { w with folders := set w.folders name (some { f with stopped := true }) }
  /-- The folder of a run that somebody has read is deleted. -/
  | drop (w name) : Step w { w with folders := set w.folders name none }

inductive Reachable : World → Prop
  | init : Reachable {}
  | step {w w'} : Reachable w → Step G w w' → Reachable w'

/-- It ended with 0 on the files that `tree` names and with the variables that `env` names, and at each moment from the first look to the second each of them was the same. -/
def Ran.Good (r : Ran) (tree env c : String) : Prop :=
  r.command = c ∧ r.code = 0 ∧ r.env = env ∧ G.name r.named = tree ∧
    ∀ d, Edits r.before d → Edits d r.after → ∀ p ∈ G.paths r.before, d.file p = r.before.file p

/-- Such a run happened. -/
def Passed (w : World) (tree env c : String) : Prop := ∃ r ∈ w.history, r.Good G tree env c

/-! ### Proofs -/

private theorem parse_line {p : Pass} (h : fits p.1 = true ∧ fits p.2.1 = true ∧ fits p.2.2 = true) : parsePass (lineOfPass p) = some p := by
  have := String.toList_split_intercalate (c := '\t') (l := [p.1, p.2.1, p.2.2]) (by simp_all [fits])
  rw [show String.singleton '\t' = "\t" from rfl] at this
  rw [parsePass, lineOfPass, this]; rfl

private theorem parse_empty : parsePass "" = none := by
  simp [parsePass]

/-- What is read back is what was written, for lines that fit. -/
theorem read_write {ps : List Pass} (h : ∀ p ∈ ps, fits p.1 = true ∧ fits p.2.1 = true ∧ fits p.2.2 = true) :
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
theorem read_add {text : String} {p q : Pass} (h : q ∈ readPasses (addPass text p)) : q = p ∨ q ∈ readPasses text := by
  simp only [addPass] at h
  rw [read_write] at h
  · have := List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 h))
    simp only [List.mem_filter, List.mem_append, List.mem_singleton] at this
    rcases this.1 with h | h
    · exact .inr h.1
    · exact .inl h
  · intro r hr
    have := List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 hr))
    simpa [and_assoc] using (List.mem_filter.1 this).2

/-- What the notes say has happened. -/
private structure Good (w : World) : Prop where
  passes : ∀ t e c, (t, e, c) ∈ readPasses w.passes → Passed G w t e c
  before : ∀ n f, w.folders n = some f → ∀ c ∈ f.asked, c ∉ f.todo → Passed G w f.tree f.env c
  ends : ∀ n f, w.folders n = some f → ∀ (i : Nat) (e : Ended), f.ends[i]? = some e → e.good = true → ∀ c, f.todo[i]? = some c → Passed G w f.tree f.env c

/-- What the worker runs next is the next command, and a good end of it is a pass on these files. -/
private theorem ran_new {f : Folder} {before named after last : Disk} {env c : String} (hn : f.next (G.name named) env = .run c) (hs : before.Sound)
    (code seconds : Nat) (h : List Ran) :
    f.todo[f.ends.length]? = some c ∧ ((f.ended code seconds (G.look before named) (G.look after last)).good = true →
      ∃ r ∈ (⟨before, named, env, c, code, after⟩ : Ran) :: h, r.Good G f.tree f.env c) := by
  have hc : f.todo[f.ends.length]? = some c := by simp only [Folder.next] at hn; grind
  have hv : env = f.env := by simp only [Folder.next] at hn; grind
  refine ⟨hc, fun hg => ⟨_, .head _, rfl, ?_⟩⟩
  simp only [Folder.ended, Ended.good, Bool.and_eq_true, beq_iff_eq] at hg
  exact ⟨hg.1, hv, hg.2.1, fun d h1 h2 => held_still G hs hg.2.2 h1 h2⟩

private theorem later {h : List Ran} (r : Ran) {t e c : String} (hp : ∃ q ∈ h, q.Good G t e c) : ∃ q ∈ r :: h, q.Good G t e c :=
  let ⟨q, hq, hg⟩ := hp
  ⟨q, .tail _ hq, hg⟩

private theorem kept {passes c : String} {f : Folder} {e : Ended} {r : Ran} {h : List Ran}
    (hp : ∀ t v c, (t, v, c) ∈ readPasses passes → ∃ q ∈ h, q.Good G t v c) (new : e.good = true → ∃ q ∈ r :: h, q.Good G f.tree f.env c) :
    ∀ t v d, (t, v, d) ∈ readPasses (f.pass passes c e) → ∃ q ∈ r :: h, q.Good G t v d := by
  intro t v d hd
  unfold Folder.pass at hd; split at hd
  · rename_i hg
    rcases read_add hd with h | h
    · cases h; exact new hg
    · exact later G _ (hp _ _ _ h)
  · exact later G _ (hp _ _ _ hd)

private theorem good {w : World} (h : Reachable G w) : Good G w := by
  induction h with
  | init => exact ⟨by simp [readPasses, parse_empty], by simp, by simp⟩
  | step _ s ih =>
    obtain ⟨hp, hb, he⟩ := ih
    cases s with
    | call name tree env asked =>
      refine ⟨hp, fun n f hf => ?_, fun n f hf => ?_⟩ <;> simp only [set] at hf <;> split at hf
      · cases hf; intro c hc hn; exact hp _ _ _ (by simpa [Folder.new, show c ∈ asked from hc] using hn)
      · exact hb n f hf
      · cases hf; simp [Folder.new]
      · exact he n f hf
    | work name f before named env c code seconds after last hf hn hs =>
      obtain ⟨hc, new⟩ := ran_new G (after := after) (last := last) hn hs code seconds ‹World›.history
      refine ⟨kept G hp new, fun n g hg => ?_, fun n g hg => ?_⟩
      · simp only [set] at hg; split at hg
        · cases hg; exact fun d h h' => later G _ (hb _ f hf d h h')
        · exact fun d h h' => later G _ (hb _ g hg d h h')
      · simp only [set] at hg; split at hg
        · cases hg; intro i e hi hgood d hd
          simp only [Folder.record, List.getElem?_append] at hi hd
          split at hi
          · exact later G _ (he _ f hf i e hi hgood d hd)
          · have : i = f.ends.length := by grind
            subst this; simp at hi; subst hi
            cases hc.symm.trans hd
            exact new hgood
        · exact fun i e hi hgood d hd => later G _ (he _ g hg i e hi hgood d hd)
    | half name f before named env c code seconds after last hf hn hs =>
      obtain ⟨-, new⟩ := ran_new G (after := after) (last := last) hn hs code seconds ‹World›.history
      exact ⟨kept G hp new, fun n g hg d h h' => later G _ (hb _ g hg d h h'), fun n g hg i e hi hgood d hd => later G _ (he _ g hg i e hi hgood d hd)⟩
    | killed r => exact ⟨fun t v c h => later G _ (hp t v c h), fun n f hf c h h' => later G _ (hb n f hf c h h'),
        fun n f hf i e h h' c h'' => later G _ (he n f hf i e h h' c h'')⟩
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
was asked for has ended with 0, on exactly these files and with the same variables, and none of them was another one at any moment while it ran. -/
theorem passed_true {w : World} (h : Reachable G w) {n f tree env asked} (hf : w.folders n = some f)
    (hv : f.verdict tree env asked = .passed) : ∀ c ∈ asked, Passed G w tree env c := by
  intro c hc
  simp only [Folder.verdict] at hv
  split at hv; · cases hv
  rename_i hq
  split at hv; · cases hv
  split at hv
  · rename_i hall
    simp at hq hall
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    by_cases ht : c ∈ f.todo
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi' : i < f.ends.length := by omega
      exact (good G h).ends n f hf i f.ends[i] (by simp) (hall.2 _ (List.getElem_mem _)) _ (by simp [hi])
    · exact (good G h).before n f hf c hc ht
  · cases hv

/-- **PASSED is never said if one of the commands runs nothing**, and else it is what the run says. -/
theorem with_passed {v : Verdict} {nothing : List String} : v.with nothing = .passed ↔ v = .passed ∧ nothing = [] := by
  cases v <;> cases nothing <;> simp [Verdict.with]

/-- And a run in which all pass on the same files says so. -/
theorem passed_said {f : Folder} (hn : f.ends.length = f.todo.length) (h : ∀ e ∈ f.ends, e.good = true) :
    f.verdict f.tree f.env f.asked = .passed := by
  have : ∀ e ∈ f.ends, e.code = 0 := fun e he => by have := h e he; simp [Ended.good] at this; exact this.1
  simp [Folder.verdict, hn]; grind

/-! ### The same file as `Cli/Passed.lean` once wrote and read it -/

meta def nowRead (text : String) : List (String × String) := (lines text).filterMap fun l => match l.splitOn "\t" with
  | [t, c] => some (t, c)
  | _ => none
meta def nowAdd (text : String) (p : String × String) : String :=
  let old := lines text
  let new := s!"{p.1}\t{p.2}"
  "\n".intercalate (((old.filter (· != new)) ++ [new]).reverse.take 200).reverse ++ "\n"

-- `read_add` is false for it: a pass of two lines is a pass of the first one alone.
#guard nowRead (nowAdd "" ("T", "./bad.sh\ntrue")) == [("T", "./bad.sh")]
#guard readPasses (addPass "" ("T", "E", "./bad.sh\ntrue")) == []
#guard readPasses (addPass (addPass "" ("T", "E", "a")) ("T", "E", "b c")) == [("T", "E", "a"), ("T", "E", "b c")]

end Cli.Truth
