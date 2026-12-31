module

public import Cli.Homes
public import Cli.Languages
public import Mitos.Direct
meta import Cli.Homes
meta import Cli.Languages

public section

/-!
# Code that no reader reads, where somebody asks about it

A Go project can have a folder of Python. `mitos uses Save --in py` is then no question that Go can answer: `missing: none` would say that somebody looked.
So the answer gets a hole there. Without `--in` such code matters only if a name is not found.
-/

namespace Cli
open Mitos

private def hasWordIn (off : List (String × String × String)) (word f : String) : String :=
  s!"{f} has the word {word}, and no reader says anything of it: {reasons (whyNot off f).toList}"

/-- Files that can hide a use from this question, each with the reason. All code of a folder can be of such languages. Else it matters if the word stands
in such a file and in no file of the folder that is read. `having` has the files with the word. -/
def unreadIn (off : List (String × String × String)) (onDisk : List String) (areas : List Area) (word : String) (having : List String) : List (String × String) :=
  areas.flatMap fun a =>
    let code := onDisk.filter fun f => a.hasFile f && isCode f
    let dark := code.filter fun f => (whyNot off f).isSome
    let words := (dark.filter having.contains).map fun f => (f, hasWordIn off word f)
    if dark.length == code.length then
      (code.take 1).map (fun f => (f, s!"{if a.at_ == "" then "all of it" else a.at_} has code, and no reader says anything of it: {reasons (unique (dark.filterMap (whyNot off)))}")) ++ words
    else if code.any fun f => (whyNot off f).isNone && having.contains f then [] else words

/-- **A folder whose code nobody reads opens the answer.** -/
theorem unreadIn_folder {off : List (String × String × String)} {onDisk : List String} {areas : List Area} {word : String} {having : List String} {a : Area} {f : String}
    (ha : a ∈ areas) (hf : f ∈ onDisk) (hi : a.hasFile f = true) (hc : isCode f = true)
    (h : ∀ g ∈ onDisk, a.hasFile g = true → isCode g = true → (whyNot off g).isSome = true) : unreadIn off onDisk areas word having ≠ [] := by
  intro hn
  have hn := List.flatMap_eq_nil_iff.1 hn a ha
  have hm : f ∈ onDisk.filter fun f => a.hasFile f && isCode f := List.mem_filter.2 ⟨hf, by simp [hi, hc]⟩
  have hd : (onDisk.filter fun f => a.hasFile f && isCode f).filter (fun f => (whyNot off f).isSome) = onDisk.filter fun f => a.hasFile f && isCode f :=
    List.filter_eq_self.2 fun g hg => by
      have := List.mem_filter.1 hg
      simp only [Bool.and_eq_true] at this
      exact h g this.1 this.2.1 this.2.2
  simp only [hd, beq_self_eq_true, ite_true, List.append_eq_nil_iff, List.map_eq_nil_iff, List.take_eq_nil_iff] at hn
  rcases hn.1 with h | h
  · simp at h
  · simp [h] at hm

/-- **And so does the word, if it stands only in such files.** -/
theorem unreadIn_word {off : List (String × String × String)} {onDisk : List String} {areas : List Area} {word : String} {having : List String} {a : Area} {f : String}
    (ha : a ∈ areas) (hf : f ∈ onDisk) (hi : a.hasFile f = true) (hc : isCode f = true) (hw : (whyNot off f).isSome = true) (hh : f ∈ having)
    (h : ∀ g ∈ onDisk, a.hasFile g = true → isCode g = true → g ∈ having → (whyNot off g).isSome = true) :
    ∃ why, (f, why) ∈ unreadIn off onDisk areas word having := by
  have hm : (f, hasWordIn off word f) ∈
      (((onDisk.filter fun f => a.hasFile f && isCode f).filter fun f => (whyNot off f).isSome).filter having.contains).map fun f =>
        (f, hasWordIn off word f) :=
    List.mem_map.2 ⟨f, by simp [hf, hi, hc, hw, hh], rfl⟩
  refine ⟨hasWordIn off word f, List.mem_flatMap.2 ⟨a, ha, ?_⟩⟩
  dsimp only
  split
  · exact List.mem_append_right _ hm
  · split
    · next hx =>
      obtain ⟨g, hg, hx⟩ := List.any_eq_true.1 hx
      simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at hg hx
      have := h g hg.1 hg.2.1 hg.2.2 hx.2
      simp [hx.1] at this
    · exact hm

/-- The languages whose reader failed. -/
def Wired.lost (w : Wired) : List (String × String × String) :=
  spoken.filterMap fun (r, language, _) => if w.failed.any (·.startsWith s!"the reader {r} failed") then some (r, language, "its reader failed, see `mitos doctor`") else none

/-- The languages that are here and were not read: nothing turned their reader on, it failed, or `mitos.toml` or `--use` names others. -/
def Wired.dark (w : Wired) : List (String × String × String) :=
  stopped w.files ++ w.lost ++ spoken.filterMap fun (r, language, use) => if w.config.readers.contains r then none else some (r, language, s!"--use {use} reads it")

/-- A hole at each of these files, from both sides. -/
def unreadHoles (rels : List String) (files : List (String × String)) : Part where
  unit := "code that no reader reads"
  holes := files.flatMap fun (f, why) => rels.flatMap fun rel => [{ rel, src := .name f, why }, { rel, dst := .name f, why }]

/-- The same links, and more that is not known. -/
def Wired.blind (w : Wired) (files : List (String × String)) : Wired :=
  if files.isEmpty then w else { w with graph := w.graph.more (unreadHoles (w.config.wires.map (·.rel)).eraseDups files) rfl }

/-- The line on stderr. A reader that failed took nothing. -/
def Took.said (t : Took) (w : Wired) (seen : List (String × List String) := []) : String :=
  let off := t.off ++ w.lost.map (·.2)
  { t with off }.line w.files seen

private def files_ := ["go.mod", "a/a.go", "a/b.py", "py/c.py", "docs/d.md"]
private def found_ (at_ : String) (having : List String) := (unreadIn (stopped files_) files_ [⟨at_, false⟩] "F" having).map (·.1)
#guard found_ "py" [] == ["py/c.py"] && found_ "docs" [] == [] && found_ "a" [] == [] && found_ "a" ["a/b.py"] == ["a/b.py"] && found_ "a" ["a/a.go", "a/b.py"] == []

end Cli
