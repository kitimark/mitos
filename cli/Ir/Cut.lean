module

public import Ir.Facts
public import Cli.RuleBook
meta import Ir.Facts
meta import Cli.RuleBook
import all Cli.Found.Basic
import all Cli.Found.Line
import all Ir.Told

public section

/-!
# A part of a project that is too large

The values of some programs are so many that nobody can wait for them, or that the memory is too small. Then `Ir.solved` stops, and what it found until then is true and not all. So
each name of this part gets a hole, to anything and from anything. `Cli/Proofs/Cut.lean` has what follows for an answer.
-/

namespace Ir
open Mitos Std

/-- So many facts are followed at most. One question about etcd (4 million) takes 1 GB, one about grpc-go or Prometheus (17 million each) 2 to 3 GB. All projects that were seen to end
without a limit need less than 45 million, and hono and argo-cd have more than 100 million. A larger number only lets those wait longer for an answer that is cut too. -/
def most : Nat := 50000000

/-- The names of the files of these units. A name without a file can be one of them too, such as one of a library. `own`: and one that only another language has is none. -/
def namesOf (us : List Unit) : Cli.GroupLine :=
  { name := s!"names of the part with {(us.head?.map (·.name)).getD ""}", files := some (Told.once (us.flatMap fun u => u.name :: u.decls.map (·.file))), own := true }

/-- **What was not followed can be anything**, for each name of these units. An operation can be one that only another language has. -/
def cut (rels : List String) (us : List Unit) (n : Nat) : List Cli.Fact :=
  let g := namesOf us
  .group g :: rels.map fun rel =>
    let op := ["sends", "serves", "forwards"].contains rel
    Told.hole ((((us.find? (!·.decls.isEmpty)).or us.head?).map (·.name)).getD "") rel (if rel == "forwards" then .any else .group g.name) (if op then .any else .group g.name)
      s!"{Cli.Book.tooMany} (stopped after {n}), so only what was found until then is shown"

/-- **Each name of these files is one of them**, and so is a name that is in no file, if no other language has it. -/
theorem namesOf_has {f : Cli.Found} {us : List Unit} {n : Mitos.Name} (hg : f.groups[(namesOf us).name]? = some (namesOf us).alone) (hs : f.strangers.contains n = false)
    (hn : f.homesOf n = [] ∨ ∃ h ∈ f.homesOf n, ∃ u ∈ us, ∃ d ∈ u.decls, d.file = h) : f.inside (namesOf us).name n = true := by
  have hf : f.homesOf n = [] ∨ ∃ h ∈ f.homesOf n, h ∈ Told.once (us.flatMap fun u => u.name :: u.decls.map (·.file)) := hn.imp id fun ⟨h, hh, u, hu, d, hd, e⟩ =>
    ⟨h, hh, Told.mem_once.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hd, e⟩)⟩)⟩
  unfold Cli.Found.inside
  rw [hg]
  simpa [hs, namesOf, Cli.GroupLine.alone] using hf

/-- It has one reason, for all relations. -/
theorem cut_why {rels us n u h} (hm : Cli.Fact.hole u h ∈ cut rels us n) : h.why = s!"{Cli.Book.tooMany} (stopped after {n}), so only what was found until then is shown" := by
  simp only [cut, List.mem_cons, reduceCtorEq, false_or, List.mem_map, Told.hole, Cli.Fact.hole.injEq] at hm
  obtain ⟨_, _, _, rfl⟩ := hm; rfl

/-! And it is one that opens, so no answer with it says "none, unless …". -/
#guard (cut ["uses"] [] 7).all fun | .hole _ h => (Cli.Book.ofReason h.why).id == "too-large" && (Cli.Book.ofReason h.why).effect == .opens | _ => true

/-- info: 'Ir.namesOf_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms namesOf_has

end Ir
