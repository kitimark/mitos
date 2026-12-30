module

public import Cli.Proofs.Apart
public import Cli.Proofs.Assemble
public import Cli.Proofs.Found
public import Cli.Proofs.Lead
public import Cli.Proofs.Uses
public import Cli.Proofs.Walk
import all Cli.Found.Basic
import all Cli.Assemble
import all Cli.Names
import all Cli.Proofs.Assemble
import all Cli.Proofs.Lead

public section

/-!
# What an answer of `mitos` means, from the lines of the readers to what is printed

This file is for a person who reviews what is claimed. It has what is trusted (`Honest`) and one theorem for each command, about the functions that the
command runs. To read it you need `Mitos/Ledger.lean` (`Part.True`), `Mitos/Walk.lean` (`Reach`) and `Tells` in `Cli/Proofs/Found.lean`. Lean checks the rest.

Not here:

- that the files are read as they are on the disk (`readAll`), and that `mitos.toml` and a text in JSON are parsed right;
- code in a unit that no source names. A reader that prints nothing counts as one that found nothing to read;
- the two sentences "the code hands it on as data" and "Lean takes it by itself" (`Book.data`, `Book.noTrace`). They are about links that no reader looks for, and
  not about a hole. So `T` below has to be without these links, or `Honest.read` is false. What is proved then speaks of all other links, also in an answer
  with such a sentence. `lacks_also` says only that the answer has the sentence;
- which files no reader spoke about (`Wired.unread`), such as the tests of Go;
- how an answer is written as text, and what `ask --in` leaves out of the list;
- `mitos rules` and `mitos checks`.
-/

namespace Cli
open Mitos

/-! ### What is trusted -/

/-- A source told the truth. `real` is who is really in each group, and `T u` what is true in the unit `u`. -/
inductive Truly (real : Groups) (T : String → World) (f : Found) : Prop where
  /-- Its lines do. -/
  | lines (fs : List Fact) (h : Found.ofFacts fs = .ok f) (ht : ∀ u, Tells fs real u (T u))
  /-- Or it failed, and then it says that everything can be missing, -/
  | failed (what name : String) (rels : List String) (why : String) (h : f = .fail what name rels why)
  /-- or that it has nothing to say. -/
  | nothing (h : f.parts = [])

/-- **What every answer rests on.** The first two are about the sources that an answer names. The others are what the program takes for granted. `uses_complete`
also rests on `Homes.True`, what the readers say of places. -/
structure Honest {ι : Type} (G : Gathered) (real : Groups) (T : String → World) (has : ι → Name → Prop) : Prop where
  read : ∀ s ∈ G.read, Truly real T s.found
  wrote : ∀ x ∈ G.wrote, Truly real T x.2
  /-- An extension reads the whole repository: a relation that it read has no link in a unit where neither it nor a reader reports one. -/
  filled : ∀ p ∈ G.filled, p.True real (T p.unit)
  /-- What one reader read has no links that only a reader of another language can report. -/
  apart : ∀ p ∈ G.apart, p.True real (T p.unit)
  /-- A relation that `mitos.toml` calls `complete` has no link that nobody reported, -/
  vouched : ∀ p ∈ G.vouched, p.True real (T p.unit)
  /-- and the links of the file are all that a person has to say. -/
  mine : ∀ p ∈ G.mine, p.True real (T p.unit)
  /-- No program has names together of which a reader says that none has. `has i` is what is really in program `i`. -/
  programs : G.assemble.Apart has
  /-- A name that is really in a group passes for one: the groups of the program are never too small. -/
  wide : ∀ g n, real g n = true → G.assemble.graph.ledger.inGroup g n = true

/-- What is true in the code, in all units that a source names. -/
def Gathered.Code (G : Gathered) (T : String → World) : World := fun l => ∃ u ∈ G.assemble.graph.ledger.units, T u l

/-! ### What is proved -/

variable {ι : Type} {G : Gathered} {real : Groups} {T : String → World} {has : ι → Name → Prop}

theorem Truly.parts {f : Found} (h : Truly real T f) : ∀ p ∈ f.parts, p.True real (T p.unit) := by
  intro p hp
  cases h with
  | lines fs h ht => exact Found.part_true h hp (ht _)
  | failed what name rels why h =>
    subst h
    simp only [Found.fail, List.mem_singleton] at hp
    subst hp
    exact fun l _ hr => .inr ⟨_, List.mem_map.2 ⟨l.rel, hr, rfl⟩, by simp [Hole.covers, Region.has]⟩
  | nothing h => simp [h] at hp

/-- Then each part of the ledger is true. -/
theorem Honest.parts (h : Honest G real T has) : ∀ p ∈ G.assemble.graph.ledger.parts, p.True real (T p.unit) := by
  intro p hp
  have hp : p ∈ G.all.flatMap (·.parts) ++ G.filled ++ G.apart ++ G.vouched ++ G.mine := hp
  simp only [List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · obtain ⟨q, hq, hk⟩ := Gathered.from_source hp
    refine hk.1 ▸ hk.part_true ?_
    obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf; exact (h.read s hs).parts q hq
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf; exact (h.wrote x hx).parts q hq
  · exact h.filled p hp
  · exact h.apart p hp
  · exact h.vouched p hp
  · exact h.mine p hp

/-- The same for the groups of the program. -/
theorem Honest.wider (h : Honest G real T has) : ∀ p ∈ G.assemble.graph.ledger.parts, p.True G.assemble.graph.ledger.inGroup (T p.unit) := by
  intro p hp l hl hr
  have has (r : Region) (n : Name) : r.has real n = true → r.has G.assemble.graph.ledger.inGroup n = true := by
    cases r <;> simp +contextual [Region.has, h.wide]
  refine (h.parts p hp l hl hr).imp id fun ⟨o, ho, hc⟩ => ⟨o, ho, ?_⟩
  simp only [Hole.covers, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc.1.1, has _ _ hc.1.2⟩, has _ _ hc.2⟩

/-- **`mitos ask A`** and **`--back`**. It always answers, and what a `COMPLETE` answer does not list, nothing that runs comes to: it stays in one program until a
link such as a call of gRPC leaves it (`Mitos.Runs`). If no reader says anything of programs, this is each way through the code (`Reach.runs`). A thing that is
followed only from the start (`code at the start`) is listed as itself (`shownState`). -/
theorem ask_complete (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    (out.answer.complete = true → ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → shownState t ∉ out.reached →
      ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has (G.assemble.config.begin [start]) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.walk_sound (has := has) start back
  exact ⟨out, ho, fun hc => hs T (.inl hc) (fun p hp _ => h.wider p hp) (fun p hp _ => h.wider p hp) h.programs⟩

/-- **"missing: none, unless …"** of `mitos ask`. What it does not list, nothing that runs comes to, if no hole that the walk met hides a link. The answer has a sentence for
each of these holes (`lacks_unless`). The sentences that belong to no hole are no part of it (see the top of this file). That the sentence in words is about the same links as the hole is for a person to judge. -/
theorem ask_unless (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    ((∀ o ∈ out.answer.holes, ∀ l, G.Code T l → o.covers G.assemble.graph.ledger.inGroup l = true → l ∈ G.assemble.graph.ledger.links) →
      ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → shownState t ∉ out.reached →
        ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has (G.assemble.config.begin [start]) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.walk_sound (has := has) start back
  exact ⟨out, ho, fun hc => hs T (.inr hc) (fun p hp _ => h.wider p hp) (fun p hp _ => h.wider p hp) h.programs⟩

/-- What the command passes for a pattern: all that is found, without the thing at the other end if that is only one (`keep`). It is all that is listed of what is
meant, if no listed name is the pattern letter by letter. -/
theorem meant_find {w : Wired} {asked : String} {keep : State → Bool} (hs : asked.contains '*' = true) (hn : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2)
    (hp : ∀ x ∈ w.spots, onePoint x.1 = x.1) (s : State) :
    s ∈ (w.find asked).filter keep ↔ Meant (fun n s => w.fits n s && keep s) asked ((w.find asked).filter keep) s ∧ (s.point, s.name) ∈ w.spots := by
  simp only [List.mem_filter, Wired.mem_find hn, Meant, hs, ite_true, Bool.and_eq_true]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hp _ h2, h1, h3⟩, h2⟩, fun ⟨⟨_, h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **`mitos ask A --to B`**. It always answers, and a `NO` is one in the code. `Meant` is each name that a pattern with `*` fits, also one that nobody listed, and
for a name without `*` what was found. `A` and `B` are the listed ones of these. `meant_find` shows that for what the command passes. -/
theorem ask_no (h : Honest G real T has) (asked goal : String) (A B : List State) (back : Bool) {fits : String → State → Bool}
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ G.assemble.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ G.assemble.spots) :
    ∃ out : Led, G.assemble.lead asked goal A B back = pure out ∧ ∀ g, out.result = .no g → ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t →
      ∀ s' ∈ G.assemble.config.begin [s], ∀ t' ∈ G.assemble.config.begin [t],
        ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has [s'] i t' := by
  obtain ⟨r, hr⟩ := G.assemble.decide_isSome asked goal A B back
  obtain ⟨out, ho, hg⟩ := Wired.lead_eq hr
  refine ⟨out, ho, fun g hn => ?_⟩
  cases (hg g).1 hn
  exact Wired.decide_no h.programs hr (listed_assemble G) hA hB (Ledger.accounted _ _ T fun p hp => h.wider p (List.mem_filter.1 hp).1)

/-- **`mitos uses A --in folder`** and **`ask A --direct`**. A `COMPLETE` answer has each true use from the folder, in one of the ways of `Shown`.
It is a use of the start, of what it can be when the code runs, or of what can be one of these (`Wired.Counts`). With `signature` it is a use of each thing in the
repository that has the same signature. What fits a type of a library is not followed (`Wired.same`). `file n` is the file that `n` is
really written in, and `homes.True` says that the readers told the truth about places. The scope is a folder, or one file. `texts` is what is in the files that nobody read.
It has no part in the theorem. -/
theorem uses_complete (h : Honest G real T has) {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : G.assemble.directOf homes texts start back signature scope = some d) (hc : d.complete = true)
    {file : Name → Path} (hp : homes.True file real) (hf : ∀ n, scope.isFile = false → scope.path ≠ file n)
    {s t : State} {l : Link} (hr : G.assemble.Counts homes start back signature (G.Code T) s)
    (hl : G.Code T l) (ht : Takes (G.assemble.step homes start back) s t l) (hn : scope.path <+: file t.name) :
    Shown G.assemble homes start back scope d s t l :=
  Wired.direct_all hd hc h.wide hp hf h.parts hr hl ht hn

/-- **"missing: can be" and "none, unless …"** of `mitos uses`. A true use that is not in the answer goes with a hole that the answer names: that one hides a true link
which nobody found. So if the sentences of all holes hold, no use is missing. A sentence without a hole is no part of it (see the top of this file). -/
theorem uses_behind (h : Honest G real T has) {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : G.assemble.directOf homes texts start back signature scope = some d)
    {file : Name → Path} (hp : homes.True file real) (hf : ∀ n, scope.isFile = false → scope.path ≠ file n)
    {s t : State} {l : Link} (hr : G.assemble.Counts homes start back signature (G.Code T) s)
    (hl : G.Code T l) (ht : Takes (G.assemble.step homes start back) s t l) (hn : scope.path <+: file t.name) :
    Shown G.assemble homes start back scope d s t l ∨ ∃ o ∈ d.holes, ∃ x, G.Code T x ∧ x ∉ G.assemble.graph.ledger.links ∧
      o.covers G.assemble.graph.ledger.inGroup x = true :=
  Wired.direct_or hd h.wide hp hf h.parts hr hl ht hn

/-- **Nothing goes without a word.** Each row of the answer for the signature is a row of the answer to "who uses it", or it is one of those that this one
counts. And it counts no other. -/
theorem uses_apart {w : Wired} {homes : Homes} {texts texts' : List (String × Option String)} {start : State} {back : Bool} {scope : Scope} {d all : Direct}
    (hd : w.directOf homes texts start back false scope = some d) (ha : w.directOf homes texts' start back true scope = some all) (k : State × String) :
    (∃ h ∈ all.hops ++ all.anywhere, h.key = k) → (∃ h ∈ d.hops ++ d.anywhere, h.key = k) ∨ ∃ h ∈ d.siblings, h.key = k :=
  (Wired.apart_all hd ha k).1

/-- **What a source left out opens an answer.** If the reader of a unit can report a relation and does not say that it read it there, and nobody else speaks for it, it is a
hole at every name. What the reader cannot report at all is no hole: see `Honest.apart` and `Honest.filled`. -/
theorem left_out_opens {u r : String} (h : G.LeftOut u r) (hu : u ∈ G.assemble.graph.ledger.units) :
    ∃ o ∈ G.assemble.graph.ledger.holes G.rels, o.rel = r ∧ o.src = .any ∧ o.dst = .any :=
  Gathered.left_out h hu

/-- info: 'Cli.ask_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_complete
/-- info: 'Cli.ask_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_no
/-- info: 'Cli.uses_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uses_complete
/-- info: 'Cli.ask_unless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_unless
/-- info: 'Cli.uses_behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uses_behind
/-- info: 'Cli.uses_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uses_apart
/-- info: 'Cli.left_out_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms left_out_opens

end Cli
