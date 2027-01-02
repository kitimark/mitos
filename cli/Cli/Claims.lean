module

public import Cli.Proofs.Apart
public import Cli.Proofs.Assemble
public import Cli.Proofs.Cut
public import Cli.Proofs.Found
public import Cli.Proofs.Lead
public import Cli.Proofs.Routes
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
- which files no reader spoke about (`Wired.unread`), such as code for another system;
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
  /-- or that each HTTP operation can be missing, and what it did not read has no other link that matters. The answer says that names can be unknown. -/
  | failedHttp (what name : String) (rels : List String) (why : String) (h : f = .failHttp what name rels why)
      (ht : ∀ l, T name l → l.rel ∈ rels → (l.rel = "sends" ∨ l.rel = "serves") ∧ real httpOperations.1 l.dst = true)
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
  /-- `meets` is a word of this program: with HTTP it stands between two operations that somebody named, if one request can be both (`Meeting`), and nowhere else. What a reader
  could not name is a hole of its own `sends` or `serves`. That a server takes no request in another way than `Op.mayTake` says is trusted here. -/
  routes : G.config.http = true → ∀ u l, T u l → (u = byRoute → l.rel = meets ∧ Meeting (operations G.told) l) ∧
    (l.rel = meets → u = byRoute ∨ u = byHand ∨ ∃ f ∈ G.all, ∃ p ∈ f.parts, p.unit = u ∧ meets ∈ p.read)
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
  | failedHttp what name rels why h ht =>
    subst h
    simp only [Found.failHttp, List.mem_singleton] at hp
    subst hp
    intro l hl hr
    obtain ⟨hs, hd⟩ := ht l hl hr
    exact .inr ⟨{ rel := l.rel, dst := .group httpOperations.1, why := s!"the {what} {name} failed: {why}" },
      by rcases hs with h | h <;> simp [h], by simp [Hole.covers, Region.has, hd]⟩
  | nothing h => simp [h] at hp

/-- Then each part of the ledger is true. -/
theorem Honest.parts (h : Honest G real T has) : ∀ p ∈ G.assemble.graph.ledger.parts, p.True real (T p.unit) := by
  intro p hp
  have hp : p ∈ G.all.flatMap (·.parts) ++ G.filled ++ G.apart ++ G.vouched ++ G.mine ++ G.routed := hp
  simp only [List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · obtain ⟨q, hq, hk⟩ := Gathered.from_source hp
    refine hk.1 ▸ hk.part_true ?_
    obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_append.1 hf with hf | hf
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf; exact (h.read s hs).parts q hq
      · split at hf
        · cases List.mem_singleton.1 hf; cases hq
        · cases hf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf; exact (h.wrote x hx).parts q hq
  · exact h.filled p hp
  · exact h.apart p hp
  · exact h.vouched p hp
  · exact h.mine p hp
  · exact Gathered.routed_true h.routes p hp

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
followed only from the start (`code at the start`) is listed as itself (`shownState`). Backward, the walk begins at the parts of a generic name too, and they are not
listed (`Wired.withParts`, `isPart`). What a library got, and a function of a library (both `library`), is walked through and not listed: it is no code of the project. -/
theorem ask_complete (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    (out.answer.complete = true → ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → (shownState t).point ≠ library → (back = true → isPart start (shownState t) = false) →
      shownState t ∉ out.reached →
      ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has (G.assemble.config.begin (G.assemble.from_ back [start])) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.walk_sound (has := has) start back
  exact ⟨out, ho, fun hc => hs T (.inl hc) (fun p hp _ => h.wider p hp) (fun p hp _ => h.wider p hp) h.programs⟩

/-- **The two lists of `mitos ask`**: what the code comes to by itself, and what only a library leads to, if it runs what it was given. Together they are the list of `ask_complete`, no
name is in both, and a name is in the first if and only if a way of known links leads there without a step that only a library can take (`ofLibrary`). Of a function of a library that a row
knows it is known what it runs, so its steps are no such ones. So the second list is not less true than the first one. It only says what it rests on. -/
theorem ask_apart (G : Gathered) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    (∀ s, s ∈ out.reached ↔ s ∈ out.byItself ∨ s ∈ out.byLibrary) ∧ (∀ s ∈ out.byItself, s ∉ out.byLibrary) ∧
    ∀ s ∈ out.reached, shownState s = s → (s ∈ out.byItself ↔ ∃ t, shownState t = s ∧
      Reach (G.assemble.asks (G.assemble.from_ back [start]) [] back).query (fun l => l ∈ G.assemble.graph.ledger.links ∧ ofLibrary l = false)
        (G.assemble.asks (G.assemble.from_ back [start]) [] back).starts t) :=
  G.assemble.walk_apart start back

/-- **The first list of `mitos ask` lacks nothing that the code comes to by itself**, if no hole that the line "missing" has for it hides a link that nobody found. So with "missing: none for
what the code reaches by itself" nobody has to look on, whatever is open of what only a library leads to. It holds forward and for `--back`. -/
theorem ask_itself (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    ((∀ o ∈ out.alone.answer.holes, ∀ l, G.Code T l → ofLibrary l = false → o.covers G.assemble.graph.ledger.inGroup l = true → l ∈ G.assemble.graph.ledger.links) →
      ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → (shownState t).point ≠ library → (back = true → isPart start (shownState t) = false) →
      shownState t ∉ out.byItself →
      ∀ i, ¬ Runs (G.assemble.query back) (fun l => G.Code T l ∧ ofLibrary l = false) G.assemble.staying has (G.assemble.config.begin (G.assemble.from_ back [start])) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.walk_itself (has := has) start back
  exact ⟨out, ho, fun hc => hs T hc (fun p hp _ => h.wider p hp) (fun p hp _ => h.wider p hp) h.programs⟩

/-- What is true in the code, without each link to or from an operation of HTTP. -/
def Gathered.Calls (G : Gathered) (T : String → World) : World := fun l => ∃ u ∈ G.assemble.graph.ledger.units, T u l ∧ httpLink l = false

/-- Then each part without HTTP is true of these links, with the real groups and with those of the program. -/
theorem Gathered.still_true {g : Groups} (hg : ∀ k n, g k n = true → G.assemble.graph.ledger.inGroup k n = true)
    (ht : ∀ p ∈ G.assemble.graph.ledger.parts, p.True g (T p.unit)) : ∀ p ∈ G.assemble.butHttp.graph.ledger.parts, p.True g fun l => T p.unit l ∧ httpLink l = false := by
  have less {p : Part} {W : World} (hp : p.True g W) : p.True g fun l => W l ∧ httpLink l = false := fun l hl hr => hp l hl.1 hr
  unfold Gathered.assemble Wired.butHttp at *
  dsimp only at *
  split
  · next g' hg' =>
    obtain ⟨on, he⟩ := Option.dite_none_right_eq_some.1 hg'
    cases he
    dsimp only
    rw [ite_eq_left on, parts_butHttp on]
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact Gathered.but_true (fs := G.founds) hg (ht p hp)
  · exact fun p hp => less (ht p hp)

/-- The ledger without HTTP is the same one but for its links and holes. -/
theorem Gathered.still_same (G : Gathered) : (∃ g, G.assemble.butHttp = { G.assemble with graph := g }) ∧ G.assemble.butHttp.graph.ledger.units = G.assemble.graph.ledger.units ∧
    G.assemble.butHttp.graph.ledger.inGroup = G.assemble.graph.ledger.inGroup ∧ ∀ l ∈ G.assemble.butHttp.graph.ledger.links, l ∈ G.assemble.graph.ledger.links := by
  unfold Wired.butHttp
  split
  · next g hg =>
    refine ⟨⟨g, rfl⟩, ?_⟩
    unfold Gathered.assemble at *
    dsimp only at *
    obtain ⟨on, he⟩ := Option.dite_none_right_eq_some.1 hg
    cases he
    dsimp only
    rw [ite_eq_left on, parts_butHttp on]
    exact ⟨rfl, rfl, fun l hl => (mem_butHttp.1 hl).1⟩
  · exact ⟨⟨_, rfl⟩, rfl, rfl, fun _ h => h⟩

/-- **What an answer says without HTTP stays true, whatever is not known of a page or a route.** This is the first part of an answer to `mitos ask`: if it is `COMPLETE`, what it does
not list, nothing that runs comes to without a step over HTTP. It says the same as before HTTP was followed. -/
theorem ask_calls (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.butHttp.walk start back = pure out ∧
    (out.answer.complete = true → ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → (shownState t).point ≠ library → (back = true → isPart start (shownState t) = false) →
      shownState t ∉ out.reached →
      ∀ i, ¬ Runs (G.assemble.query back) (G.Calls T) G.assemble.staying has (G.assemble.config.begin (G.assemble.from_ back [start])) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.butHttp.walk_sound (has := has) start back
  obtain ⟨⟨g, e⟩, units, groups, -⟩ := G.still_same
  have still := G.still_true (fun _ _ h => h) h.wider
  rw [← groups] at still
  refine ⟨out, ho, fun hc => ?_⟩
  have := hs (fun u l => T u l ∧ httpLink l = false) (.inl hc) (fun p hp _ => still p hp) (fun p hp _ => still p hp) (by rw [e]; exact h.programs)
  rw [units, e] at this
  exact this

/-- **The same for `mitos ask A --to B`:** a `NO` without HTTP is one in the code, for each way without a step over HTTP. -/
theorem ask_no_calls (h : Honest G real T has) (asked goal : String) (A₀ B₀ : List State) (back : Bool) {fits : String → State → Bool} {A B : List State} (he : G.assemble.ends A₀ B₀ back = (A, B))
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ G.assemble.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ G.assemble.spots) :
    ∃ out : Led, G.assemble.butHttp.lead asked goal A₀ B₀ back = pure out ∧ ∀ g, out.result = .no g → ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t →
      ∀ s' ∈ G.assemble.config.begin [s], ∀ t' ∈ G.assemble.config.begin [t],
        ∀ i, ¬ Runs (G.assemble.query back) (G.Calls T) G.assemble.staying has [s'] i t' := by
  obtain ⟨⟨g, e⟩, units, groups, links⟩ := G.still_same
  have still := G.still_true (fun _ _ h => h) h.wider
  rw [← groups] at still
  have he' : G.assemble.butHttp.ends A₀ B₀ back = (A, B) := by rw [e]; exact he
  have spots : G.assemble.butHttp.spots = G.assemble.spots := by rw [e]
  have wires : G.assemble.butHttp.config.wires = G.assemble.config.wires := by rw [e]
  obtain ⟨r, hr⟩ := G.assemble.butHttp.decide_isSome asked goal A B back
  obtain ⟨out, ho, hg⟩ := Wired.lead_eq (A₀ := A₀) (B₀ := B₀) (by rw [he']; exact hr)
  refine ⟨out, ho, fun g' hn => ?_⟩
  cases (hg g').1 hn
  have := Wired.decide_no (has := has) (by rw [e]; exact h.programs) hr (by rw [spots, wires]; exact fun l hl => listed_assemble G l (links l hl)) (by rw [spots]; exact hA) (by rw [spots]; exact hB)
    (Ledger.accounted _ _ (fun u l => T u l ∧ httpLink l = false) fun p hp => still p (List.mem_filter.1 hp).1)
  rw [units, e] at this
  exact this

/-- **And for `mitos uses`.** A `COMPLETE` answer has each true use that is no operation of HTTP. That an operation of HTTP uses a function is said by `mitos ask`. -/
theorem uses_calls (h : Honest G real T has) {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : G.assemble.butHttp.directOf homes texts start back signature scope = some d) (hc : d.complete = true)
    {file : Name → Path} (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    {s t : State} {l : Link} (hr : G.assemble.butHttp.Counts homes start back signature (G.Calls T) s)
    (hl : G.Calls T l) (ht : Takes (G.assemble.butHttp.step homes start back) s t l) (hn : scope.Has (file t.name)) :
    Shown G.assemble.butHttp homes start back scope d s t l := by
  obtain ⟨-, units, groups, -⟩ := G.still_same
  have still := G.still_true h.wide h.parts
  unfold Gathered.Calls at hr hl
  rw [← units] at hr hl
  exact Wired.direct_all (W := fun u l => T u l ∧ httpLink l = false) hd hc (groups ▸ h.wide) hp hf still hr hl ht hn

/-- **Whoever leads to a part of a generic name is in the answer about that name.** `p` is a listed part, such as `It.At(of int)` for `It.At`. What leads to it when the code runs is
in the list of a `COMPLETE` answer to `mitos ask It.At --back`, or it is the name itself or another part of it. -/
theorem ask_parts (h : Honest G real T has) (start p : State) (hp : (p.point, p.name) ∈ G.assemble.spots) (hpart : isPart start p = true) :
    ∃ out : Walked, G.assemble.walk start true = pure out ∧ (out.answer.complete = true → ∀ i t, shownState (shownState t) = shownState t →
      Runs (G.assemble.query true) (G.Code T) G.assemble.staying has (G.assemble.config.begin [p]) i t →
      shownState t ∈ out.reached ∨ shownState t = start ∨ (shownState t).point = library ∨ isPart start (shownState t) = true) := by
  obtain ⟨out, ho, hs⟩ := ask_complete h start true
  refine ⟨out, ho, fun hc i t h1 hr => Classical.byContradiction fun hn => ?_⟩
  simp only [not_or, Bool.not_eq_true] at hn
  refine hs hc t h1 hn.2.1 hn.2.2.1 (fun _ => hn.2.2.2) hn.1 i (hr.mono fun s hs => ?_)
  exact Config.mem_begin.2 ⟨p, Wired.mem_withParts.2 (.inr ⟨hp, start, List.mem_cons_self, hpart⟩), hs⟩

/-- **"missing: none, unless …"** of `mitos ask`. What it does not list, nothing that runs comes to, if no hole that the walk met hides a link. The answer has a sentence for
each of these holes (`lacks_unless`). The sentences that belong to no hole are no part of it (see the top of this file). That the sentence in words is about the same links as the hole is for a person to judge. -/
theorem ask_unless (h : Honest G real T has) (start : State) (back : Bool) : ∃ out : Walked, G.assemble.walk start back = pure out ∧
    ((∀ o ∈ out.answer.holes, ∀ l, G.Code T l → o.covers G.assemble.graph.ledger.inGroup l = true → l ∈ G.assemble.graph.ledger.links) →
      ∀ t, shownState (shownState t) = shownState t → shownState t ≠ start → (shownState t).point ≠ library → (back = true → isPart start (shownState t) = false) → shownState t ∉ out.reached →
        ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has (G.assemble.config.begin (G.assemble.from_ back [start])) i t) := by
  obtain ⟨out, ho, hs⟩ := G.assemble.walk_sound (has := has) start back
  exact ⟨out, ho, fun hc => hs T (.inr hc) (fun p hp _ => h.wider p hp) (fun p hp _ => h.wider p hp) h.programs⟩

/-- What the command passes for a pattern: all that is found, without the thing at the other end if that is only one (`keep`). It is all that is listed of what is
meant, if no listed name is the pattern letter by letter. -/
theorem meant_find {w : Wired} {asked : String} {keep : State → Bool} (hs : asked.contains '*' = true) (hn : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2)
    (hp : ∀ x ∈ w.spots, onePoint x.1 = x.1) (s : State) :
    s ∈ (w.find asked).filter keep ↔ Meant (fun n s => w.fits n s && keep s) asked ((w.find asked).filter keep) s ∧ (s.point, s.name) ∈ w.spots := by
  simp only [List.mem_filter, Wired.mem_find hn, Meant, hs, ite_true, Bool.and_eq_true]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hp _ h2, h1, h3⟩, h2⟩, fun ⟨⟨_, h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- The same with the parts of what is found, for the end that is led to. `keep` is what the other end leaves of it. A part counts as meant if the name that it is a part of is. -/
theorem meant_whole {w : Wired} {asked : String} {keep keep' : State → Bool} (hs : asked.contains '*' = true) (hn : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2)
    (hp : ∀ x ∈ w.spots, onePoint x.1 = x.1) (s : State) :
    let A := (w.withParts ((w.find asked).filter keep)).filter keep'
    s ∈ A ↔ Meant (fun n s => (w.fits n s && keep s || w.spots.any fun x => w.fits n ⟨x.1, x.2⟩ && keep ⟨x.1, x.2⟩ && isPart ⟨x.1, x.2⟩ s) && keep' s) asked A s ∧
      (s.point, s.name) ∈ w.spots := by
  simp only [List.mem_filter, Wired.mem_withParts, Wired.mem_find hn, Meant, hs, ite_true, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨h | ⟨h1, g, ⟨⟨h2, h3⟩, h4⟩, h5⟩, hk⟩
    · exact ⟨⟨hp _ h.1.2, .inl ⟨h.1.1, h.2⟩, hk⟩, h.1.2⟩
    · exact ⟨⟨hp _ h1, .inr ⟨_, h3, ⟨h2, h4⟩, h5⟩, hk⟩, h1⟩
  · rintro ⟨⟨-, h | ⟨x, h3, ⟨h2, h4⟩, h5⟩, hk⟩, h1⟩
    · exact ⟨.inl ⟨⟨h.1, h1⟩, h.2⟩, hk⟩
    · exact ⟨.inr ⟨h1, _, ⟨⟨h2, h3⟩, h4⟩, h5⟩, hk⟩

/-- **`mitos ask A --to B`**. It always answers, and a `NO` is one in the code. `Meant` is each name that a pattern with `*` fits, also one that nobody listed, and
for a name without `*` what was found. `A` and `B` are the listed ones of these, where the end that is led to has the parts of a generic name too (`Wired.ends`, `Wired.mem_ends`).
`meant_find` and `meant_whole` show that for what the command passes. -/
theorem ask_no (h : Honest G real T has) (asked goal : String) (A₀ B₀ : List State) (back : Bool) {fits : String → State → Bool} {A B : List State} (he : G.assemble.ends A₀ B₀ back = (A, B))
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ G.assemble.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ G.assemble.spots) :
    ∃ out : Led, G.assemble.lead asked goal A₀ B₀ back = pure out ∧ ∀ g, out.result = .no g → ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t →
      ∀ s' ∈ G.assemble.config.begin [s], ∀ t' ∈ G.assemble.config.begin [t],
        ∀ i, ¬ Runs (G.assemble.query back) (G.Code T) G.assemble.staying has [s'] i t' := by
  obtain ⟨r, hr⟩ := G.assemble.decide_isSome asked goal A B back
  obtain ⟨out, ho, hg⟩ := Wired.lead_eq (A₀ := A₀) (B₀ := B₀) (by rw [he]; exact hr)
  refine ⟨out, ho, fun g hn => ?_⟩
  cases (hg g).1 hn
  exact Wired.decide_no h.programs hr (listed_assemble G) hA hB (Ledger.accounted _ _ T fun p hp => h.wider p (List.mem_filter.1 hp).1)

/-- **"No by the code itself"**: what `mitos ask A --to B` says without the steps that only a library can take (`Wired.butLibrary`). Such a `NO` is one in the code for each way without one. -/
theorem ask_no_itself (h : Honest G real T has) (asked goal : String) (A₀ B₀ : List State) (back : Bool) {fits : String → State → Bool} {A B : List State} (he : G.assemble.ends A₀ B₀ back = (A, B))
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ G.assemble.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ G.assemble.spots) :
    ∃ out : Led, G.assemble.butLibrary.lead asked goal A₀ B₀ back = pure out ∧ ∀ g, out.result = .no g → ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t →
      ∀ s' ∈ G.assemble.config.begin [s], ∀ t' ∈ G.assemble.config.begin [t],
        ∀ i, ¬ Runs (G.assemble.query back) (fun l => G.Code T l ∧ ofLibrary l = false) G.assemble.staying has [s'] i t' := by
  obtain ⟨r, hr⟩ := G.assemble.butLibrary.decide_isSome asked goal A B back
  obtain ⟨out, ho, hg⟩ := Wired.lead_eq (A₀ := A₀) (B₀ := B₀) (by rw [show G.assemble.butLibrary.ends A₀ B₀ back = (A, B) from he]; exact hr)
  refine ⟨out, ho, fun g hn => ?_⟩
  cases (hg g).1 hn
  have links : ∀ l ∈ G.assemble.butLibrary.graph.ledger.links, l ∈ G.assemble.graph.ledger.links := by
    intro l hl
    simp only [Wired.butLibrary, Ledger.links, List.mem_flatMap, List.mem_map] at hl ⊢
    obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := hl
    exact ⟨p, hp, (List.mem_filter.1 hl).1⟩
  have true_ := Ledger.accounted G.assemble.butLibrary.graph.ledger (G.assemble.config.wires.map (·.rel)).eraseDups (fun u l => T u l ∧ ofLibrary l = false) fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    intro l hl hr
    exact (h.wider k hk l hl.1 hr).imp (fun hm => List.mem_filter.2 ⟨hm, by simp [hl.2]⟩) id
  exact Wired.decide_no (w := G.assemble.butLibrary) (W := fun l => G.Code T l ∧ ofLibrary l = false) h.programs hr (fun l hl => listed_assemble G l (links l hl)) hA hB
    fun l ⟨⟨u, hu, ht⟩, hk⟩ hr => true_ l ⟨u, hu, ht, hk⟩ hr

/-- **Whoever leads to a part of a generic name leads to that name.** If `a` leads to `b` is a `NO`, then `a` leads to no listed part `p` of `b` either. -/
theorem ask_no_part (h : Honest G real T has) {asked goal : String} {a b p : State} (ha : asked.contains '*' = false) (hb : goal.contains '*' = false)
    (hla : onePoint a.point = a.point ∧ (a.point, a.name) ∈ G.assemble.spots) (hlb : onePoint b.point = b.point ∧ (b.point, b.name) ∈ G.assemble.spots)
    (hp : (p.point, p.name) ∈ G.assemble.spots) (hpart : isPart b p = true) (hne : a ≠ p) :
    ∃ out : Led, G.assemble.lead asked goal [a] [b] false = pure out ∧ ∀ g, out.result = .no g →
      ∀ s' ∈ G.assemble.config.begin [a], ∀ t' ∈ G.assemble.config.begin [p], ∀ i, ¬ Runs (G.assemble.query false) (G.Code T) G.assemble.staying has [s'] i t' := by
  have hA := (G.assemble.ends_one [] [b] a).1
  have hB (x : State) := (G.assemble.mem_ends [a] [b] x).1
  simp only [hA, List.mem_singleton, Wired.mem_withParts, exists_eq_left] at hB
  have point {x : State} (h : isPart b x = true) : x.point = b.point := by simp only [isPart, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  obtain ⟨out, ho, hn⟩ := ask_no h asked goal [a] [b] false (fits := fun _ _ => true) (A := (G.assemble.ends [a] [b] false).1) (B := (G.assemble.ends [a] [b] false).2) rfl
    (fun s => by simp only [hA, Meant, ha, Bool.false_eq_true, ite_false, List.mem_singleton]; grind)
    (fun s => by simp only [Meant, hb, Bool.false_eq_true, ite_false, hB]; grind)
  refine ⟨out, ho, fun g hg => hn g hg a p ?_ ?_ hne⟩
  · simp [Meant, ha, hA, hla.1]
  · simp only [Meant, hb, Bool.false_eq_true, ite_false, hB]
    exact ⟨by rw [point hpart]; exact hlb.1, .inr ⟨hp, hpart⟩, hne.symm⟩

/-- **`mitos uses A --in folder`** and **`ask A --direct`**. A `COMPLETE` answer has each true use from the folder, in one of the ways of `Shown`.
It is a use of the start, of what it can be when the code runs, or of what can be one of these (`Wired.Counts`). With `signature` it is a use of each thing in the
repository that has the same signature. What fits a type of a library is not followed (`Wired.same`). `file n` is the file that `n` is
really written in, and `homes.True` says that the readers told the truth about places. The scope is one or more folders and files, and the use is in one of them (`Scope.Has`). `texts` is what is in the files that nobody read.
It has no part in the theorem. -/
theorem uses_complete (h : Honest G real T has) {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : G.assemble.directOf homes texts start back signature scope = some d) (hc : d.complete = true)
    {file : Name → Path} (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    {s t : State} {l : Link} (hr : G.assemble.Counts homes start back signature (G.Code T) s)
    (hl : G.Code T l) (ht : Takes (G.assemble.step homes start back) s t l) (hn : scope.Has (file t.name)) :
    Shown G.assemble homes start back scope d s t l :=
  Wired.direct_all hd hc h.wide hp hf h.parts hr hl ht hn

/-- **"missing: can be" and "none, unless …"** of `mitos uses`. A true use that is not in the answer goes with a hole that the answer names: that one hides a true link
which nobody found. So if the sentences of all holes hold, no use is missing. A sentence without a hole is no part of it (see the top of this file). -/
theorem uses_behind (h : Honest G real T has) {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : G.assemble.directOf homes texts start back signature scope = some d)
    {file : Name → Path} (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    {s t : State} {l : Link} (hr : G.assemble.Counts homes start back signature (G.Code T) s)
    (hl : G.Code T l) (ht : Takes (G.assemble.step homes start back) s t l) (hn : scope.Has (file t.name)) :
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

/-- info: 'Cli.Wired.walk_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.walk_cut
/-- info: 'Cli.Wired.decide_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.decide_cut
/-- info: 'Cli.ask_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_itself
/-- info: 'Cli.ask_no_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_no_itself
/-- info: 'Cli.ask_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_apart
/-- info: 'Cli.ask_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_complete
/-- info: 'Cli.ask_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_calls
/-- info: 'Cli.ask_no_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_no_calls
/-- info: 'Cli.uses_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uses_calls
/-- info: 'Cli.ask_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_parts
/-- info: 'Cli.ask_no_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_no_part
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
