module

public import Ir.FactsFound
public import Ir.Carry
import all Ir.Carry
public import Cli.Proofs.Walk
public import Cli.Proofs.Assemble
public import Cli.Proofs.Found
import all Cli.Found.Basic
import all Cli.Found.Line
import all Cli.Found
import all Cli.Assemble
import all Cli.Start
import all Cli.Names
import all Cli.Walked
import all Cli.Ask
import all Cli.Proofs.Names
import all Cli.Proofs.Assemble
import all Cli.Proofs.Walk
import all Cli.Proofs.Programs

public section

/-!
# From the units of the readers to what `mitos ask` lists

`Ir/FactsFound.lean` goes from the units to links and holes, and `Cli/Claims.lean` from links and holes to an answer. `whole` joins them: **if a run leads from `a` to `b`, then `ask`
about `a` lists `b`, or it names a hole.** `whole_back` says the same of `--back`.

What it assumes:

- `Step`: each step of a run is one that the units and the rules allow. So the readers told the truth and the rules are right.
- `Left`: what `Ir/Run.lean` leaves out of the facts on purpose. What an interceptor of gRPC calls is only for a question that starts there, and some holes are about texts
  (`Rows.textAsks`). A run with such a step is none of these. A link to a word that leads nowhere is left out too, and the theorem says so of it.
- `Carried`: all else that `P.facts` has is still there in the ledger. `carried` proves it from what the functions of `Ir/Carry.lean` do.
- A way through a parameter (`Program.through`) is only the first step. Later ones are the work of `Ir/Handed.lean`, which has tests and no proof.
- `has`: what runs in one program, as in `Cli.Honest.programs`. A value that goes from Go to TypeScript in one process is no `Step`.

`solved` and `readOne` are programs with IO. That they call these functions one after the other, and only add facts besides, is to be read there. And that a kept file has the facts of
these units is no part of it (`Cli/Units.lean`).

The first try to prove `Carried` found a wrong `missing: none`: with Go and TypeScript in one repository both had a group of names with the same title, so each hole that led to the group
hid nothing. Now each language has its own groups (`Carry.own`).
-/

namespace Ir.Whole
open Mitos Cli Std Program Told
open Carry (followed ours isRelay Kept Says kindRel dropped relayed Leaf)

/-! ### The walk -/

/-- **What a run comes to over known links is listed, and each hole that it stands at is named.** -/
theorem knows {ι : Type} {has : ι → Mitos.Name → Prop} (w : Wired) (start : State) (back : Bool) : ∃ out : Walked, w.walk start back = pure out ∧
    (w.Apart has → ∀ i s, Runs (w.query back) (· ∈ w.graph.ledger.links) w.staying has (w.config.begin (w.from_ back [start])) i s →
      (shownState (shownState s) = shownState s → shownState s ≠ start → (shownState s).point ≠ library → (back = true → isPart start (shownState s) = false) → shownState s ∈ out.reached) ∧
      ∀ p ∈ w.graph.ledger.parts, ∀ h ∈ p.holes, ∀ x ∈ (w.query back).wires, x.source = s.point → x.rel = h.rel → (h.side x.given).has w.graph.ledger.inGroup s.name = true →
        h.why ∈ out.doubts) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.asks (w.from_ back [start]) [] back).query (w.asks (w.from_ back [start]) [] back).starts)
  unfold Wired.walk
  dsimp only
  rw [ha]
  refine ⟨_, rfl, fun hap i s hr => ?_⟩
  -- The walk is at the thing itself, or at its point with the mark of the program, and that one has the same wires.
  obtain ⟨y, hy, hm, same⟩ : ∃ y, OrTagged y s ∧ y ∈ a.states ∧ ∀ x ∈ (w.query back).wires, x.source = s.point →
      ∃ z ∈ (w.asks (w.from_ back [start]) [] back).query.wires, z.source = y.point ∧ z.rel = x.rel ∧ z.given = x.given := by
    obtain ⟨-, -, x, hx, -, -, y, hy, hxy, -⟩ := w.asks_reach hap (B := []) (many := false) (fun _ h => h) hr
    have hm := a.mem_states_iff.2 (.of_mem hx hxy)
    rcases w.asks_cases (w.from_ back [start]) [] back false with he | ⟨c, -, -, he⟩
    · exact ⟨s, .inl rfl, a.mem_states_iff.2 (by rw [he]; exact hr.plain), fun x hx hs => ⟨x, by rw [he]; exact hx, hs, rfl, rfl⟩⟩
    · refine ⟨y, hy, hm, fun x hx hs => ?_⟩
      rw [he]
      rcases hy with rfl | ⟨-, rfl⟩
      · exact ⟨x, List.mem_append_left _ hx, hs, rfl, rfl⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), by simp [Scope.near, State.tagged, hs], rfl, rfl⟩
  constructor
  · intro h1 hne hlib hpart
    have near {s : State} (h : s ∈ a.states) : s ∈ a.nearest.map (·.1) := by
      simp only [Answer.states, List.mem_map] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Answer.nearest, List.mem_map, List.mem_mergeSort]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := a.mem_states.1 hm
    obtain ⟨t, k', hs, he, hv⟩ := exists_shown a.marks (by rw [hy.shown]; exact h1) hk
    obtain ⟨⟨_, d⟩, hd, rfl⟩ := List.mem_map.1 (near (a.mem_states.2 ⟨k', hs⟩))
    simp only [Walked.reached, Answer.seen, List.mem_filter, Bool.and_true]
    refine ⟨List.mem_map.2 ⟨(shownState s, d), List.mem_filterMap.2 ⟨_, hd, ?_⟩, rfl⟩, by cases back <;> simp_all⟩
    exact (ite_eq_left hv).trans (congrArg (fun x => some (x, d)) (he.trans hy.shown))
  · intro p hp h hh x hx hs hr hc
    obtain ⟨z, hz, hzs, hzr, hzg⟩ := same x hx hs
    have hn : y.name = s.name := by rcases hy with rfl | ⟨-, rfl⟩ <;> rfl
    refine mem_unique.2 (List.mem_map.2 ⟨h, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hh⟩), List.any_eq_true.2 ⟨z, hz, ?_⟩⟩, rfl⟩)
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
    exact ⟨hzr.trans hr, y, hm, hzs, by rw [hzg, hn]; exact hc⟩

/-! ### The steps of a run -/

/-- What is left out of the facts on purpose: links from one function to another one, and holes by their reason. -/
structure Left where
  relay : String → String → Bool := fun _ _ => false
  quiet : String → Bool := fun _ => false
  /-- Words of a row. No question is about one. -/
  word : String → Bool := fun _ => false

/-- **What one step of a run can be**, from `a` to `b`, by the texts of the units. This is what is trusted: a step that is none of these is an error of a reader or of a rule. -/
inductive Step (P : Program) (L : Left) (a : String) : String → Prop
  /-- The rules allow it, and it is no way through a parameter. -/
  | goes {b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → b ≠ dark → P.through a b w = false → L.relay (P.name a) (P.name b) = false → Step P L a b
  /-- It goes to something that is not known. Where only few functions can be there, it is one of these. Else it can be anything. -/
  | dark {b w r} : Only.Only P.rules (.of P.units) P.units (.goes a dark w) → r ∈ ends (sites P.units) a w → L.quiet (P.says a w) = false →
      (∀ fs, nearOf P.near r = some fs → ∃ f ∈ fs, P.name f = P.name b ∧ L.relay (P.name a) (P.name b) = false) → Step P L a b
  /-- It is where a reader has a gap. Then it can be anything. -/
  | gap {b u g F} : u ∈ P.units → g ∈ u.gaps → F ∈ u.fns → F.name.text = a → isBox a = false →
      (g.src.isSet = false ∧ (g.src.text = "" ∨ g.src = F.name) ∨ ∃ s ns, g.src = .ofSet s ∧ (s, ns) ∈ u.sets ∧ F.name ∈ ns) →
      L.quiet (if g.at' = "" then g.why else s!"{g.at'} {g.why}") = false → Step P L a b

/-- A run in a program with the names `has`. Only its first step can go through a parameter. -/
inductive Run (P : Program) (L : Left) (has : Mitos.Name → Prop) (a : String) : String → Prop
  | here : Run P L has a a
  | first {b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → P.through a b w = true → isBox a = false → has (P.name b) → Run P L has a b
  | step {b c} : Run P L has a b → Step P L b c → has (P.name c) → Run P L has a c

/-! ### From the facts to the ledger -/

variable {P : Program} {L : Left} {G : Gathered} {kind : Mitos.Name → String}

/-- A hole of the ledger opens each walk that is at `n`. -/
def Opens (G : Gathered) (kind : Mitos.Name → String) (n : Mitos.Name) : Prop :=
  ∃ p ∈ G.assemble.graph.ledger.parts, ∃ h ∈ p.holes, h.src.has G.assemble.graph.ledger.inGroup n = true ∧ ∃ x ∈ G.config.wires, x.source = kind n ∧ x.rel = h.rel ∧ x.back = false

/-- A link of the ledger leads from `m`, at this point, to `n`. -/
def Leads (G : Gathered) (kind : Mitos.Name → String) (point : String) (m n : Mitos.Name) : Prop :=
  ∃ l ∈ G.assemble.graph.ledger.links, l.src = m ∧ l.dst = n ∧ ⟨point, l.rel, false, kind n⟩ ∈ G.config.wires

/-- A word that leads nowhere. No walk shows it. -/
def Ends (P : Program) (L : Left) (kind : Mitos.Name → String) (n : Mitos.Name) : Prop := kind n ≠ library ∧ Leaf L.relay P.facts n

/-- **What the facts of the program have is still there in the ledger**, under any relation that the question follows, but for what is left out. `kind n` is the kind of thing of a name. -/
structure Carried (P : Program) (L : Left) (G : Gathered) (kind : Mitos.Name → String) : Prop where
  link : ∀ u l, .link u l ∈ P.facts → l.rel ∈ followed → l.rel = "keeps" ∨ L.relay l.src l.dst = false → Leads G kind (kind l.src) l.src l.dst ∨ Ends P L kind l.dst
  /-- What is only for a question that starts there. -/
  first : ∀ u l, .link u l ∈ P.facts → l.rel = "takes" → L.word l.src = false → Leads G kind (kind l.src ++ mark) l.src l.dst ∨ Ends P L kind l.dst
  hole : ∀ u h t, .hole u h ∈ P.facts → L.quiet h.why = false → h.rel = (if isBox t then "runs it" else "uses") → Covers P.facts h.src (P.name t) → Opens G kind (P.name t)

/-! ### If nothing is changed on the way, nothing is lost -/

theorem not_takes {r : String} (h : r ∈ followed) : r ≠ "takes" := by rintro rfl; simp [followed] at h

/-- One line of `groupsOf`. -/
def add (m : HashMap String Group) (f : Cli.Fact) : Except String (HashMap String Group) := match f with
  | .group g => do
    if m.contains g.name then throw s!"the group {g.name} is described twice"
    let of ← match g.of with
      | some o => match m[o]? with | some o => pure o | none => throw s!"the group {g.name} is made of {o}, which is not described before it"
      | none => pure {}
    return m.insert g.name { g.alone with under := g.alone.under ++ of.under, files := g.alone.files.or of.files, own := g.own || of.own }
  | _ => pure m

theorem add_keeps {m r : HashMap String Group} {f} (h : add m f = .ok r) {k : String} {v} (hv : m[k]? = some v) : r[k]? = some v := by
  unfold add at h
  split at h
  · next g =>
    by_cases c : m.contains g.name = true
    · simp [c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · have n : g.name ≠ k := by rintro rfl; exact c (by rw [HashMap.contains_eq_isSome_getElem?, hv]; rfl)
      have at' {w} : (m.insert g.name w)[k]? = some v := by simpa [HashMap.getElem?_insert, n] using hv
      simp only [c, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first | (cases h; exact at') | (cases h; done) | skip
      all_goals rename_i e; split at e <;> cases e <;> cases h <;> exact at'
  · cases h; exact hv

theorem add_all : ∀ {fs : List Cli.Fact} {m r : HashMap String Group}, fs.foldlM (init := m) add = .ok r → ∀ {k : String} {v}, m[k]? = some v → r[k]? = some v
  | [], _, _, h, _, _, hv => by cases h; exact hv
  | x :: xs, m, r, h, k, v, hv => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next e => exact add_all h (add_keeps e hv)

theorem add_has {g : GroupLine} (o : g.of = none) : ∀ {fs : List Cli.Fact} {m r : HashMap String Group}, fs.foldlM (init := m) add = .ok r → .group g ∈ fs →
    r[g.name]? = some { g.alone with under := g.alone.under ++ [], files := g.alone.files.or none, own := g.own || false }
  | x :: xs, m, r, h, hg => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next m' e =>
      rcases List.mem_cons.1 hg with rfl | hg
      · refine add_all h ?_
        by_cases c : m.contains g.name = true
        · simp [add, c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
        · simp only [add, c, o, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure] at e
          cases e
          simp
      · exact add_has o h hg

/-- A group that a line gives with its names has each of them, and one without any word has all, but for names of somebody else. -/
theorem group_has {fs : List Cli.Fact} {f : Found} (ok : Found.ofFacts fs = .ok f) {st : HashSet String} {g o n} (mine : st.contains n = false)
    (h : (∃ ns, .group { name := g, names := some ns, own := o } ∈ fs ∧ n ∈ ns) ∨ .group { name := g, own := o } ∈ fs) : ({ f with strangers := st } : Found).inside g n = true := by
  simp only [Found.ofFacts, bind, Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next m hm =>
  split at ok
  · cases ok
  cases ok
  have hm : fs.foldlM (init := ∅) add = .ok m := hm
  rcases h with ⟨ns, hg, hn⟩ | hg
  · have hv := add_has rfl hm hg
    simp only [Found.inside, hv, GroupLine.alone, mine]
    generalize Found.homesOf _ n = hs
    cases hs <;> simp [hn]
  · have hv := add_has rfl hm hg
    simp only [Found.inside, hv, GroupLine.alone, mine]
    generalize Found.homesOf _ n = hs
    cases hs <;> simp

/-- The relation of a link, and the one of a hole at a name, if Lean is there (`Carry.kinds`). -/
def linkRel (lean : Option (String → Bool)) (r a b : String) : String := match lean with | none => r | some f => kindRel r (f a) (f b) (b.startsWith Cli.libraryHead)
def holeRel (lean : Option (String → Bool)) (r n : String) : String := match lean with | none => r | some f => if r = "uses" ∧ f n = true then "runs" else r

/-- What `Cli/Reader.lean` makes of the facts of `solved`. -/
def read (who : String) (lean : Option (String → Bool)) (B : List Cli.Fact) : List Cli.Fact := Carry.own who (match lean with | none => B | some f => Carry.kinds f B)

theorem read_link {who lean B u l} (h : .link u l ∈ B) : .link u { l with rel := linkRel lean l.rel l.src l.dst } ∈ read who lean B := by
  refine List.mem_map.2 ⟨.link u { l with rel := linkRel lean l.rel l.src l.dst }, ?_, rfl⟩
  cases lean with
  | none => exact h
  | some f => exact List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩

theorem read_group {who lean B g} (h : .group g ∈ B) : .group { g with name := Carry.owned who g.name, of := g.of.map (Carry.owned who) } ∈ read who lean B := by
  refine List.mem_map.2 ⟨.group g, ?_, rfl⟩
  cases lean with
  | none => exact h
  | some f => exact List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩

/-- The hole is still there for each name that it is at. -/
theorem read_hole {who lean B u h n} (hh : .hole u h ∈ B) (r : h.rel = "uses" ∨ h.rel = "runs it") (at' : ∀ m, h.src = .name m → m = n) :
    ∃ h' : Hole, .hole u h' ∈ read who lean B ∧ h'.rel = holeRel lean h.rel n ∧ h'.src = Carry.ownedRegion who h.src := by
  suffices ∃ h' : Hole, .hole u h' ∈ (match lean with | none => B | some f => Carry.kinds f B) ∧ h'.rel = holeRel lean h.rel n ∧ h'.src = h.src by
    obtain ⟨h', m, e, s⟩ := this
    exact ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, e, by rw [s]⟩
  cases lean with
  | none => exact ⟨h, hh, rfl, rfl⟩
  | some f =>
    have mem {x} (hx : x ∈ Carry.kinds f [.hole u h]) : x ∈ Carry.kinds f B := by
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      exact List.mem_flatMap.2 ⟨y, List.mem_singleton.1 hy ▸ hh, hx⟩
    rcases r with r | r
    · by_cases c : f n = true
      · refine ⟨{ h with rel := "runs" }, mem ?_, by simp [holeRel, r, c], rfl⟩
        cases s : h.src with
        | name m => cases at' m s; simp [Carry.kinds, r, s, c]
        | _ => simp [Carry.kinds, r, s]
      · refine ⟨{ h with rel := "uses" }, mem ?_, by simp [holeRel, r, c], rfl⟩
        cases s : h.src with
        | name m =>
          cases at' m s
          obtain ⟨_, _, _, _⟩ := h
          simp_all [Carry.kinds]
        | _ => simp [Carry.kinds, r, s]
    · exact ⟨h, mem (by simp [Carry.kinds, r]), by simp [holeRel, r], rfl⟩

/-- **Nothing is lost between `P.facts` and the ledger**, but for what `Left` says. `B` is what `solved` gives: `Ir/Carry.lean` has `Kept` for each change after the first two. `read` is
what `Cli/Reader.lean` makes of it. The rest is about the wiring, and about names that two readers have. -/
theorem carried {s : Said} {f : Found} {st words quiet : HashSet String} {relays : HashMap String (List String)} {pre B fs : List Cli.Fact} {who : String} {lean : Option (String → Bool)}
    (run : s ∈ G.read) (found : s.found = { f with strangers := st }) (ok : Found.ofFacts fs = .ok f)
    (kept : Kept (dropped words quiet (pre ++ relayed relays P.facts)) B) (all : ∀ x ∈ read who lean B, x ∈ fs)
    (any : .group { name := ours, own := true } ∈ B ∨ ∀ u h, .hole u h ∈ B → h.src ≠ .group ours)
    /- No other source describes a group of this one, and none has a name of it alone. -/
    (apart : ∀ f' ∈ G.founds, f' = s.found ∨ ∀ g, f'.groups[Carry.owned who g]? = none) (mine : ∀ t, st.contains (P.name t) = false)
    (code : ∀ n ∈ words, kind n ≠ library)
    (wired : ∀ u l, .link u l ∈ P.facts → (l.rel ∈ followed → ⟨kind l.src, linkRel lean l.rel l.src l.dst, false, kind l.dst⟩ ∈ G.config.wires) ∧
      (l.rel = "takes" → ⟨kind l.src ++ mark, linkRel lean l.rel l.src l.dst, false, kind l.dst⟩ ∈ G.config.wires))
    (kinds : ∀ t, ∃ x ∈ G.config.wires, x.source = kind (P.name t) ∧ x.rel = holeRel lean (if isBox t then "runs it" else "uses") (P.name t) ∧ x.back = false) :
    Carried P { relay := isRelay relays, quiet := quiet.contains, word := words.contains } G kind := by
  let L : Left := { relay := isRelay relays, quiet := quiet.contains, word := words.contains }
  have mem : s.found ∈ G.founds := List.mem_append_left _ (List.mem_map.2 ⟨s, run, rfl⟩)
  have part {p} (hp : p ∈ f.parts) : ∃ p' ∈ G.assemble.graph.ledger.parts, Gathered.Keeps p p' := by
    obtain ⟨p', -, h, k⟩ := Gathered.kept_part (G := G) (p := p) (List.mem_flatMap.2 ⟨s.found, List.mem_append_left _ mem, by rw [found]; exact hp⟩)
    exact ⟨p', h, k⟩
  have says := Carry.first_kept (words := words) (quiet := quiet) (relays := relays) (pre := pre) (A := P.facts)
  have links {u} {l : Link} (h : .link u l ∈ P.facts) (r : l.rel ∈ "takes" :: followed) (n : ¬ (l.rel ≠ "takes" ∧ l.rel ≠ "keeps" ∧ isRelay relays l.src l.dst = true)) (w : l.rel = "takes" → words.contains l.src = false) :
      (∃ l' ∈ G.assemble.graph.ledger.links, l'.src = l.src ∧ l'.dst = l.dst ∧ l'.rel = linkRel lean l.rel l.src l.dst) ∨ Ends P L kind l.dst := by
    rcases says _ h with k | k | k | k
    · obtain ⟨u', l', hl, e, e1, e2⟩ := kept.says k r
      obtain ⟨p, hp, -, hl⟩ := (Found.keeps ok).1 _ _ (all _ (read_link hl))
      obtain ⟨p', hp', -, -, -, e', -⟩ := part hp
      exact .inl ⟨{ l' with rel := linkRel lean l'.rel l'.src l'.dst }, List.mem_flatMap.2 ⟨p', hp', e' ▸ hl⟩, e1, e2, by simp only [e, e1, e2]⟩
    · exact absurd k n
    · exact .inr ⟨code _ k.1, k.2⟩
    · have := w k.1; rw [HashSet.contains_iff_mem.2 k.2] at this; cases this
  refine ⟨fun u l h r n => ?_, fun u l h r w => ?_, fun u h t hh q r hc => ?_⟩
  · refine (links h (List.mem_cons_of_mem _ r) (fun c => n.elim c.2.1 fun n => by have n : isRelay relays l.src l.dst = false := n; rw [c.2.2] at n; cases n)
      (fun e => absurd e (not_takes r))).imp (fun ⟨l', hl, e1, e2, e⟩ => ⟨l', hl, e1, e2, ?_⟩) id
    rw [e]; exact (wired u l h).1 r
  · refine (links h (r ▸ List.mem_cons_self) (fun c => c.1 r) fun _ => w).imp (fun ⟨l', hl, e1, e2, e⟩ => ⟨l', hl, e1, e2, ?_⟩) id
    rw [e]; exact (wired u l h).2 r
  · have open' : h.rel = "uses" ∨ h.rel = "runs it" := by rw [r]; split <;> simp
    obtain ⟨u', o, ho, e, sr⟩ := kept.says ((says _ hh).resolve_right fun k => by simp only [HashSet.contains_iff_mem.2 k] at q; cases q) open'
    have name : ∀ m, o.src = .name m → m = P.name t := fun m e => by
      rcases sr with sr | ⟨-, sr⟩
      · rw [← sr, e] at hc; exact hc
      · rw [e] at sr; cases sr
    obtain ⟨o', ho', e', sr'⟩ := read_hole (who := who) (lean := lean) ho (e ▸ open') name
    obtain ⟨p, hp, -, ho'⟩ := (Found.keeps ok).2 _ _ (all _ ho')
    obtain ⟨p', hp', -, -, -, -, k⟩ := part hp
    obtain ⟨x, hx, h1, h2, h3⟩ := kinds t
    refine ⟨p', hp', o', k _ ho', ?_, x, hx, h1, by rw [h2, e', e, r], h3⟩
    have inside {g} (w : s.found.inside (Carry.owned who g) (P.name t) = true) : G.assemble.graph.ledger.inGroup (Carry.owned who g) (P.name t) = true := by
      show G.founds.all (·.inside _ _) = true
      refine List.all_eq_true.2 fun f' hf => ?_
      rcases apart f' hf with rfl | n
      · exact w
      · simp [Found.inside, n g]
    rw [sr']
    cases so : o.src with
    | any => rfl
    | name m => exact beq_iff_eq.2 (name m so)
    | group g =>
      refine inside ?_
      rw [found]
      rcases sr with sr | ⟨-, sr⟩
      · rw [← sr, so] at hc
        obtain ⟨ns, hg, hn⟩ := hc
        obtain ⟨c, hg⟩ := kept.says ((says _ hg).resolve_right id) _ _ _ rfl
        exact group_has ok (mine t) (.inl ⟨ns, all _ (read_group hg), hn⟩)
      · obtain rfl : g = ours := by rw [so] at sr; cases sr; rfl
        exact group_has (o := true) ok (mine t) (.inr (all _ (read_group (any.resolve_right fun n => n _ _ ho so))))

/-! ### The steps, over the facts -/

/-- A way of some links of the facts. Each of its ends is a name that `has` has. -/
inductive Ways (P : Program) (L : Left) (has : Mitos.Name → Prop) (m : Mitos.Name) : Mitos.Name → Prop
  | here : Ways P L has m m
  | more {n o u l} : Ways P L has m n → .link u l ∈ P.facts → l.rel ∈ followed → l.rel = "keeps" ∨ L.relay l.src l.dst = false → l.src = n → l.dst = o → has o → Ways P L has m o

/-- The facts have a hole that is at `a`. -/
def Open (P : Program) (L : Left) (a : String) : Prop := ∃ u h, .hole u h ∈ P.facts ∧ L.quiet h.why = false ∧ h.rel = (if isBox a then "runs it" else "uses") ∧ Covers P.facts h.src (P.name a)

theorem how_followed (rels : List String) (a b w : String) : how rels a b w ∈ followed := by
  unfold how rel; split
  · simp [followed]
  · split <;> simp [followed]

theorem kept_ways {has : Mitos.Name → Prop} (box : ∀ u l, .link u l ∈ P.facts → l.rel = "keeps" → has l.dst) {m n} (h : Program.Kept P.facts m n) : Ways P L has m n := by
  induction h with
  | here => exact .here
  | more _ l ih => exact .more ih l (by simp [followed]) (.inl rfl) rfl rfl (box _ _ l rfl)

/-- As `facts_open`, with the reason of the hole. -/
theorem dark_hole (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) {a w} (h : Only.Only P.rules (.of P.units) P.units (.goes a dark w)) : ∀ r ∈ ends (sites P.units) a w,
      (∃ unit, hole unit (rel a dark) (.name (P.name a)) r (P.says a w) ∈ P.facts) ∨
      ∃ fs, nearOf P.near r = some fs ∧ ∀ f ∈ fs, ∃ unit at', link unit (how P.rels a f lent) (P.name a) (P.name f) at' ∈ P.facts := by
  intro r hr
  have nb : isBox dark = false := by decide
  have way {f} := of_way (f := f) closed h (by simp [nb]) (by simp [Program.through])
  cases n : nearOf P.near r with
  | none => exact .inl (way fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp [n]⟩)
  | some fs =>
    by_cases t : P.unbuilt a w = true
    · exact .inl (way fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp [n, t]⟩)
    · refine .inr ⟨fs, rfl, fun f hf => ?_⟩
      obtain ⟨u, h⟩ := way (f := fun unit => link unit (how P.rels a f lent) (P.name a) (P.name f) (P.place a f))
        fun unit => by simp only [ofWay, ite_true]; exact List.mem_flatMap.2 ⟨r, hr, by simp only [n, t]; exact List.mem_map.2 ⟨f, hf, rfl⟩⟩
      exact ⟨u, _, h⟩

/-- **Each step is some links, or the facts have a hole there.** -/
theorem step_ways {has : Mitos.Name → Prop} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) (uses : "uses" ∈ P.rels)
    (box : ∀ u l, .link u l ∈ P.facts → l.rel = "keeps" → has l.dst) {a b} (s : Step P L a b) (hb : has (P.name b)) : Ways P L has (P.name a) (P.name b) ∨ Open P L a := by
  cases s with
  | goes o d t no =>
    rcases facts_way closed o d with e | e | ⟨u, at', e⟩ | ⟨-, -, e⟩
    · exact .inl (e ▸ .here)
    · rw [t] at e; cases e
    · exact .inl (.more .here e (how_followed ..) (.inr no) rfl rfl hb)
    · exact .inl (kept_ways box e)
  | dark o hr q near =>
    rename_i r
    rcases dark_hole closed o _ hr with ⟨u, e⟩ | ⟨fs, hn, e⟩
    · exact .inr ⟨u, _, e, q, by cases h : isBox a <;> simp [rel, h, show isBox dark = false by decide], rfl⟩
    · obtain ⟨f, hf, he, no⟩ := near fs hn
      obtain ⟨u, at', e⟩ := e f hf
      exact .inl (he ▸ .more .here e (how_followed ..) (.inr (by simpa [link, he] using no)) rfl rfl (he ▸ hb))
  | gap hu hg hF e hbox at' q =>
    rename_i u g F
    subst e
    let names := (whole u).map (·.1)
    have ⟨r, hr⟩ : ∃ r, r ∈ (if g.dst = [] then [Mitos.Region.any] else g.dst.map fun n => side names u n (P.end' n)) := by
      cases h : g.dst with
      | nil => exact ⟨.any, by simp⟩
      | cons n _ => exact ⟨_, by rw [ite_eq_right (by simp)]; exact List.mem_map_of_mem List.mem_cons_self⟩
    have s' : Covers P.facts (side names u g.src (P.src' u g.src)) (P.shown F.name.text) := by
      rcases at' with ⟨no, e⟩ | ⟨s, ns, e, hs, hm⟩
      · simp only [side, no, Bool.false_eq_true, ite_false]; exact by_src hu hF e
      · exact by_set hu e hs hm _
    refine .inr ⟨u.name, _, of_unit hu (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨"uses", uses,
      List.mem_map.2 ⟨r, hr, rfl⟩⟩⟩)))), q, by simp [hbox], ?_⟩
    rw [show P.name F.name.text = P.shown F.name.text by unfold Program.name; rw [hbox]; rfl]; exact s'

/-! ### The whole way -/

theorem Ways.leaf {has : Mitos.Name → Prop} {m n} (h : Ways P L has m n) (l : Leaf L.relay P.facts m) : n = m := by
  induction h with
  | here => rfl
  | more _ hl r k e _ _ ih => exact absurd (e.trans ih) (l.1 _ _ hl (not_takes r) k)

/-- **From the units to the answer: if a run leads from `a` to `b`, then `mitos ask` about `a` lists `b`, or it says why something can be missing.** A thing that a library got is
walked through and not listed, and neither is a word of a row that leads nowhere. `has i` is what program `i` has, and what a library keeps is in it. -/
theorem whole {ι : Type} {has : ι → Mitos.Name → Prop} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) (uses : "uses" ∈ P.rels) (carried : Carried P L G kind)
    (boxes : ∀ t, kind (P.name t) = library ↔ isBox t = true) (plain : ∀ n, onePoint (kind n) = kind n) (programs : G.assemble.Apart has)
    (box : ∀ i u l, .link u l ∈ P.facts → l.rel = "keeps" → has i l.dst) (a : String) (code : isBox a = false) (asked : L.word (P.name a) = false) :
    ∃ out : Walked, G.assemble.walk ⟨kind (P.name a), P.name a⟩ false = pure out ∧
      ∀ i b, has i (P.name a) → Run P L (has i) a b →
        ⟨kind (P.name b), P.name b⟩ ∈ out.reached ∨ P.name b = P.name a ∨ isBox b = true ∨ Leaf L.relay P.facts (P.name b) ∨ out.doubts ≠ [] := by
  obtain ⟨out, ho, hk⟩ := knows (has := has) G.assemble ⟨kind (P.name a), P.name a⟩ false
  refine ⟨out, ho, fun i b ha r => ?_⟩
  let R (s : State) := Runs (G.assemble.query false) (· ∈ G.assemble.graph.ledger.links) G.assemble.staying has (G.assemble.config.begin (G.assemble.from_ false [⟨kind (P.name a), P.name a⟩])) i s
  have begun : ∀ s ∈ G.assemble.config.begin [⟨kind (P.name a), P.name a⟩], s.name = P.name a → R s := fun s hs e => .here hs (e ▸ ha)
  have start : R ⟨kind (P.name a), P.name a⟩ := begun _ (List.mem_append_left _ List.mem_cons_self) rfl
  have opened {n} (h : R ⟨kind n, n⟩) (o : Opens G kind n) : out.doubts ≠ [] := by
    obtain ⟨p, hp, h', hh, hc, x, hx, hs, hr, hb⟩ := o
    exact List.ne_nil_of_mem ((hk programs i _ h).2 p hp h' hh x hx hs hr (by simpa [Wire.given, hb, Hole.side] using hc))
  have step {m n point} (h : R ⟨point, m⟩) (l : Leads G kind point m n) (hn : has i n) : R ⟨kind n, n⟩ := by
    obtain ⟨l, hl, rfl, rfl, hw⟩ := l
    have t : Takes (G.assemble.query false) ⟨point, l.src⟩ ⟨kind l.dst, l.dst⟩ l := ⟨rfl, _, hw, rfl, rfl, rfl, rfl⟩
    by_cases s : l.rel ∈ G.assemble.staying
    · exact h.stay hl t s hn
    · exact h.leave hl t s hn
  -- The walk is there, or it is a word that leads nowhere, or the answer is open.
  let At (n : Mitos.Name) : Prop := R ⟨kind n, n⟩ ∨ Ends P L kind n ∨ out.doubts ≠ []
  have ways {m n} (w : Ways P L (has i) m n) (h : R ⟨kind m, m⟩) : At n := by
    induction w with
    | here => exact .inl h
    | more _ hl hf hn e e' hh ih =>
      subst e; subst e'
      rcases ih with ih | ih | ih
      · exact (carried.link _ _ hl hf hn).elim (fun l => .inl (step ih l hh)) fun e => .inr (.inl e)
      · exact absurd rfl (ih.2.1 _ _ hl (not_takes hf) hn)
      · exact .inr (.inr ih)
  have run : At (P.name b) := by
    induction r with
    | here => exact .inl start
    | first o t nb hb =>
      rcases (facts_through closed o t).1 with h | h | ⟨u, at', h⟩
      · rw [nb] at h; cases h
      · exact .inl (h ▸ start)
      · rcases carried.first _ _ h rfl asked with l | l
        · refine .inl (step (begun _ ?_ rfl) l hb)
          obtain ⟨l, -, -, -, hw⟩ := l
          refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩, List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hw, rfl⟩, ?_⟩)⟩)
          have : kind (P.name a) ++ mark ≠ kind (P.name a) := fun h => by simpa [mark] using congrArg String.length h
          simpa [link, onePoint_mark] using this
        · exact .inr (.inl l)
    | @step b c _ s hb ih =>
      rcases step_ways closed uses (box i) s hb with w | ⟨u, h, hh, q, hr, hc⟩
      · rcases ih with ih | ih | ih
        · exact ways w ih
        · rw [w.leaf ih.2]; exact .inr (.inl ih)
        · exact .inr (.inr ih)
      · rcases ih with ih | ih | ih
        · exact .inr (.inr (opened ih (carried.hole u h _ hh q hr hc)))
        · -- No hole is at such a word, but one that is anywhere, and that one is at the start too.
          have any : h.src = .any := Classical.byContradiction fun n => ih.2.2 _ _ hh n hc
          have nb : isBox b = false := by cases e : isBox b with | false => rfl | true => exact absurd ((boxes b).2 e) ih.1
          exact .inr (.inr (opened start (carried.hole u h a hh q (by rw [hr, nb, code]) (by rw [any]; trivial))))
        · exact .inr (.inr ih)
  rcases run with r | r | r
  · by_cases e : P.name b = P.name a
    · exact .inr (.inl e)
    by_cases c : isBox b = true
    · exact .inr (.inr (.inl c))
    have s : shownState ⟨kind (P.name b), P.name b⟩ = ⟨kind (P.name b), P.name b⟩ := by simp [shownState, plain]
    have := (hk programs i _ r).1 (by rw [s, s]) (by rw [s]; exact fun h => e (congrArg State.name h)) (by rw [s]; exact fun h => c ((boxes b).1 h)) (fun h => by cases h)
    rw [s] at this; exact .inl this
  · exact .inr (.inr (.inr (.inl r.2)))
  · exact .inr (.inr (.inr (.inr r)))

/-! ### From the other side -/

/-- A hole of the ledger opens each walk backward that is at `n`. -/
def OpensBack (G : Gathered) (kind : Mitos.Name → String) (n : Mitos.Name) : Prop :=
  ∃ p ∈ G.assemble.graph.ledger.parts, ∃ h ∈ p.holes, h.dst.has G.assemble.graph.ledger.inGroup n = true ∧ ∃ x ∈ G.config.wires, x.target = kind n ∧ x.rel = h.rel ∧ x.back = false

/-- A run as in `Run`, where each step that is at a hole leads to where a hole of the ledger leads (`aim`). Forward nobody needs that. `Ir/Run.lean` says more of where some holes lead
than `P.facts` does, such as only to what a file names that the build leaves out, and **no theorem says that it is right**. -/
inductive Aimed (P : Program) (L : Left) (G : Gathered) (kind : Mitos.Name → String) (has : Mitos.Name → Prop) (a : String) : String → Prop
  | here : Aimed P L G kind has a a
  | first {b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → P.through a b w = true → isBox a = false → has (P.name b) → Aimed P L G kind has a b
  | step {b c} : Aimed P L G kind has a b → Step P L b c → (aim : Open P L b → OpensBack G kind (P.name c)) → has (P.name c) → Aimed P L G kind has a c

/-- **And `mitos ask b --back` lists `a`, or it says why something can be missing.** A part of a generic name that `b` is stands for it, so it is not listed. -/
theorem whole_back {ι : Type} {has : ι → Mitos.Name → Prop} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) (uses : "uses" ∈ P.rels) (carried : Carried P L G kind)
    (boxes : ∀ t, kind (P.name t) = library ↔ isBox t = true) (plain : ∀ n, onePoint (kind n) = kind n) (programs : G.assemble.Apart has)
    (box : ∀ i u l, .link u l ∈ P.facts → l.rel = "keeps" → has i l.dst) (b : String) :
    ∃ out : Walked, G.assemble.walk ⟨kind (P.name b), P.name b⟩ true = pure out ∧
      ∀ i a, isBox a = false → L.word (P.name a) = false → has i (P.name a) → Aimed P L G kind (has i) a b →
        ⟨kind (P.name a), P.name a⟩ ∈ out.reached ∨ P.name a = P.name b ∨ isPart ⟨kind (P.name b), P.name b⟩ ⟨kind (P.name a), P.name a⟩ = true ∨ Leaf L.relay P.facts (P.name b) ∨
          out.doubts ≠ [] := by
  obtain ⟨out, ho, hk⟩ := knows (has := has) G.assemble ⟨kind (P.name b), P.name b⟩ true
  refine ⟨out, ho, fun i a code asked ha r => ?_⟩
  let R (S : List State) (n : Mitos.Name) := Runs (G.assemble.query false) (· ∈ G.assemble.graph.ledger.links) G.assemble.staying has S i ⟨kind n, n⟩
  let S := G.assemble.config.begin [⟨kind (P.name a), P.name a⟩]
  have step {S m n point} (h : Runs (G.assemble.query false) (· ∈ G.assemble.graph.ledger.links) G.assemble.staying has S i ⟨point, m⟩) (l : Leads G kind point m n) (hn : has i n) : R S n := by
    obtain ⟨l, hl, rfl, rfl, hw⟩ := l
    have t : Takes (G.assemble.query false) ⟨point, l.src⟩ ⟨kind l.dst, l.dst⟩ l := ⟨rfl, _, hw, rfl, rfl, rfl, rfl⟩
    by_cases s : l.rel ∈ G.assemble.staying
    · exact h.stay hl t s hn
    · exact h.leave hl t s hn
  have ways {S m n} (w : Ways P L (has i) m n) (h : R S m) : R S n ∨ Ends P L kind n := by
    induction w with
    | here => exact .inl h
    | more _ hl hf hn e e' hh ih =>
      subst e; subst e'
      rcases ih with ih | ih
      · exact (carried.link _ _ hl hf hn).imp (step ih · hh) id
      · exact absurd rfl (ih.2.1 _ _ hl (not_takes hf) hn)
  -- Known links lead there from the start, or from behind a hole. Or it is a word that leads nowhere.
  have run : ∀ c, Aimed P L G kind (has i) a c → R S (P.name c) ∨ (∃ n, OpensBack G kind n ∧ R [⟨kind n, n⟩] (P.name c)) ∨ Ends P L kind (P.name c) := by
    intro c r
    have start : R S (P.name a) := .here (List.mem_append_left _ List.mem_cons_self) ha
    induction r with
    | here => exact .inl start
    | first o t nb hb =>
      rcases (facts_through closed o t).1 with h | h | ⟨u, at', h⟩
      · rw [nb] at h; cases h
      · exact .inl (h ▸ start)
      · rcases carried.first _ _ h rfl asked with l | l
        · refine .inl (step (.here (s := ⟨kind (P.name a) ++ mark, P.name a⟩) ?_ ha) l hb)
          obtain ⟨l, -, -, -, hw⟩ := l
          refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩, List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hw, rfl⟩, ?_⟩)⟩)
          have : kind (P.name a) ++ mark ≠ kind (P.name a) := fun h => by simpa [mark] using congrArg String.length h
          simpa [link, onePoint_mark] using this
        · exact .inr (.inr l)
    | step _ s aim hb ih =>
      rcases step_ways closed uses (box i) s hb with w | o
      · rcases ih with ih | ⟨n, o, ih⟩ | ih
        · exact (ways w ih).imp id .inr
        · exact .inr ((ways w ih).imp (fun h => ⟨n, o, h⟩) id)
        · rw [w.leaf ih.2]; exact .inr (.inr ih)
      · exact .inr (.inl ⟨_, aim o, .here List.mem_cons_self hb⟩)
  have back {S} (h : R S (P.name b)) : ∃ s ∈ S, ∃ j, Runs (G.assemble.query true) (· ∈ G.assemble.graph.ledger.links) G.assemble.staying has
      (G.assemble.config.begin (G.assemble.from_ true [⟨kind (P.name b), P.name b⟩])) j s := by
    obtain ⟨s, hs, j, h⟩ := Runs.back (fun s => G.assemble.skip_query false s) h
    exact ⟨s, hs, j, Runs.mono (fun s hs => List.mem_append_left _ (List.mem_append_left _ hs)) h⟩
  rcases run b r with r | ⟨n, ⟨p, hp, h, hh, hc, x, hx, h1, h2, h3⟩, r⟩ | r
  · obtain ⟨s, hs, j, r⟩ := back r
    have e := G.assemble.config.shown_begin (plain _) hs
    by_cases same : P.name a = P.name b
    · exact .inr (.inl same)
    by_cases part : isPart ⟨kind (P.name b), P.name b⟩ ⟨kind (P.name a), P.name a⟩ = true
    · exact .inr (.inr (.inl part))
    have := (hk programs j s r).1 (by rw [e]; simp [shownState, plain]) (by rw [e]; exact fun h => same (congrArg State.name h))
      (by rw [e]; exact fun h => by rw [(boxes a).1 h] at code; cases code) (fun _ => by rw [e]; simpa using part)
    rw [e] at this; exact .inl this
  · obtain ⟨s, hs, j, r⟩ := back r
    cases List.mem_singleton.1 hs
    exact .inr (.inr (.inr (.inr (List.ne_nil_of_mem ((hk programs j _ r).2 p hp h hh x.flip (List.mem_map.2 ⟨x, hx, rfl⟩) h1 h2 (by simpa [Wire.flip, Wire.given, h3, Hole.side] using hc))))))
  · exact .inr (.inr (.inr (.inl r.2)))

/-- info: 'Ir.Whole.whole_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_back
/-- info: 'Ir.Whole.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carried
/-- info: 'Ir.Whole.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

end Ir.Whole
