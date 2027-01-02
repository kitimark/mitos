module

public import Ir.FactsFound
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
about `a` lists `b`, or it names a hole.**

What it assumes:

- `Step`: each step of a run is one that the units and the rules allow. So the readers told the truth and the rules are right.
- `Carried`: what `P.facts` has is still there in the ledger. Between the two, `Ir/Run.lean` and `Cli/Reader.lean` rename relations, and leave out some links and holes. **No theorem says
  that this loses nothing.** `carried` proves it for the case that they leave all as it is.
- A way through a parameter (`Program.through`) is only the first step. Later ones are the work of `Ir/Handed.lean`, which has tests and no proof.
- `has`: what runs in one program, as in `Cli.Honest.programs`. A value that goes from Go to TypeScript in one process is no `Step`.

That a kept file has the facts of these units is no part of it (`Cli/Units.lean`).
-/

namespace Ir.Whole
open Mitos Cli Std Program Told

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

/-- The relations that a walk follows from what it came to. -/
def followed : List String := ["uses", "gives", "keeps", "runs it", "can-be"]

/-- **What one step of a run can be**, from `a` to `b`, by the texts of the units. This is what is trusted: a step that is none of these is an error of a reader or of a rule. -/
inductive Step (P : Program) (a : String) : String → Prop
  /-- The rules allow it, and it is no way through a parameter. -/
  | goes {b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → b ≠ dark → P.through a b w = false → Step P a b
  /-- It goes to something that is not known. Where only few functions can be there, it is one of these. Else it can be anything. -/
  | dark {b w r} : Only.Only P.rules (.of P.units) P.units (.goes a dark w) → r ∈ ends (sites P.units) a w →
      (∀ fs, nearOf P.near r = some fs → ∃ f ∈ fs, P.name f = P.name b) → Step P a b
  /-- It is where a reader has a gap. Then it can be anything. -/
  | gap {b u g F} : u ∈ P.units → g ∈ u.gaps → F ∈ u.fns → F.name.text = a → isBox a = false →
      (g.src.isSet = false ∧ (g.src.text = "" ∨ g.src = F.name) ∨ ∃ s ns, g.src = .ofSet s ∧ (s, ns) ∈ u.sets ∧ F.name ∈ ns) → Step P a b

/-- A run in a program with the names `has`. Only its first step can go through a parameter. -/
inductive Run (P : Program) (has : Mitos.Name → Prop) (a : String) : String → Prop
  | here : Run P has a a
  | first {b w} : Only.Only P.rules (.of P.units) P.units (.goes a b w) → P.through a b w = true → isBox a = false → has (P.name b) → Run P has a b
  | step {b c} : Run P has a b → Step P b c → has (P.name c) → Run P has a c

/-! ### From the facts to the ledger -/

variable {P : Program} {G : Gathered} {kind : Mitos.Name → String}

/-- A hole of the ledger opens each walk that is at `n`. -/
def Opens (G : Gathered) (kind : Mitos.Name → String) (n : Mitos.Name) : Prop :=
  ∃ p ∈ G.assemble.graph.ledger.parts, ∃ h ∈ p.holes, h.src.has G.assemble.graph.ledger.inGroup n = true ∧ ∃ x ∈ G.config.wires, x.source = kind n ∧ x.rel = h.rel ∧ x.back = false

/-- A link of the ledger leads from `m`, at this point, to `n`. -/
def Leads (G : Gathered) (kind : Mitos.Name → String) (point : String) (m n : Mitos.Name) : Prop :=
  ∃ l ∈ G.assemble.graph.ledger.links, l.src = m ∧ l.dst = n ∧ ⟨point, l.rel, false, kind n⟩ ∈ G.config.wires

/-- **What the facts of the program have is still there in the ledger**, under any relation that the question follows. `kind n` is the kind of thing of a name. -/
structure Carried (P : Program) (G : Gathered) (kind : Mitos.Name → String) : Prop where
  link : ∀ u l, .link u l ∈ P.facts → l.rel ∈ followed → Leads G kind (kind l.src) l.src l.dst ∨ Opens G kind l.src
  /-- What is only for a question that starts there. -/
  first : ∀ u l, .link u l ∈ P.facts → l.rel = "takes" → Leads G kind (kind l.src ++ mark) l.src l.dst ∨ Opens G kind l.src
  hole : ∀ u h n, .hole u h ∈ P.facts → h.rel = (if kind n = library then "runs it" else "uses") → Covers P.facts h.src n → Opens G kind n

/-! ### If nothing is changed on the way, nothing is lost -/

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

theorem add_has {g : String} {ns} : ∀ {fs : List Cli.Fact} {m r : HashMap String Group}, fs.foldlM (init := m) add = .ok r → .group { name := g, names := some ns } ∈ fs →
    ∃ v, r[g]? = some v ∧ v.under = [] ∧ v.files = none ∧ v.own = false ∧ v.names = some (.ofList ns)
  | x :: xs, m, r, h, hg => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next m' e =>
      rcases List.mem_cons.1 hg with rfl | hg
      · refine ⟨{ names := some (.ofList ns) }, add_all h ?_, rfl, rfl, rfl, rfl⟩
        by_cases c : m.contains g = true
        · simp [add, c, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
        · simp only [add, c, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure] at e
          cases e
          simp [GroupLine.alone]
      · exact add_has h hg

/-- A group that a line gives with its names has each of them. -/
theorem group_has {fs : List Cli.Fact} {f : Found} (ok : Found.ofFacts fs = .ok f) {g n} (h : Covers fs (.group g) n) : f.inside g n = true := by
  obtain ⟨ns, hg, hn⟩ := h
  simp only [Found.ofFacts, bind, Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next m hm =>
  split at ok
  · cases ok
  cases ok
  obtain ⟨v, hv, h1, h2, h3, h4⟩ := add_has (show fs.foldlM (init := ∅) add = .ok m from hm) hg
  simp only [Found.inside, hv, h1, h2, h3, h4]
  generalize Found.homesOf _ n = hs
  cases hs <;> simp [hn]

/-- **If the ledger has the facts as they are, nothing is lost.** The ledger is of one reader without HTTP, and each link and each name has its wire. Who changes the facts on the way
has to show `Carried` for what it makes of them. -/
theorem carried {s : Said} {fs : List Cli.Fact} (read : G.read = [s]) (http : G.config.http = false) (ok : Found.ofFacts fs = .ok s.found) (all : ∀ f ∈ P.facts, f ∈ fs)
    (wired : ∀ u l, .link u l ∈ P.facts → (l.rel ∈ followed → ⟨kind l.src, l.rel, false, kind l.dst⟩ ∈ G.config.wires) ∧ (l.rel = "takes" → ⟨kind l.src ++ mark, l.rel, false, kind l.dst⟩ ∈ G.config.wires))
    (kinds : ∀ n, ∃ x ∈ G.config.wires, x.source = kind n ∧ x.rel = (if kind n = library then "runs it" else "uses") ∧ x.back = false) : Carried P G kind := by
  have founds : G.founds = [s.found] := by simp [Gathered.founds, read, http]
  have part {p} (hp : p ∈ s.found.parts) : ∃ p' ∈ G.assemble.graph.ledger.parts, Gathered.Keeps p p' := by
    obtain ⟨p', -, h, k⟩ := Gathered.kept_part (G := G) (p := p) (List.mem_flatMap.2 ⟨s.found, List.mem_append_left _ (by simp [founds]), hp⟩)
    exact ⟨p', h, k⟩
  have links {u l} (h : .link u l ∈ P.facts) : l ∈ G.assemble.graph.ledger.links := by
    obtain ⟨p, hp, -, hl⟩ := (Found.keeps ok).1 u l (all _ h)
    obtain ⟨p', hp', -, -, -, e, -⟩ := part hp
    exact List.mem_flatMap.2 ⟨p', hp', e ▸ hl⟩
  refine ⟨fun u l h hf => .inl ⟨l, links h, rfl, rfl, (wired u l h).1 hf⟩, fun u l h hf => .inl ⟨l, links h, rfl, rfl, (wired u l h).2 hf⟩, fun u h n hh hr hc => ?_⟩
  obtain ⟨p, hp, -, ho⟩ := (Found.keeps ok).2 u h (all _ hh)
  obtain ⟨p', hp', -, -, -, -, e⟩ := part hp
  obtain ⟨x, hx, h1, h2, h3⟩ := kinds n
  refine ⟨p', hp', h, e h ho, ?_, x, hx, h1, h2.trans hr.symm, h3⟩
  cases hs : h.src with
  | any => rfl
  | name m => rw [hs] at hc; exact beq_iff_eq.2 hc
  | group g =>
    rw [hs] at hc
    obtain ⟨ns, hg, hn⟩ := hc
    have : s.found.inside g n = true := group_has ok ⟨ns, all _ hg, hn⟩
    show G.founds.all (·.inside g n) = true
    simp [founds, this]

/-! ### The steps, over the facts -/

/-- A way of some links of the facts. Each of its ends is a name that `has` has. -/
inductive Ways (P : Program) (has : Mitos.Name → Prop) (m : Mitos.Name) : Mitos.Name → Prop
  | here : Ways P has m m
  | more {n o u l} : Ways P has m n → .link u l ∈ P.facts → l.rel ∈ followed → l.src = n → l.dst = o → has o → Ways P has m o

/-- The facts have a hole that is at `a`. -/
def Open (P : Program) (a : String) : Prop := ∃ u h, .hole u h ∈ P.facts ∧ h.rel = (if isBox a then "runs it" else "uses") ∧ Covers P.facts h.src (P.name a)

theorem how_followed (rels : List String) (a b w : String) : how rels a b w ∈ followed := by
  unfold how rel; split
  · simp [followed]
  · split <;> simp [followed]

theorem kept_ways {has : Mitos.Name → Prop} (box : ∀ u l, .link u l ∈ P.facts → l.rel = "keeps" → has l.dst) {m n} (h : Kept P.facts m n) : Ways P has m n := by
  induction h with
  | here => exact .here
  | more _ l ih => exact .more ih l (by simp [followed]) rfl rfl (box _ _ l rfl)

/-- **Each step is some links, or the facts have a hole there.** -/
theorem step_ways {has : Mitos.Name → Prop} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) (uses : "uses" ∈ P.rels)
    (box : ∀ u l, .link u l ∈ P.facts → l.rel = "keeps" → has l.dst) {a b} (s : Step P a b) (hb : has (P.name b)) : Ways P has (P.name a) (P.name b) ∨ Open P a := by
  cases s with
  | goes o d t =>
    rcases facts_way closed o d with e | e | ⟨u, at', e⟩ | ⟨-, -, e⟩
    · exact .inl (e ▸ .here)
    · rw [t] at e; cases e
    · exact .inl (.more .here e (how_followed ..) rfl rfl hb)
    · exact .inl (kept_ways box e)
  | dark o hr near =>
    rename_i r
    rcases facts_open closed o _ hr with ⟨u, why, e⟩ | ⟨fs, hn, e⟩
    · exact .inr ⟨u, _, e, by cases h : isBox a <;> simp [rel, h, show isBox dark = false by decide], rfl⟩
    · obtain ⟨f, hf, he⟩ := near fs hn
      obtain ⟨u, at', e⟩ := e f hf
      exact .inl (he ▸ .more .here e (how_followed ..) rfl rfl (he ▸ hb))
  | gap hu hg hF e hbox at' =>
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
      List.mem_map.2 ⟨r, hr, rfl⟩⟩⟩)))), by simp [hbox], ?_⟩
    rw [show P.name F.name.text = P.shown F.name.text by unfold Program.name; rw [hbox]; rfl]; exact s'

/-! ### The whole way -/

/-- **From the units to the answer: if a run leads from `a` to `b`, then `mitos ask` about `a` lists `b`, or it says why something can be missing.** A thing that a library got is
walked through and not listed. `has i` is what program `i` has, and what a library keeps is in it. -/
theorem whole {ι : Type} {has : ι → Mitos.Name → Prop} (closed : Only.closed P.rules (.of P.units) P.ans P.units = true) (uses : "uses" ∈ P.rels) (carried : Carried P G kind)
    (boxes : ∀ t, kind (P.name t) = library ↔ isBox t = true) (plain : ∀ n, onePoint (kind n) = kind n) (programs : G.assemble.Apart has)
    (box : ∀ i u l, .link u l ∈ P.facts → l.rel = "keeps" → has i l.dst) (a : String) :
    ∃ out : Walked, G.assemble.walk ⟨kind (P.name a), P.name a⟩ false = pure out ∧
      ∀ i b, has i (P.name a) → Run P (has i) a b → ⟨kind (P.name b), P.name b⟩ ∈ out.reached ∨ P.name b = P.name a ∨ isBox b = true ∨ out.doubts ≠ [] := by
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
  have ways {m n} (w : Ways P (has i) m n) (h : R ⟨kind m, m⟩) : R ⟨kind n, n⟩ ∨ out.doubts ≠ [] := by
    induction w with
    | here => exact .inl h
    | more _ hl hf e e' hn ih =>
      subst e; subst e'
      rcases ih with ih | ih
      · exact (carried.link _ _ hl hf).imp (step ih · hn) (opened ih)
      · exact .inr ih
  have run : R ⟨kind (P.name b), P.name b⟩ ∨ out.doubts ≠ [] := by
    induction r with
    | here => exact .inl start
    | first o t nb hb =>
      rcases (facts_through closed o t).1 with h | h | ⟨u, at', h⟩
      · rw [nb] at h; cases h
      · exact .inl (h ▸ start)
      · rcases carried.first _ _ h rfl with l | l
        · refine .inl (step (begun _ ?_ rfl) l hb)
          obtain ⟨l, -, -, -, hw⟩ := l
          refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩, List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hw, rfl⟩, ?_⟩)⟩)
          have : kind (P.name a) ++ mark ≠ kind (P.name a) := fun h => by simpa [mark] using congrArg String.length h
          simpa [link, onePoint_mark] using this
        · exact .inr (opened start l)
    | step _ s hb ih =>
      rcases ih with ih | ih
      · rcases step_ways closed uses (box i) s hb with w | ⟨u, h, hh, hr, hc⟩
        · exact ways w ih
        · refine .inr (opened ih (carried.hole u h _ hh ?_ hc))
          rw [hr]; exact ite_congr (propext (boxes _).symm) (fun _ => rfl) fun _ => rfl
      · exact .inr ih
  rcases run with r | r
  · by_cases e : P.name b = P.name a
    · exact .inr (.inl e)
    by_cases c : isBox b = true
    · exact .inr (.inr (.inl c))
    have s : shownState ⟨kind (P.name b), P.name b⟩ = ⟨kind (P.name b), P.name b⟩ := by simp [shownState, plain]
    have := (hk programs i _ r).1 (by rw [s, s]) (by rw [s]; exact fun h => e (congrArg State.name h)) (by rw [s]; exact fun h => c ((boxes b).1 h)) (fun h => by cases h)
    rw [s] at this; exact .inl this
  · exact .inr (.inr (.inr r))

/-- info: 'Ir.Whole.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carried
/-- info: 'Ir.Whole.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

end Ir.Whole
