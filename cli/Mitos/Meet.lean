module

public import Mitos.Ways

@[expose] public section

/-!
# Whether two ends with holes can meet

A hole is after `A` and another one is before `B`, and still nothing can lead from the one to the other. So a second walk takes each hole as a link, from all
that it can start at to all that it can end at. If it does not come to `B`, the answer is "no".

As in `Mitos.Answer`, a search finds the marks, and a small check decides. No theorem needs the search.
-/

namespace Mitos
open Std

/-- What can be so, as far as the sources say: a known link, or one that a hole hides. -/
def CanBe (L : Ledger) (rels : List String) : World := fun l => l ∈ L.links ∨ ∃ h ∈ L.holes rels, h.covers L.inGroup l = true

/-- What is true can be so. -/
theorem Reach.canBe {L : Ledger} {q : Query} {W : World} {A : List State} {t : State} (ha : Accounted L q.rels W) (h : Reach q W A t) :
    Reach q (CanBe L q.rels) A t := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => exact .here hs
  | hop _ hl ht ih =>
    refine ih.hop (ha _ hl ?_) ht
    obtain ⟨-, w, hw, -, hr, -⟩ := ht
    simpa [Query.rels] using ⟨w, hw, hr.symm⟩

/-- All names of a region, at one point. -/
structure Area where
  point : String
  region : Region
  deriving DecidableEq, Hashable

def Area.has (g : Groups) (a : Area) (s : State) : Bool := a.point == s.point && a.region.has g s.name

/-- What the walk can come to: these states, and all of these areas. -/
structure Spread where
  states : HashSet State := ∅
  areas : HashSet Area := ∅

def Spread.has (g : Groups) (m : Spread) (s : State) : Bool := m.states.contains s || m.areas.toList.any (·.has g s)

/-- All names in a group, if somebody can list them. -/
structure Members (g : Groups) where
  of : String → Option (List Name)
  all : ∀ k ns n, of k = some ns → g k n = true → n ∈ ns

/-- All names of a region, if there is a list. -/
def Members.region {g : Groups} (M : Members g) : Region → Option (List Name)
  | .any => none
  | .name n => some [n]
  | .group k => M.of k

theorem Members.region_all {g : Groups} (M : Members g) {r : Region} {ns : List Name} {n : Name} (h : M.region r = some ns) (hn : r.has g n = true) : n ∈ ns := by
  cases r with
  | any => cases h
  | name m => cases h; simp only [Region.has, beq_iff_eq] at hn; simp [hn]
  | group k => exact M.all k ns n h hn

/-! ### The check -/

variable {G : Graph}

/-- What a hole can lead to over this wire. -/
def Hole.end_ (h : Hole) (w : Wire) : Area := ⟨w.target, h.side w.given.other⟩

/-- An area that is there, or one with every name. -/
def Spread.wide (m : Spread) (a : Area) : Bool := m.areas.contains a || m.areas.contains ⟨a.point, .any⟩

/-- Nothing leads out of `m`: no link and no hole, from a state and from an area. An area has to be one that can be listed, or no wire starts at it. -/
def Spread.closed (G : Graph) (M : Members G.ledger.inGroup) (q : Query) (m : Spread) : Bool :=
  let holes := G.ledger.holes q.rels
  let from_ (p : String) := q.wires.filter (·.source == p)
  (m.states.toList.all fun s => (G.next q s).all fun (_, t) => m.has G.ledger.inGroup t) &&
  (m.areas.toList.all fun a => (from_ a.point).isEmpty || (M.region a.region).any (·.all fun n =>
    q.skip ⟨a.point, n⟩ || !a.region.has G.ledger.inGroup n || m.states.contains ⟨a.point, n⟩)) &&
  holes.all fun h => q.wires.all fun w => w.rel != h.rel || m.wide (h.end_ w) ||
    m.states.toList.all fun s => s.point != w.source || !(h.side w.given).has G.ledger.inGroup s.name

/-- `closed`, with each region looked at once, as in `Mitos.Answer.holesOnce`. -/
def Spread.closedOnce (G : Graph) (M : Members G.ledger.inGroup) (q : Query) (m : Spread) : Bool :=
  let holes := G.ledger.holes q.rels
  let from_ (p : String) := q.wires.filter (·.source == p)
  let states := m.states.toList
  (states.all fun s => (G.next q s).all fun (_, t) => m.has G.ledger.inGroup t) &&
  (m.areas.toList.all fun a => (from_ a.point).isEmpty || (M.region a.region).any (·.all fun n =>
    q.skip ⟨a.point, n⟩ || !a.region.has G.ledger.inGroup n || m.states.contains ⟨a.point, n⟩)) &&
  let tables := q.wires.map fun w =>
    let ns := (states.filter (w.source == ·.point)).map (·.name)
    let f := G.anyIn ns (.ofList ns) (G.byKey ns)
    (w, Answer.fromTable f (Answer.memo f ((holes.filter (w.rel == ·.rel)).map (·.side w.given))))
  holes.all fun h => tables.all fun (w, f) => w.rel != h.rel || m.wide (h.end_ w) || !f (h.side w.given)

/-- The program runs `closedOnce`, and what is proved of `closed` holds for it. -/
@[csimp] theorem Spread.closed_eq_once : @Spread.closed = @Spread.closedOnce := by
  funext G M q m
  have h (w : Wire) (r : Region) : (m.states.toList.all fun s => s.point != w.source || !r.has G.ledger.inGroup s.name) =
      !m.states.toList.any fun s => w.source == s.point && r.has G.ledger.inGroup s.name := by
    rw [List.not_any_eq_all_not]
    exact congrArg (List.all _) (funext fun s => by simp [bne, Bool.beq_comm (a := s.point)])
  simp only [closed, closedOnce, G.anyIn_eq, Answer.fromTable_memo, List.all_map, List.any_map, List.any_filter, Function.comp_def, h]

theorem Spread.has_wide {g : Groups} {m : Spread} {a : Area} {s : State} (h : m.wide a = true) (hs : a.has g s = true) : m.has g s = true := by
  simp only [Area.has, Bool.and_eq_true, beq_iff_eq] at hs
  simp only [Spread.has, Bool.or_eq_true, List.any_eq_true, HashSet.mem_toList]
  simp only [Spread.wide, Bool.or_eq_true, HashSet.contains_iff_mem] at h
  exact .inr (h.elim (fun h => ⟨a, h, by simp [Area.has, hs]⟩) fun h => ⟨_, h, by simp [Area.has, Region.has, hs.1]⟩)

/-- What passes the check has all that can be reached. -/
theorem Spread.closed_ok {M : Members G.ledger.inGroup} {q : Query} {m : Spread} {A : List State} (hk : ∀ s ∈ A, q.skip s = false)
    (hs : A.all (m.states.contains ·) = true) (hc : m.closed G M q = true) {t : State} (r : Reach q (CanBe G.ledger q.rels) A t) :
    m.has G.ledger.inGroup t = true := by
  simp only [Spread.closed, Bool.and_eq_true, List.all_eq_true, HashSet.mem_toList] at hc hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  -- A state in an area that leads on is there itself.
  have inner {s u : State} {l : Link} (hq : q.skip s = false) (h : m.has G.ledger.inGroup s = true) (ht : Takes q s u l) : s ∈ m.states := by
    simp only [Spread.has, Bool.or_eq_true, List.any_eq_true, HashSet.mem_toList, HashSet.contains_iff_mem] at h
    refine h.elim id fun ⟨a, ha, hs⟩ => ?_
    simp only [Area.has, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨-, w, hw, hp, -⟩ := ht
    have := h2 a ha
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff, beq_iff_eq, Option.any_eq_true, List.all_eq_true] at this
    rcases this with h | ⟨ns, hr, h⟩
    · exact absurd (hp.trans hs.1.symm) (h w hw)
    · have := h _ (M.region_all hr hs.2)
      rw [hs.1] at this
      simpa [hq, hs.2, HashSet.contains_iff_mem] using this
  obtain ⟨n, r⟩ := r
  suffices m.has G.ledger.inGroup t = true ∧ q.skip t = false from this.1
  induction r with
  | here h => exact ⟨by simp [Spread.has, hs _ h], hk _ h⟩
  | @hop _ s u l _ hl ht ih =>
    refine ⟨?_, ht.1⟩
    have hm := inner ih.2 ih.1 ht
    rcases hl with hl | ⟨h, hh, hc⟩
    · exact h1 s hm (l, u) (G.mem_next.2 ⟨hl, ht⟩)
    · obtain ⟨-, w, hw, hp, hr, hn, rfl⟩ := ht
      simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc
      have ends (e : End) : (h.side e).has G.ledger.inGroup (l.near e) = true := by
        cases e
        · exact hc.1.2
        · exact hc.2
      have := h3 h hh w hw
      simp only [Bool.or_eq_true, bne_iff_ne, List.all_eq_true, HashSet.mem_toList] at this
      rcases this with (h | h) | h
      · exact absurd (hr.symm.trans hc.1.1.symm) h
      · exact Spread.has_wide h (by simpa [Hole.end_, Area.has, Link.far] using ends w.given.other)
      · have := h s hm
        simp [hp, ← hn, ends] at this

/-! ### A chain, for an answer that stays open -/

/-- These links, one after the other, lead from `s` to `t`. Each is known or hidden by a hole, and then its place is the reason of the hole. -/
def Linked (q : Query) (L : Ledger) : State → List (State × Link) → State → Prop
  | s, [], t => s = t
  | s, (u, l) :: r, t => (l ∈ L.links ∨ ∃ h ∈ L.holes q.rels, h.covers L.inGroup l = true ∧ h.why = l.at_) ∧ Takes q s u l ∧ Linked q L u r t

/-- One step of a chain. The holes are given, so that they are gathered once. -/
def Graph.links (G : Graph) (q : Query) (holes : List Hole) (s u : State) (l : Link) : Bool :=
  decide (Takes q s u l) && (G.gives s.name l || holes.any fun h => h.covers G.ledger.inGroup l && h.why == l.at_)

def Graph.linked (G : Graph) (q : Query) (holes : List Hole) : State → List (State × Link) → State → Bool
  | s, [], t => s == t
  | s, (u, l) :: r, t => G.links q holes s u l && G.linked q holes u r t

theorem Graph.linked_ok {q : Query} : ∀ {r : List (State × Link)} {s t : State}, G.linked q (G.ledger.holes q.rels) s r t = true → Linked q G.ledger s r t
  | [], _, _, h => by simpa [linked, Linked] using h
  | (_, _) :: r, _, _, h => by
    simp only [linked, links, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, G.gives_iff, List.any_eq_true, beq_iff_eq] at h
    exact ⟨h.1.2, h.1.1, linked_ok h.2⟩

/-- So a chain is a way through what can be so: nobody can say "no" here without a look at one of its holes. -/
theorem Linked.reach {q : Query} {L : Ledger} {A : List State} : ∀ {r : List (State × Link)} {s t : State}, Linked q L s r t →
    Reach q (CanBe L q.rels) A s → Reach q (CanBe L q.rels) A t
  | [], _, _, h, hr => h ▸ hr
  | (_, _) :: _, _, _, ⟨hl, ht, hc⟩, hr => hc.reach (hr.hop (hl.imp id fun ⟨h, hh, hc, _⟩ => ⟨h, hh, hc⟩) ht)

/-! ### The search -/

/-- What the search has so far. `came` says how it came to each state. -/
structure Spreading where
  spread : Spread
  came : HashMap State (State × Link) := ∅
  /-- An area leads on, and nobody can list it. -/
  lost : Bool := false

/-- One more state, if it is new. -/
def Spreading.take (x : Spreading × Array State) (s t : State) (l : Link) : Spreading × Array State :=
  if x.1.spread.states.contains t then x else
    ({ x.1 with spread.states := x.1.spread.states.insert t, came := x.1.came.insert t (s, l) }, x.2.push t)

/-- The hole as a link of these two names. -/
def Hole.link (h : Hole) (w : Wire) (near far : Name) : Link := match w.given with
  | .src => ⟨h.rel, near, far, h.why⟩ | .dst => ⟨h.rel, far, near, h.why⟩

/-- One round: over the known links, and then through each hole that has a state of `front`. -/
def Spreading.round (G : Graph) (M : Members G.ledger.inGroup) (q : Query) (holes : List Hole) (goals : List State) (x : Spreading) (front : Array State) :
    Spreading × Array State :=
  let known := front.foldl (init := (x, #[])) fun x s => (G.next q s).foldl (fun x (l, t) => Spreading.take x s t l) x
  q.wires.foldl (init := known) fun x w =>
    let at_ := (front.filter (·.point == w.source)).map (·.name)
    if at_.isEmpty then x else
    let names := at_.toList
    let mine := holes.filter (·.rel == w.rel)
    let hit := Answer.memo (G.anyIn names (.ofList names) (G.byKey names)) (mine.map (·.side w.given))
    mine.foldl (init := x) fun x h =>
      let area := h.end_ w
      if x.1.spread.wide area || !hit.getD (h.side w.given) false then x else
      match at_.find? ((h.side w.given).has G.ledger.inGroup) with
      | none => x
      | some near =>
        let x := ({ x.1 with spread.areas := x.1.spread.areas.insert area }, x.2)
        let enter (x : Spreading × Array State) (n : Name) : Spreading × Array State :=
          let t : State := ⟨w.target, n⟩
          if q.skip t || !area.region.has G.ledger.inGroup n then x else Spreading.take x ⟨w.source, near⟩ t (h.link w near n)
        let x := (goals.filter (·.point == w.target)).foldl (fun x b => enter x b.name) x
        if !q.wires.any (·.source == w.target) then x else match M.region area.region with
          | some ns => ns.foldl enter x
          | none => ({ x.1 with lost := true }, x.2)

/-- The way back from a state, by how the search came there. -/
def Spreading.back (x : Spreading) : Nat → State → List (State × Link) → State × List (State × Link)
  | 0, t, r => (t, r)
  | n + 1, t, r => match x.came[t]? with
    | some (s, l) => x.back n s ((t, l) :: r)
    | none => (t, r)

inductive Met where
  /-- Nothing can lead there. -/
  | apart
  /-- This can, if the holes on it hide what they would have to. -/
  | chain (start : State) (links : List (State × Link)) (goal : State)
  /-- A group on the way has names that nobody can list. -/
  | unlisted
  deriving DecidableEq

def Spreading.rounds (G : Graph) (M : Members G.ledger.inGroup) (q : Query) (holes : List Hole) (goals : List State) : Nat → Spreading → Array State → Spreading
  | 0, x, _ => { x with lost := true }
  | n + 1, x, front => if front.isEmpty || x.lost || goals.any (x.spread.states.contains ·) then x else
    let (x, front) := x.round G M q holes goals front
    x.rounds G M q holes goals n front

/-- Whether `A` can lead to `B`. What the search says only counts if it passes a check. -/
def meet (G : Graph) (M : Members G.ledger.inGroup) (q : Query) (A B : List State) : Met :=
  let holes := G.ledger.holes q.rels
  let x : Spreading := { spread := { states := .ofList A } }
  let x := x.rounds G M q holes B (holes.length * q.wires.length + G.ledger.links.length * q.wires.length + 2) A.toArray
  match B.find? (x.spread.states.contains ·) with
  | some b =>
    let (a, r) := x.back (x.came.size + 1) b []
    if A.contains a && G.linked q holes a r b then .chain a r b else .unlisted
  | none => if !x.lost && A.all (x.spread.states.contains ·) && x.spread.closed G M q && !B.any (x.spread.has G.ledger.inGroup) then .apart else .unlisted

/-- **`apart` is a "no" in the code,** though both ends have holes: whatever they hide, nothing leads from `A` to `B`. -/
theorem meet_apart {M : Members G.ledger.inGroup} {q : Query} {A B : List State} {W : World} (hk : ∀ s ∈ A, q.skip s = false) (h : meet G M q A B = .apart)
    (ha : Accounted G.ledger q.rels W) : ∀ s ∈ A, ∀ t ∈ B, ¬ Reach q W [s] t := by
  intro s hs t ht hr
  unfold meet at h
  dsimp only at h
  split at h
  · split at h <;> cases h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      exact hc.2 t ht (Spread.closed_ok hk hc.1.1.2 hc.1.2 (Reach.canBe ha (Reach.of_mem hs hr)))
    · cases h

/-- **A chain is one:** each step is a known link or one that a hole can hide, it starts in `A`, and it ends in `B`. -/
theorem meet_chain {M : Members G.ledger.inGroup} {q : Query} {A B : List State} {a b : State} {r : List (State × Link)} (h : meet G M q A B = .chain a r b) :
    a ∈ A ∧ b ∈ B ∧ Linked q G.ledger a r b := by
  unfold meet at h
  dsimp only at h
  split at h
  · next hb =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      exact ⟨hc.1, List.mem_of_find?_eq_some hb, G.linked_ok hc.2⟩
    · cases h
  · split at h <;> cases h

/-- The two never go together: where there is a chain, no `apart` is said. -/
theorem meet_not_both {M : Members G.ledger.inGroup} {q : Query} {A B : List State} (hk : ∀ s ∈ A, q.skip s = false) (h : meet G M q A B = .apart)
    {a b : State} {r : List (State × Link)} (ha : a ∈ A) (hb : b ∈ B) : ¬ Linked q G.ledger a r b := fun hl =>
  meet_apart hk h (W := CanBe G.ledger q.rels) (fun _ h _ => h) a ha b hb (hl.reach (.here List.mem_cons_self))

/-! ### With a list of all names -/

/-- The same facts, for sources that list every name: then a name that nobody listed is in no group. -/
def Ledger.within (L : Ledger) (listed : Name → Bool) : Ledger := { L with inGroup := fun g n => L.inGroup g n && listed n }

/-- **What that takes for granted, beside `Accounted`**: each end of a true link is a listed name. -/
def Named (listed : Name → Bool) (rels : List String) (W : World) : Prop := ∀ l, W l → l.rel ∈ rels → ∀ e, listed (l.near e) = true

theorem Accounted.within {L : Ledger} {rels : List String} {W : World} {listed : Name → Bool} (ha : Accounted L rels W) (hn : Named listed rels W) :
    Accounted (L.within listed) rels W := by
  intro l hl hr
  refine (ha l hl hr).imp id fun ⟨h, hh, hc⟩ => ⟨h, hh, ?_⟩
  have side {r : Region} {n : Name} (h : r.has L.inGroup n = true) (hn : listed n = true) : r.has (L.within listed).inGroup n = true := by
    cases r <;> simp_all [Region.has, Ledger.within]
  simp only [Hole.covers, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc.1.1, side hc.1.2 (hn l hl hr .src)⟩, side hc.2 (hn l hl hr .dst)⟩

def Graph.within (G : Graph) (listed : Name → Bool) : Graph :=
  { G with ledger := G.ledger.within listed, keys_ok := fun g ks n hk h => G.keys_ok g ks n hk (Bool.and_eq_true _ _ ▸ h).1 }

/-- And then each group has a list: these names, as far as they are in it. -/
def Members.of_names (G : Graph) (names : List Name) (listed : Name → Bool) (h : ∀ n, listed n = true → n ∈ names) : Members (G.within listed).ledger.inGroup where
  of g := some (names.filter ((G.within listed).ledger.inGroup g))
  all := by
    intro k ns n hk hn
    cases hk
    exact List.mem_filter.2 ⟨h n (Bool.and_eq_true _ _ ▸ hn).2, hn⟩

/-- info: 'Mitos.meet_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_apart
/-- info: 'Mitos.meet_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_chain
/-- info: 'Mitos.Spread.closed_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spread.closed_eq_once

end Mitos
