module

public import Mitos.Walk

@[expose] public section

/-!
# The answer: found by any search, accepted by a small check

The check looks at one number per state. That proves that nothing is missing and that the ways are shortest.
-/

namespace Mitos
open Std

/-- How far a state is, and the hop that leads there on a shortest way. -/
structure Mark where
  depth : Nat
  parent : Option (State × Link) := none

abbrev Marks := HashMap State Mark
abbrev Index := HashMap (String × End × Name) (List Link)

def Index.look (I : Index) (k : String × End × Name) : List Link := I.getD k []

def Index.put (e : End) (I : Index) (l : Link) : Index :=
  let k := (l.rel, e, l.near e)
  I.insert k (l :: I.look k)

def index (ls : List Link) : Index := ls.foldr (fun l I => Index.put .dst (Index.put .src I l) l) ∅

theorem mem_look_put {I : Index} {e : End} {l x : Link} {k} :
    x ∈ (Index.put e I l).look k ↔ (x = l ∧ k = (l.rel, e, l.near e)) ∨ x ∈ I.look k := by
  simp only [Index.put, Index.look, HashMap.getD_insert, beq_iff_eq]
  split
  · next h => subst h; simp
  · next h => simp only [show ¬ k = _ from fun h' => h h'.symm, and_false, false_or]

theorem mem_look {ls : List Link} {x : Link} {r : String} {e : End} {n : Name} :
    x ∈ (index ls).look (r, e, n) ↔ x ∈ ls ∧ x.rel = r ∧ x.near e = n := by
  induction ls with
  | nil => simp [index, Index.look]
  | cons l ls ih =>
    simp only [index, List.foldr_cons] at ih ⊢
    simp only [mem_look_put, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inr h, h'⟩
    · rintro ⟨rfl | h, h₁, h₂⟩
      · cases e
        · exact .inr (.inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩)
        · exact .inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩
      · exact .inr (.inr ⟨h, h₁, h₂⟩)

/-- A ledger made ready once, for any number of questions. -/
structure Graph where
  ledger : Ledger
  idx : Index
  set : HashSet Link
  idx_ok : idx = index ledger.links
  set_ok : set = HashSet.ofList ledger.links

def Graph.of (L : Ledger) : Graph := ⟨L, index L.links, HashSet.ofList L.links, rfl, rfl⟩

def Graph.next (G : Graph) (q : Query) (s : State) : List (Link × State) :=
  (q.wires.filter (·.source == s.point)).flatMap fun w =>
    (G.idx.look (w.rel, w.given, s.name)).filterMap fun l =>
      let t : State := ⟨w.target, l.far w.given⟩
      if q.skip t then none else some (l, t)

theorem Graph.mem_next {G : Graph} {q s t l} :
    (l, t) ∈ G.next q s ↔ l ∈ G.ledger.links ∧ Takes q s t l := by
  simp only [Graph.next, G.idx_ok, List.mem_flatMap, List.mem_filter, List.mem_filterMap, mem_look, Takes, beq_iff_eq]
  constructor
  · rintro ⟨w, ⟨hw, hp⟩, x, ⟨hl, hr, hn⟩, h⟩
    split at h
    · cases h
    · next hk => cases h; exact ⟨hl, by simpa using hk, w, hw, hp, hr, hn, rfl⟩
  · rintro ⟨hl, hk, w, hw, hp, hr, hn, rfl⟩
    exact ⟨w, ⟨hw, hp⟩, l, ⟨hl, hr, hn⟩, by simp [hk]⟩

/-- Each start is marked 0. -/
def rooted (starts : List State) (m : Marks) : Bool := starts.all fun s => m[s]?.any (·.depth == 0)

/-- Each mark is a start, or one true hop after a mark that is one nearer. -/
def grounded (G : Graph) (q : Query) (starts : List State) (m : Marks) : Bool :=
  m.toList.all fun (t, k) => match k.parent with
    | none => k.depth == 0 && starts.contains t
    | some (s, l) => G.set.contains l && decide (Takes q s t l) && m[s]?.any (·.depth + 1 == k.depth)

/-- Each hop from a mark ends at a mark that is at most one further. -/
def closed (G : Graph) (q : Query) (m : Marks) : Bool :=
  m.toList.all fun (s, k) => (G.next q s).all fun (_, t) => m[t]?.any (·.depth ≤ k.depth + 1)

/-- An answer is marks that passed the check. -/
structure Answer (G : Graph) (q : Query) (starts : List State) where
  marks : Marks
  ok : (rooted starts marks && grounded G q starts marks && closed G q marks) = true

/-- One hop to a state. If it is new, it gets its mark and waits for the next round. -/
def visit (d : Nat) (s : State) : Marks × Array State → Link × State → Marks × Array State
  | (m, new), (l, t) => if m.contains t then (m, new) else (m.insert t ⟨d, some (s, l)⟩, new.push t)

/-- One round: all hops from the states of `front`, which are the ones at depth `d`. -/
def round (G : Graph) (q : Query) (d : Nat) (front : Array State) (m : Marks) : Marks × Array State :=
  front.foldl (fun acc s => (G.next q s).foldl (visit (d + 1) s) acc) (m, #[])

/-- Round after round, until one finds nothing new. The first number is how many rounds are left. -/
def rounds (G : Graph) (q : Query) : Nat → Nat → Array State → Marks → Marks
  | 0, _, _, m => m
  | n + 1, d, front, m => if front.isEmpty then m else
    let (m, new) := round G q d front m
    rounds G q n (d + 1) new m

/-- Breadth first. A state that is not a start is the target of a wire with the far end of a link, so there are at most
`wires * links` of them, and each round but the last one finds one. -/
def search (G : Graph) (q : Query) (starts : List State) : Marks :=
  rounds G q (q.wires.length * G.ledger.links.length + 1) 0 starts.toArray (starts.foldl (fun m s => m.insert s ⟨0, none⟩) ∅)

/-- It is never `none`: see `ask_isSome` in `Mitos.Search`. The check runs all the same, so no answer rests on that proof. -/
def ask (G : Graph) (q : Query) (starts : List State) : Option (Answer G q starts) :=
  let m := search G q starts
  if h : (rooted starts m && grounded G q starts m && closed G q m) = true then some ⟨m, h⟩ else none

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

def states : List State := a.marks.toList.map (·.1)

/-- The relations that the walk followed. Only these have to be read. -/
def rels : List String :=
  let ss := a.states
  ((q.wires.filter fun w => ss.any (·.point == w.source)).map (·.rel)).eraseDups

/-- The holes that a lookup of this answer falls into. -/
def holes : List Hole :=
  let ss := a.states
  (G.ledger.holes a.rels).filter fun h => q.wires.any fun w => w.rel == h.rel &&
    ss.any fun s => w.source == s.point && (h.side w.given).has G.ledger.inGroup s.name

/-! A real project has 28,000 holes and 900 states, but only 1,100 groups. So the program looks at each group once. -/

/-- `f` at each of `ks`, worked out once. -/
def memo {α β : Type} [BEq α] [Hashable α] (f : α → β) (ks : List α) : HashMap α β :=
  ks.foldl (fun m k => if m.contains k then m else m.insert k (f k)) ∅

/-- `f k`, from the table if it is there. -/
def fromTable {α β : Type} [BEq α] [Hashable α] (f : α → β) (m : HashMap α β) (k : α) : β :=
  match m[k]? with
  | some v => v
  | none => f k

theorem fromTable_memo {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (f : α → β) (ks : List α) :
    fromTable f (memo f ks) = f := by
  suffices h : ∀ m : HashMap α β, (∀ (k : α) (v : β), m[k]? = some v → v = f k) → ∀ (k : α) (v : β),
      (ks.foldl (fun m k => if m.contains k then m else m.insert k (f k)) m)[k]? = some v → v = f k by
    funext k; unfold fromTable; split
    · next v hv => exact h ∅ (by simp) k v hv
    · rfl
  induction ks with
  | nil => exact fun m hm => hm
  | cons x xs ih =>
    intro m hm
    refine ih _ fun k v hk => ?_
    dsimp only at hk
    split at hk
    · exact hm k v hk
    · rw [HashMap.getElem?_insert] at hk; split at hk
      · next e => cases eq_of_beq e; cases hk; rfl
      · exact hm k v hk

/-- `holes`, with a table of the regions for each wire. -/
def holesOnce : List Hole :=
  let hs := G.ledger.holes a.rels
  let names := fun p : String => (a.states.filter (p == ·.point)).map (·.name)
  let tables := q.wires.map fun w =>
    let ns := names w.source
    let f := fun r : Region => ns.any (r.has G.ledger.inGroup)
    (w, fromTable f (memo f ((hs.filter (w.rel == ·.rel)).map (·.side w.given))))
  hs.filter fun h => tables.any fun (w, f) => w.rel == h.rel && f (h.side w.given)

/-- The program runs `holesOnce`, and what is proved of `holes` holds for it. -/
@[csimp] theorem holes_eq_once : @holes = @holesOnce := by
  funext G q starts a
  simp only [holes, holesOnce, fromTable_memo, List.any_map, List.any_filter, Function.comp_def]

/-- info: 'Mitos.Answer.holes_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holes_eq_once

def complete : Bool := a.holes.isEmpty

/-- What a complete answer has to trust. -/
def given : List Part := G.ledger.given a.rels

private theorem parts : rooted starts a.marks = true ∧ grounded G q starts a.marks = true ∧ closed G q a.marks = true := by
  have := a.ok; simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2, this.2⟩

theorem mem_states {s : State} : s ∈ a.states ↔ ∃ k, a.marks[s]? = some k := by
  simp only [states, List.mem_map]
  constructor
  · rintro ⟨⟨t, k⟩, h, rfl⟩; exact ⟨k, HashMap.mem_toList_iff_getElem?_eq_some.1 h⟩
  · rintro ⟨k, h⟩; exact ⟨(s, k), HashMap.mem_toList_iff_getElem?_eq_some.2 h, rfl⟩

theorem followed {s t : State} {l : Link} (hs : s ∈ a.states) (h : Takes q s t l) : l.rel ∈ a.rels := by
  obtain ⟨-, w, hw, hp, hr, -⟩ := h
  exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, List.any_eq_true.2 ⟨s, hs, by simp [hp]⟩⟩, hr.symm⟩)

theorem rels_sub : ∀ r ∈ a.rels, r ∈ q.rels := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hr)
  exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, (List.mem_filter.1 hw).1, rfl⟩)

/-- What the check says about one mark. -/
theorem mark {t : State} {k : Mark} (h : a.marks[t]? = some k) : (k.depth = 0 ∧ t ∈ starts) ∨
    ∃ s l, k.parent = some (s, l) ∧ l ∈ G.ledger.links ∧ Takes q s t l ∧ ∃ ks, a.marks[s]? = some ks ∧ ks.depth + 1 = k.depth := by
  have := List.all_eq_true.1 a.parts.2.1 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h)
  dsimp only at this
  split at this
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this; exact .inl this
  · next s l hp =>
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, decide_eq_true_eq, G.set_ok, HashSet.contains_ofList,
      List.contains_iff_mem] at this
    obtain ⟨⟨hl, ht⟩, ks, hs, hd⟩ := this
    exact .inr ⟨s, l, hp, hl, ht, ks, hs, hd⟩

/-- The links on the ways of an answer are links of the ledger. -/
theorem parent_mem {t s : State} {k : Mark} {l : Link} (h : a.marks[t]? = some k) (hp : k.parent = some (s, l)) :
    l ∈ G.ledger.links := by
  have := List.all_eq_true.1 a.parts.2.1 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h)
  simp only [hp, Bool.and_eq_true, G.set_ok, HashSet.contains_ofList, List.contains_iff_mem] at this
  exact this.1.1

/-- **Sound.** What is marked is reached, in as many links as the mark says, as soon as those links are true. -/
theorem sound (hW : ∀ (t : State) (k : Mark) s l, a.marks[t]? = some k → k.parent = some (s, l) → W l)
    {t : State} {k : Mark} (h : a.marks[t]? = some k) : ReachIn q W starts k.depth t := by
  obtain ⟨n, hn⟩ : ∃ n, k.depth = n := ⟨_, rfl⟩
  induction n generalizing t k with
  | zero =>
    rcases a.mark h with ⟨-, hs⟩ | ⟨_, _, -, -, -, _, -, hd⟩
    · rw [hn]; exact .here hs
    · omega
  | succ n ih =>
    rcases a.mark h with ⟨h0, -⟩ | ⟨s, l, hp, -, ht, ks, hs, hd⟩
    · omega
    · rw [← hd]; exact .hop (ih hs (by omega)) (hW t k s l h hp) ht

/-- A hole-free answer has each true link that a walk can take from its states. -/
theorem has_link (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {s t : State} {l : Link}
    (hs : s ∈ a.states) (hl : W l) (ht : Takes q s t l) : l ∈ G.ledger.links := by
  refine (ha l hl (a.followed hs ht)).resolve_right ?_
  rintro ⟨h, hh, hv⟩
  obtain ⟨-, w, hw, hp, hr, hn, -⟩ := ht
  simp only [complete, holes, List.isEmpty_iff, List.filter_eq_nil_iff] at hc
  simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
  refine hc h hh (List.any_eq_true.2 ⟨w, hw, ?_⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨(hv.1.1.trans hr).symm, s, hs, hp, ?_⟩
  cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]

private theorem least' (hW : ∀ {s t l}, s ∈ a.states → W l → Takes q s t l → l ∈ G.ledger.links) {n : Nat} {t : State}
    (r : ReachIn q W starts n t) : ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n := by
  induction r with
  | here hs =>
    have := List.all_eq_true.1 a.parts.1 _ hs
    simp only [Option.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, h, hd⟩ := this; exact ⟨k, h, by omega⟩
  | @hop n s t l _ hl ht ih =>
    obtain ⟨k, h, hd⟩ := ih
    have hm := hW (a.mem_states.2 ⟨k, h⟩) hl ht
    have := List.all_eq_true.1 (List.all_eq_true.1 a.parts.2.2 _ (HashMap.mem_toList_iff_getElem?_eq_some.2 h))
      (l, t) (G.mem_next.2 ⟨hm, ht⟩)
    simp only [Option.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨kt, h', hd'⟩ := this; exact ⟨kt, h', by omega⟩

/-- **Nearest.** No known way to a state is shorter than its mark says, with holes or without. -/
theorem least {n : Nat} {t : State} (r : ReachIn q (· ∈ G.ledger.links) starts n t) :
    ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n := a.least' (fun _ h _ => h) r

/-- **Complete.** Each way through the code ends at a mark that is not further than the way is long. -/
theorem all (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {n : Nat} {t : State}
    (r : ReachIn q W starts n t) : ∃ k, a.marks[t]? = some k ∧ k.depth ≤ n :=
  a.least' (fun hs hl ht => a.has_link hc ha hs hl ht) r

/-- What a hole-free answer lacks, the code lacks. For "unused", "never" and "there is no way around". -/
theorem not_reached (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {t : State} (h : t ∉ a.states) :
    ¬ Reach q W starts t := fun ⟨_, r⟩ =>
  h (a.mem_states.2 ((a.all hc ha r).imp fun _ x => x.1))

/-- **From the readers to the answer.** If each part that the answer names tells the truth about its unit, then what a
complete answer lacks, no unit of the code has. Nothing is asked about a part that is not named. -/
theorem true_of_given (hc : a.complete = true) (W : String → World)
    (ht : ∀ p ∈ a.given, p.True G.ledger.inGroup (W p.unit)) {t : State} (h : t ∉ a.states) :
    ¬ Reach q (fun l => ∃ u ∈ G.ledger.units, W u l) starts t :=
  a.not_reached hc (G.ledger.accounted _ W ht) h

/-- A dead end of a hole-free answer is one in the code: "no check reads this file". -/
theorem dead_end (hc : a.complete = true) (ha : Accounted G.ledger a.rels W) {s : State} (hs : s ∈ a.states)
    (h : G.next q s = []) : ∀ t l, W l → ¬ Takes q s t l := fun t l hl ht => by
  have := (G.mem_next (q := q)).2 ⟨a.has_link hc ha hs hl ht, ht⟩
  simp [h] at this

/-! ### `complete` is exact -/

private theorem fresh (ls : List Link) : ∃ n, ∀ l ∈ ls, l.at_.length < n := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons l ls ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (l.at_.length + 1), ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, fun x hx => by have := hn x hx; omega⟩

/-- Each side of each hole has a name. A hole without one hides nothing. -/
def Solid (L : Ledger) (rels : List String) : Prop := ∀ h ∈ L.holes rels, ∀ e, ∃ n, (h.side e).has L.inGroup n = true

/-- **A named hole matters.** For each one, the readers' words allow a link, not in the ledger, that the walk would
take from a state of the answer. -/
theorem hole_matters (hk : ∀ x, q.skip x = false) (hS : Solid G.ledger a.rels) {h : Hole} (hh : h ∈ a.holes) :
    ∃ s ∈ a.states, ∃ t l, l ∉ G.ledger.links ∧ Takes q s t l ∧
      Accounted G.ledger a.rels (fun x => x ∈ G.ledger.links ∨ x = l) := by
  simp only [holes, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hh, w, hw, hr, s, hs, hp, hn⟩ := hh
  obtain ⟨m, hm⟩ := hS h hh w.given.other
  obtain ⟨n, hf⟩ := fresh G.ledger.links
  let l : Link := ⟨w.rel, if w.back then m else s.name, if w.back then s.name else m, String.ofList (List.replicate n 'x')⟩
  have hnear : l.near w.given = s.name := by cases hb : w.back <;> simp [l, Wire.given, Link.near, hb]
  have hcov : h.covers G.ledger.inGroup l = true := by
    cases hb : w.back <;> simp_all [l, Wire.given, End.other, Hole.side, Hole.covers]
  refine ⟨s, hs, ⟨w.target, l.far w.given⟩, l, fun hm => ?_, ⟨hk _, w, hw, hp, rfl, hnear, rfl⟩, ?_⟩
  · have := hf l hm; simp [l] at this
  · rintro x (hx | rfl) -
    · exact .inl hx
    · exact .inr ⟨h, hh, hcov⟩

/-- **Exact.** An answer is complete when, and only when, no code that fits the ledger has another link to take. -/
theorem complete_iff (hk : ∀ x, q.skip x = false) (hS : Solid G.ledger a.rels) :
    a.complete = true ↔
      ∀ W, Accounted G.ledger a.rels W → ∀ s ∈ a.states, ∀ t l, W l → Takes q s t l → l ∈ G.ledger.links := by
  refine ⟨fun hc W ha s hs t l hl ht => a.has_link hc ha hs hl ht, fun H => ?_⟩
  simp only [complete, List.isEmpty_iff]
  refine List.eq_nil_iff_forall_not_mem.2 fun h hh => ?_
  obtain ⟨s, hs, t, l, hn, ht, ha⟩ := a.hole_matters hk hS hh
  exact hn (H _ ha s hs t l (.inr rfl) ht)

end Answer
end Mitos
