module

public import Mitos.Sound

@[expose] public section

/-!
# One step: who uses a thing directly, from one part of the code

First come the things that count as one, found by a question of their own, such as a method and the interface that it is
behind. Then comes one step from each of them. A part of the code is a set of names. All that is known of it is `scope`:
whether a region can have a name of it. So a hole that only has names from elsewhere opens nothing.
-/

namespace Mitos

/-- The same graph with more holes. -/
def Graph.more (G : Graph) (p : Part) (h : p.links = []) : Graph :=
  { G with
    ledger := { G.ledger with parts := p :: G.ledger.parts }
    idx_ok := by simp [Ledger.links, h, G.idx_ok]
    keys_ok := G.keys_ok }

/-- What the readers say of the real groups holds for the wider ones that the program knows. -/
theorem Accounted.widen {L : Ledger} {real : Groups} {rels : List String} {W : World} (hg : ∀ g n, real g n = true → L.inGroup g n = true)
    (h : Accounted { L with inGroup := real } rels W) : Accounted L rels W := by
  have wide : ∀ (r : Region) n, r.has real n = true → r.has L.inGroup n = true := fun r n h => by
    cases r <;> simp_all [Region.has]
  refine fun l hl hr => (h l hl hr).imp id fun ⟨o, ho, hv⟩ => ⟨o, ho, ?_⟩
  simp only [Hole.covers, Bool.and_eq_true] at hv ⊢; exact ⟨⟨hv.1.1, wide _ _ hv.1.2⟩, wide _ _ hv.2⟩

namespace Answer
variable {G : Graph} {same : Query} {starts : List State} (a : Answer G same starts) (q : Query) (scope : Region → Bool)

/-- Each step of `q` from a state of the answer to a name that can be in the scope. -/
def steps : List (State × Link × State) :=
  a.states.flatMap fun s => ((G.next q s).filter fun x => scope (.name x.2.name)).map fun x => (s, x.1, x.2)

/-- The holes that can hide such a step. -/
def stepHoles : List Hole :=
  let ss := a.states
  (G.ledger.holes q.rels).filter fun h => q.wires.any fun w => w.rel == h.rel && scope (h.side w.given.other) &&
    ss.any fun s => w.source == s.point && (h.side w.given).has G.ledger.inGroup s.name

/-- `stepHoles`, with each region looked at once for each wire, as in `holesOnce`. -/
def stepHolesOnce : List Hole :=
  let hs := G.ledger.holes q.rels
  let names := fun p : String => (a.states.filter (p == ·.point)).map (·.name)
  let tables := q.wires.map fun w =>
    let ns := names w.source
    let f := G.anyIn ns (.ofList ns) (G.byKey ns)
    let own := hs.filter (w.rel == ·.rel)
    (w, fromTable f (memo f (own.map (·.side w.given))), fromTable scope (memo scope (own.map (·.side w.given.other))))
  hs.filter fun h => tables.any fun (w, f, g) => w.rel == h.rel && g (h.side w.given.other) && f (h.side w.given)

/-- The program runs `stepHolesOnce`, and what is proved of `stepHoles` holds for it. -/
@[csimp] theorem stepHoles_eq_once : @stepHoles = @stepHolesOnce := by
  funext G same starts a q scope
  simp only [stepHoles, stepHolesOnce, G.anyIn_eq, fromTable_memo, List.any_map, List.any_filter, Function.comp_def]

/-- What can be missing: a thing that counts as one of them, or a step. -/
def directHoles : List Hole := a.holes ++ a.stepHoles q scope

/-- **No step is missing.** `In` is the names that are really in the part of the code, and `real` those that are really in
each group. The program knows both only from outside: a group and the scope can have more names than the real ones, and
never less. If the readers tell the truth about the real groups, then each true step from one of the things to a name of
`In` is listed. -/
theorem steps_all {W : World} {real : Groups} {In : Name → Prop}
    (hc : a.directHoles q scope = []) (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : Accounted { G.ledger with inGroup := real } (same.rels ++ q.rels) W)
    {s t : State} {l : Link} (hr : Reach same W starts s) (hl : W l) (hT : Takes q s t l) (hn : In t.name) :
    (s, l, t) ∈ a.steps q scope := by
  obtain ⟨hc, hd⟩ := List.append_eq_nil_iff.1 hc
  have wide : ∀ (r : Region) n, r.has real n = true → r.has G.ledger.inGroup n = true := fun r n h => by
    cases r <;> simp_all [Region.has]
  -- What the readers say of the real groups holds for the wider ones too.
  have hA : Accounted G.ledger a.rels W := fun l hl h =>
    (ht.mono (fun r hr => List.mem_append_left _ (a.rels_sub r hr)) l hl h).imp id fun ⟨o, ho, hv⟩ => ⟨o, ho, by
      simp only [Hole.covers, Bool.and_eq_true] at hv ⊢; exact ⟨⟨hv.1.1, wide _ _ hv.1.2⟩, wide _ _ hv.2⟩⟩
  have hm : s ∈ a.states := Classical.byContradiction fun h => a.not_reached (by simp [complete, hc]) hA h hr
  have hrel : l.rel ∈ q.rels := by
    obtain ⟨-, w, hw, -, hr, -⟩ := hT
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, hw, hr.symm⟩)
  have known : l ∈ G.ledger.links := by
    refine (ht.mono (fun r hr => List.mem_append_right _ hr) l hl hrel).resolve_right ?_
    rintro ⟨h, hh, hv⟩
    obtain ⟨-, w, hw, hp, hr, hnear, rfl⟩ := hT
    simp only [stepHoles, List.filter_eq_nil_iff] at hd
    simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
    refine hd h hh (List.any_eq_true.2 ⟨w, hw, ?_⟩)
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
    refine ⟨⟨(hv.1.1.trans hr).symm, hs _ _ hn ?_⟩, s, hm, hp, wide _ _ ?_⟩ <;>
      cases hb : w.back <;> simp_all [Wire.given, End.other, Hole.side, Link.near, Link.far]
  refine List.mem_flatMap.2 ⟨s, hm, List.mem_map.2 ⟨(l, t), List.mem_filter.2 ⟨G.mem_next.2 ⟨known, hT⟩, ?_⟩, rfl⟩⟩
  exact hs (.name t.name) _ hn (by simp [Region.has])

/-- **From the readers to the list**, as `true_of_given` for a whole answer: only the parts that read one of these
relations have to tell the truth. -/
theorem steps_of_given {W : String → World} {real : Groups} {In : Name → Prop}
    (hc : a.directHoles q scope = []) (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : ∀ p ∈ G.ledger.given (same.rels ++ q.rels), p.True real (W p.unit))
    {s t : State} {l : Link} (hr : Reach same (fun l => ∃ u ∈ G.ledger.units, W u l) starts s)
    (hl : ∃ u ∈ G.ledger.units, W u l) (hT : Takes q s t l) (hn : In t.name) : (s, l, t) ∈ a.steps q scope :=
  a.steps_all q scope hc hg hs (Ledger.accounted { G.ledger with inGroup := real } _ W ht) hr hl hT hn

/-- The same in two questions, one after the other: `start` is asked first, and `same` goes on from all that it came to. So the things that count
as one can be those of a way that turns once. -/
theorem steps_after {first : Query} {starts : List State} (a₀ : Answer G first starts) (a : Answer G same a₀.states)
    {W : String → World} {real : Groups} {In : Name → Prop}
    (hc : a₀.holes ++ a.directHoles q scope = []) (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : ∀ p ∈ G.ledger.given (first.rels ++ (same.rels ++ q.rels)), p.True real (W p.unit))
    {m s t : State} {l : Link} (hm : Reach first (fun l => ∃ u ∈ G.ledger.units, W u l) starts m)
    (hr : Reach same (fun l => ∃ u ∈ G.ledger.units, W u l) [m] s)
    (hl : ∃ u ∈ G.ledger.units, W u l) (hT : Takes q s t l) (hn : In t.name) : (s, l, t) ∈ a.steps q scope := by
  obtain ⟨h₀, hc⟩ := List.append_eq_nil_iff.1 hc
  have hA := Ledger.accounted { G.ledger with inGroup := real } _ W ht
  have hm : m ∈ a₀.states := Classical.byContradiction fun h =>
    a₀.not_reached (by simp [complete, h₀]) ((hA.mono fun r hr => List.mem_append_left _ (a₀.rels_sub r hr)).widen hg) h hm
  exact a.steps_all q scope hc hg hs (hA.mono fun r hr => List.mem_append_right _ hr) (.of_mem hm hr) hl hT hn

/-- A name is in an answer exactly if known links lead there. So two answers to one question have the same names, whoever looked. -/
theorem mem_states_iff {starts : List State} (a : Answer G q starts) {t : State} : t ∈ a.states ↔ Reach q (· ∈ G.ledger.links) starts t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := a.mem_states.1 h
    exact ⟨_, a.sound (fun _ _ _ _ h hp => a.parent_mem h hp) hk⟩
  · rintro ⟨n, r⟩
    exact a.mem_states.2 ((a.least r).imp fun _ h => h.1)

theorem mem_steps {s t : State} {l : Link} : (s, l, t) ∈ a.steps q scope ↔
    s ∈ a.states ∧ l ∈ G.ledger.links ∧ Takes q s t l ∧ scope (.name t.name) = true := by
  simp only [steps, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨_, hs, _, _, ⟨hn, hc⟩, rfl, rfl, rfl⟩; exact ⟨hs, (G.mem_next.1 hn).1, (G.mem_next.1 hn).2, hc⟩
  · rintro ⟨hs, hl, hT, hc⟩; exact ⟨s, hs, l, t, ⟨G.mem_next.2 ⟨hl, hT⟩, hc⟩, rfl, rfl, rfl⟩

/-- info: 'Mitos.Answer.stepHoles_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepHoles_eq_once
/-- info: 'Mitos.Answer.steps_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_after
/-- info: 'Mitos.Answer.steps_of_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_of_given

end Answer
end Mitos
