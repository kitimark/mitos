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
variable {G : Graph} {same : Query} {starts : List State} (a : Answer G same starts) (q : Query) (scope : Region → Bool) {W : World}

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

/-- The holes at a state of an answer that can hide this link. -/
theorem link_or_hole (ha : Accounted G.ledger a.rels W) {s t : State} {l : Link} (hs : s ∈ a.states) (hl : W l) (ht : Takes same s t l) :
    l ∈ G.ledger.links ∨ ∃ h ∈ a.holes, h.covers G.ledger.inGroup l = true := by
  refine (ha l hl (a.followed hs ht)).imp id ?_
  rintro ⟨h, hh, hv⟩
  refine ⟨h, ?_, hv⟩
  obtain ⟨-, w, hw, hp, hr, hn, -⟩ := ht
  simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
  refine List.mem_filter.2 ⟨hh, List.any_eq_true.2 ⟨w, hw, ?_⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨(hv.1.1.trans hr).symm, s, hs, hp, ?_⟩
  cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]

/-- **Behind a hole.** If the code reaches `t` and the answer lacks it, then a true link that nobody found leaves the answer under a hole that the answer
names. It holds for each answer, also for one that is open. -/
theorem behind (ha : Accounted G.ledger a.rels W) {t : State} (r : Reach same W starts t) (h : t ∉ a.states) :
    ∃ s ∈ a.states, ∃ l u, W l ∧ l ∉ G.ledger.links ∧ Takes same s u l ∧ ∃ o ∈ a.holes, o.covers G.ledger.inGroup l = true := by
  obtain ⟨n, r⟩ := r
  induction r with
  | here hs => exact absurd (a.mem_states_iff.2 (.here hs)) h
  | @hop n s t l _ hl ht ih =>
    by_cases hs : s ∈ a.states
    · by_cases hm : l ∈ G.ledger.links
      · exact absurd (a.mem_states_iff.2 ((a.mem_states_iff.1 hs).hop hm ht)) h
      · exact ⟨s, hs, l, t, hl, hm, ht, (a.link_or_hole ha hs hl ht).resolve_left hm⟩
    · exact ih hs

/-- **Each true step is listed, or a hole that the answer names hides a true link.** `In` is the names that are really in the part of the code, and `real`
those that are really in each group. The program knows both only from outside: a group and the scope can have more names than the real ones, and never less.
If the readers tell the truth about the real groups, then a true step from one of the things to a name of `In` is listed. -/
theorem steps_or {real : Groups} {In : Name → Prop}
    (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : Accounted { G.ledger with inGroup := real } (same.rels ++ q.rels) W)
    {s t : State} {l : Link} (hr : Reach same W starts s) (hl : W l) (hT : Takes q s t l) (hn : In t.name) :
    (s, l, t) ∈ a.steps q scope ∨ ∃ o ∈ a.directHoles q scope, ∃ x, W x ∧ x ∉ G.ledger.links ∧ o.covers G.ledger.inGroup x = true := by
  have hA : Accounted G.ledger a.rels W := (ht.mono fun r hr => List.mem_append_left _ (a.rels_sub r hr)).widen hg
  by_cases hm : s ∈ a.states
  case neg =>
    obtain ⟨_, _, x, _, hx, hk, _, o, ho, hc⟩ := a.behind hA hr hm
    exact .inr ⟨o, List.mem_append_left _ ho, x, hx, hk, hc⟩
  have hrel : l.rel ∈ q.rels := by
    obtain ⟨-, w, hw, -, hr, -⟩ := hT
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨w, hw, hr.symm⟩)
  by_cases known : l ∈ G.ledger.links
  · exact .inl (a.mem_steps q scope |>.2 ⟨hm, known, hT, hs (.name t.name) _ hn (by simp [Region.has])⟩)
  obtain ⟨h, hh, hv⟩ := (ht.mono (fun r hr => List.mem_append_right _ hr) l hl hrel).resolve_left known
  have wide : ∀ (r : Region) n, r.has real n = true → r.has G.ledger.inGroup n = true := fun r n h => by
    cases r <;> simp_all [Region.has]
  simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv
  refine .inr ⟨h, List.mem_append_right _ (List.mem_filter.2 ⟨hh, ?_⟩), l, hl, known, by simp [Hole.covers, hv.1.1, wide _ _ hv.1.2, wide _ _ hv.2]⟩
  obtain ⟨-, w, hw, hp, hr, hnear, rfl⟩ := hT
  refine List.any_eq_true.2 ⟨w, hw, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨⟨(hv.1.1.trans hr).symm, hs _ _ hn ?_⟩, s, hm, hp, wide _ _ ?_⟩ <;>
    cases hb : w.back <;> simp_all [Wire.given, End.other, Hole.side, Link.near, Link.far]

/-- The same in two questions, one after the other: `start` is asked first, and `same` goes on from all that it came to. So the things that count
as one can be those of a way that turns once. Only the parts that read one of these relations have to tell the truth. -/
theorem steps_after_or {first : Query} {starts : List State} (a₀ : Answer G first starts) (a : Answer G same a₀.states)
    {W : String → World} {real : Groups} {In : Name → Prop}
    (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : ∀ p ∈ G.ledger.given (first.rels ++ (same.rels ++ q.rels)), p.True real (W p.unit))
    {m s t : State} {l : Link} (hm : Reach first (fun l => ∃ u ∈ G.ledger.units, W u l) starts m)
    (hr : Reach same (fun l => ∃ u ∈ G.ledger.units, W u l) [m] s)
    (hl : ∃ u ∈ G.ledger.units, W u l) (hT : Takes q s t l) (hn : In t.name) :
    (s, l, t) ∈ a.steps q scope ∨
      ∃ o ∈ a₀.holes ++ a.directHoles q scope, ∃ x, (∃ u ∈ G.ledger.units, W u x) ∧ x ∉ G.ledger.links ∧ o.covers G.ledger.inGroup x = true := by
  have hA := Ledger.accounted { G.ledger with inGroup := real } _ W ht
  by_cases h : m ∈ a₀.states
  · exact (a.steps_or q scope hg hs (hA.mono fun r hr => List.mem_append_right _ hr) (.of_mem h hr) hl hT hn).imp id
      fun ⟨o, ho, h⟩ => ⟨o, List.mem_append_right _ ho, h⟩
  · obtain ⟨_, _, x, _, hx, hk, _, o, ho, hc⟩ := a₀.behind ((hA.mono fun r hr => List.mem_append_left _ (a₀.rels_sub r hr)).widen hg) hm h
    exact .inr ⟨o, List.mem_append_left _ ho, x, hx, hk, hc⟩

/-- **No step is missing**, if the answer names no hole. -/
theorem steps_after {first : Query} {starts : List State} (a₀ : Answer G first starts) (a : Answer G same a₀.states)
    {W : String → World} {real : Groups} {In : Name → Prop}
    (hc : a₀.holes ++ a.directHoles q scope = []) (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : ∀ p ∈ G.ledger.given (first.rels ++ (same.rels ++ q.rels)), p.True real (W p.unit))
    {m s t : State} {l : Link} (hm : Reach first (fun l => ∃ u ∈ G.ledger.units, W u l) starts m)
    (hr : Reach same (fun l => ∃ u ∈ G.ledger.units, W u l) [m] s)
    (hl : ∃ u ∈ G.ledger.units, W u l) (hT : Takes q s t l) (hn : In t.name) : (s, l, t) ∈ a.steps q scope :=
  (steps_after_or q scope a₀ a hg hs ht hm hr hl hT hn).resolve_right (by simp [hc])

/-- **From the readers to the list**, as `true_of_given` for a whole answer: only the parts that read one of these
relations have to tell the truth. -/
theorem steps_of_given {W : String → World} {real : Groups} {In : Name → Prop}
    (hc : a.directHoles q scope = []) (hg : ∀ g n, real g n = true → G.ledger.inGroup g n = true)
    (hs : ∀ r n, In n → r.has real n = true → scope r = true)
    (ht : ∀ p ∈ G.ledger.given (same.rels ++ q.rels), p.True real (W p.unit))
    {s t : State} {l : Link} (hr : Reach same (fun l => ∃ u ∈ G.ledger.units, W u l) starts s)
    (hl : ∃ u ∈ G.ledger.units, W u l) (hT : Takes q s t l) (hn : In t.name) : (s, l, t) ∈ a.steps q scope :=
  (a.steps_or q scope hg hs (Ledger.accounted { G.ledger with inGroup := real } _ W ht) hr hl hT hn).resolve_right (by simp [hc])

/-- info: 'Mitos.Answer.stepHoles_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepHoles_eq_once
/-- info: 'Mitos.Answer.steps_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_after
/-- info: 'Mitos.Answer.steps_of_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_of_given

end Answer
end Mitos
