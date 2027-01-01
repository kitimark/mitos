module

public import Ir.Found

public section

/-! # What the functions of a library do, written in the same steps

A model is data. It says which object a call makes, and what gets into its fields. A reader knows nothing of it. A person reads each row and compares it with the library.
-/

namespace Ir

inductive Src where
  | arg (i : Nat)
  | each (i : Nat)                       -- each element of a list
  | of (i : Nat) (field : String)        -- this field of each element of a list
  | its (i : Nat) (field : String)       -- this field of an object
  | text (s : String)
  | join (i : Nat) (field : String) (j : Nat)   -- the text in this field of an object, and then the text in an argument
  deriving Repr

structure Model where
  callee : String
  fields : List (String × Src)
  deriving Repr

/-- The steps in place of the call. All names are new, except for the result. -/
@[expose] def Model.steps (m : Model) (c : Call) : List Step :=
  match c.outs[0]? with
  | none => []
  | some d =>
    let o := d.sub " made"
    .is d (.obj o 0) :: m.fields.flatMap fun (f, s) => match s with
      | .arg i => c.args[i]?.toList.map fun a => .copy (o.sub f) a
      | .each i => c.args[i]?.toList.map fun a => .load (o.sub f) a "[*]"
      | .of i g => c.args[i]?.toList.flatMap fun a => [.load (o.sub " each") a "[*]", .load (o.sub f) (o.sub " each") g]
      | .its i g => c.args[i]?.toList.map fun a => .load (o.sub f) a g
      | .text s => [.is (o.sub f) (.text s)]
      | .join i g j => c.args[i]?.toList.flatMap fun a => c.args[j]?.toList.flatMap fun b => [.load (o.sub " before") a g, .join (o.sub f) (o.sub " before") b]

@[expose] def growStep (ms : List Model) : Step → List Step
  | .call c => match ms.find? fun m => c.callee.static == some m.callee with
    | some m => m.steps c
    | none => [.call c]
  | s => [s]
@[expose] def Unit.grow (ms : List Model) (u : Unit) : Unit := { u with steps := u.steps.flatMap (growStep ms) }
@[expose] def World.grow (ms : List Model) (W : World) : World := { W with units := W.units.map (·.grow ms) }

@[expose] def Read.grow (ms : List Model) (R : Read) : Read := { R with units := R.units.map (·.grow ms) }

/-- The place that a step writes. -/
@[expose] def Step.into : Step → List Name
  | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [d]
  | .call _ | .store .. => []

/-- A new step writes only where the call could write, calls nothing, and names no function and no type. -/
theorem Model.only {m : Model} {c : Call} {s} (h : s ∈ m.steps c) : (∃ d ∈ c.outs, ∀ x ∈ s.into, x.unit = d.unit ∧ x.word = d.word) ∧
    (∀ c', s ≠ .call c') ∧ (∀ d f, s ≠ .is d (.func f)) ∧ (∀ d t, s ≠ .is d (.inst t)) ∧ ∀ p f x, s ≠ .store p f x := by
  unfold Model.steps at h
  split at h
  · simp at h
  · rename_i d e
    have hd := List.mem_of_getElem? e
    simp only [List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨⟨f, r⟩, -, h⟩
    · exact ⟨⟨d, hd, by simp [Step.into]⟩, by simp, by simp, by simp, by simp⟩
    · cases r <;> simp only [List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
      · obtain ⟨a, -, rfl⟩ := h; exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩
      · obtain ⟨a, -, rfl⟩ := h; exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩
      · obtain ⟨a, -, rfl | rfl⟩ := h <;> exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩
      · obtain ⟨a, -, rfl⟩ := h; exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩
      · subst h; exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩
      · obtain ⟨a, -, b, -, rfl | rfl⟩ := h <;> exact ⟨⟨d, hd, by simp [Step.into, Name.sub]⟩, by simp, by simp, by simp, by simp⟩

/-- A step of a program with models was there before, or stands in place of a call. -/
theorem Unit.grown {ms} {u : Unit} {s} (h : s ∈ (u.grow ms).steps) : s ∈ u.steps ∨ ∃ (c : Call) (m : Model), .call c ∈ u.steps ∧ s ∈ m.steps c := by
  simp only [Unit.grow, List.mem_flatMap] at h
  obtain ⟨t, ht, h⟩ := h
  unfold growStep at h
  split at h
  · split at h
    · exact .inr ⟨_, _, ht, h⟩
    · simp at h; exact .inl (h ▸ ht)
  · simp at h; exact .inl (h ▸ ht)

/-- **The models keep what a reader promises.** So `found` holds for a program with them. The last promise speaks of the values, so it is asked for again. -/
theorem Promise.grow {T W} (ms : List Model) (pr : Promise T W)
    (kept : ∀ c p f, (W.grow ms).Has (.call c) → c.callee = .value p → Holds T (W.grow ms) (.can p (.func f)) →
      (∀ d, (W.grow ms).Has (.is d (.func f)) → Ir.kept T d = true) → False) : Promise T (W.grow ms) := by
  have un {u} (h : u ∈ (W.grow ms).units) : ∃ v ∈ W.units, u = v.grow ms := by
    simp only [World.grow, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  have may {v : Unit} {c : Call} {m : Model} {s} {x} (hv : v ∈ W.units) (hc : .call c ∈ v.steps) (hs : s ∈ Model.steps m c) (hx : x ∈ s.into) : May (W.grow ms) (v.grow ms) x := by
    obtain ⟨d, hd, e⟩ := (Model.only hs).1
    have := pr.outs v hv c hc d hd
    unfold May at this ⊢
    rw [(e x hx).1, (e x hx).2]; exact this
  have fns {F} (h : (W.grow ms).Fun F) : W.Fun F := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu; exact ⟨v, hv, h⟩
  have meth {i} (h : (W.grow ms).Meth i) : W.Meth i := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu; exact ⟨v, hv, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept⟩
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.is v hv d x h
    · exact may hv hc h (by simp [Step.into])
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.copy v hv d x h
    · exact may hv hc h (by simp [Step.into])
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.load v hv d x f h
    · exact may hv hc h (by simp [Step.into])
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.join v hv d x f h
    · exact may hv hc h (by simp [Step.into])
  · intro u hu d w h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.dark v hv d w h
    · exact may hv hc h (by simp [Step.into])
  · intro u hu p f x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c, m, hc, h⟩
    · exact pr.store v hv p f x h
    · exact absurd rfl ((Model.only h).2.2.2.2 _ _ _)
  · intro u hu c h o ho; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨_, m, hc, h⟩
    · exact pr.outs v hv c h o ho
    · exact absurd rfl ((Model.only h).2.1 _)
  · intro u hu c f h e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨_, m, hc, h⟩
    · exact pr.known v hv c f h e
    · exact absurd rfl ((Model.only h).2.1 _)
  · intro u hu d f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨_, m, hc, h⟩
    · exact pr.taken v hv d f h
    · exact absurd rfl ((Model.only h).2.2.1 _ _)
  · intro u hu d t h i hi e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨_, m, hc, h⟩
    · exact pr.impls v hv d t h i (meth hi) e
    · exact absurd rfl ((Model.only h).2.2.2.1 _ _)
  · intro u hu F h; obtain ⟨v, hv, rfl⟩ := un hu; exact pr.fn v hv F h
  · exact fun F h => pr.params F (fns h)
  · exact fun i hi F h => pr.method i (meth hi) F (fns h)
  · intro u hu c h r hr e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨_, m, hc, h⟩
    · exact pr.rule v hv c h r hr e
    · exact absurd rfl ((Model.only h).2.1 _)

theorem Fits.grow {R W} (ms : List Model) (f : Fits R W) : Fits (R.grow ms) (W.grow ms) := by
  have un {u} (h : u ∈ (W.grow ms).units) : ∃ v ∈ W.units, u = v.grow ms := by
    simp only [World.grow, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [Read.grow, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
    exact List.mem_map.2 ⟨v, f.sub v hv, rfl⟩
  · intro u hu v hv e; obtain ⟨a, ha, rfl⟩ := un hu; obtain ⟨b, hb, rfl⟩ := un hv
    rw [f.once a ha b hb e]
  · intro u hu; obtain ⟨v, hv, rfl⟩ := un hu; exact f.names v hv
  · intro u hu; obtain ⟨v, hv, rfl⟩ := un hu; exact f.having v hv

/-- info: 'Ir.Promise.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Promise.grow

end Ir
