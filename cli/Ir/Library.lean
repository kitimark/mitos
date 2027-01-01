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

/-- A part of an object: by its name, or by the text in an argument, and then `more`. If that text is not known, it is the part `other`. -/
inductive Part where
  | at' (path : String)
  | key (i : Nat) (more other : String)
  deriving Repr

/-- What a call puts into an object that it gets: into `part` of argument `on`, what is at the end of `path` in argument `src`, and with `rest` in each one after it. -/
structure Put where
  on : Nat
  part : Part
  src : Nat
  path : List String := []
  rest : Bool := false
  deriving Repr

structure Model where
  callee : String
  /-- What the call gives back is an object with these fields. -/
  fields : List (String × Src) := []
  /-- The word of the source for it. Only a row with `puts` needs it. -/
  word : String := ""
  puts : List Put := []
  /-- The call itself stays: it runs something that it gets, or its result is not said here. Then `fields` are not used. -/
  stays : Bool := false
  deriving Repr

/-- The steps of the fields. All names are new, except for the result. -/
@[expose] def Model.makes (m : Model) (c : Call) : List Step :=
  match c.outs[0]? with
  | none => []
  | some d => if m.stays then [] else
    let o := d.sub " made"
    .is d (.obj o 0) :: m.fields.flatMap fun (f, s) => match s with
      | .arg i => c.args[i]?.toList.map fun a => .copy (o.sub f) a
      | .each i => c.args[i]?.toList.map fun a => .load (o.sub f) a "[*]"
      | .of i g => c.args[i]?.toList.flatMap fun a => [.load (o.sub " each") a "[*]", .load (o.sub f) (o.sub " each") g]
      | .its i g => c.args[i]?.toList.map fun a => .load (o.sub f) a g
      | .text s => [.is (o.sub f) (.text s)]
      | .join i g j => c.args[i]?.toList.flatMap fun a => c.args[j]?.toList.flatMap fun b => [.load (o.sub " before") a g, .join (o.sub f) (o.sub " before") b]

/-- Goes along a path, through places with the name `at'` in the unit `u`. -/
@[expose] def walk (u at' : String) (a : Name) : List String → List Step × Name
  | [] => ([], a)
  | p :: ps =>
    let d : Name := ⟨u, "", at' ++ p⟩
    let r := walk u (at' ++ p) d ps
    (.load d a p :: r.1, r.2)

@[expose] def Part.path (lit : Name → Option String) (c : Call) : Part → String
  | .at' p => p
  | .key i more other => (match c.args[i]?.bind lit with
      | some t => if !t.isEmpty && t.all Char.isDigit then s!"[{t}]" else s!".{t}"
      | none => other) ++ more

/-- The stores of a call in the unit `u`. `lit` knows the text at a place, if it is only one. -/
@[expose] def Model.stores (m : Model) (u : String) (lit : Name → Option String) (c : Call) : List Step :=
  m.puts.flatMap fun p => match c.args[p.on]? with
    | none => []
    | some o => ((c.args.drop p.src).take (if p.rest then c.args.length else 1)).flatMap fun a =>
      let r := walk u s!"{a.text} {c.site.text} {m.callee} " a p.path
      r.1 ++ [.store o (p.part.path lit c) r.2]

/-- The row for this step in the unit `u`. A row that stores is only for a function of another unit, which has the word of the row. -/
@[expose] def rowOf (ms : List Model) (u : String) (c : Call) : Option Model :=
  match c.callee with
  | .known f => ms.find? fun m => m.callee == f.text && (m.puts.isEmpty || (m.word == f.word && f.word != "" && f.unit != u))
  | .method _ n => ms.find? fun m => m.callee == n.text && m.puts.isEmpty
  | .value _ => none

@[expose] def growStep (ms : List Model) (u : String) (lit : Name → Option String) : Step → List Step
  | .call c => match rowOf ms u c with
    | some m => m.makes c ++ m.stores u lit c ++ if m.stays then [.call c] else []
    | none => [.call c]
  | s => [s]

/-- The place that a step writes. -/
@[expose] def Step.into : Step → List Name
  | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [d]
  | .call _ | .store .. => []

/-- The texts at places that only one step writes. -/
@[expose] def Unit.lits (u : Unit) : Std.HashMap Name (Option String) :=
  u.steps.foldl (fun t s => s.into.foldl (fun t d => t.insert d (if t.contains d then none else match s with | .is _ (.text x) => some x | _ => none)) t) ∅

@[expose] def Unit.grow (ms : List Model) (u : Unit) : Unit :=
  let t := u.lits
  { u with steps := u.steps.flatMap (growStep ms u.name fun a => (t[a]?).join) }
/-- Who calls a function of a row that stores can store too. -/
@[expose] def putting (ms : List Model) : List String := (ms.filter (!·.puts.isEmpty)).map (·.word)
@[expose] def World.grow (ms : List Model) (W : World) : World := { units := W.units.map (·.grow ms), words := fun u w => W.words u w ∨ w = storeWord ∧ ∃ x ∈ putting ms, W.words u x }

@[expose] def Read.grow (ms : List Model) (R : Read) : Read := { R with units := R.units.map (·.grow ms), having := fun w => R.having w ++ if w = storeWord then (putting ms).flatMap R.having else [] }

/-- A new step of a field writes only where the call could write, and names nothing that runs. -/
theorem Model.only {m : Model} {c : Call} {s} (h : s ∈ m.makes c) : (∃ d ∈ c.outs, ∀ x ∈ s.into, x.unit = d.unit ∧ x.word = d.word) ∧
    (∀ c', s ≠ .call c') ∧ (∀ d f, s ≠ .is d (.func f)) ∧ (∀ d t, s ≠ .is d (.inst t)) ∧ ∀ p f x, s ≠ .store p f x := by
  unfold Model.makes at h
  split at h
  · simp at h
  · rename_i d e
    split at h
    · simp at h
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

theorem walk_only {u at' a ps s} (h : s ∈ (walk u at' a ps).1) : ∃ d p f, s = .load d p f ∧ d.unit = u := by
  induction ps generalizing at' a with
  | nil => simp [walk] at h
  | cons p ps ih =>
    simp only [walk, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, _, rfl, rfl⟩
    · exact ih h

/-- The others are loads into places of the unit, and stores. -/
theorem Model.stores_only {m : Model} {u lit} {c : Call} {s} (h : s ∈ m.stores u lit c) : m.puts.isEmpty = false ∧
    ((∃ d p f, s = .load d p f ∧ d.unit = u) ∨ ∃ p f x, s = .store p f x) := by
  simp only [Model.stores, List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  refine ⟨by cases e : m.puts <;> simp_all, ?_⟩
  split at h
  · simp at h
  · simp only [List.mem_flatMap, List.mem_append, List.mem_singleton] at h
    obtain ⟨a, -, h | h⟩ := h
    · exact .inl (walk_only h)
    · exact .inr ⟨_, _, _, h⟩

/-- A row that stores is one whose word the unit has. -/
theorem rowOf_ok {ms u c m} (h : rowOf ms u c = some m) (p : m.puts.isEmpty = false) :
    m.word ∈ putting ms ∧ ∃ f, c.callee = .known f ∧ m.word = f.word ∧ f.word ≠ "" ∧ f.unit ≠ u := by
  unfold rowOf at h
  split at h
  · rename_i f e
    have a := List.mem_of_find?_eq_some h
    have b := List.find?_some h
    simp only [p, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at b
    exact ⟨List.mem_map.2 ⟨m, List.mem_filter.2 ⟨a, by rw [p]; rfl⟩, rfl⟩, f, e, b.2.1.1, b.2.1.2, b.2.2⟩
  · have b := List.find?_some h
    simp [p] at b
  · cases h

/-- A step of a program with models was there before, or is of a field, or of a store. -/
theorem Unit.grown {ms} {u : Unit} {s} (h : s ∈ (u.grow ms).steps) : s ∈ u.steps ∨ (∃ (c : Call) (m : Model), .call c ∈ u.steps ∧ s ∈ m.makes c) ∨
    ∃ (c : Call) (m : Model) (lit : _), .call c ∈ u.steps ∧ rowOf ms u.name c = some m ∧ s ∈ m.stores u.name lit c := by
  simp only [Unit.grow, List.mem_flatMap] at h
  obtain ⟨t, ht, h⟩ := h
  unfold growStep at h
  split at h
  · split at h
    · rename_i e
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inr (.inl ⟨_, _, ht, h⟩)
      · exact .inr (.inr ⟨_, _, _, ht, e, h⟩)
      · split at h <;> simp at h
        exact .inl (h ▸ ht)
    · simp at h; exact .inl (h ▸ ht)
  · simp at h; exact .inl (h ▸ ht)

/-- **The models keep what a reader promises.** So `found` holds for a program with them. The last promise speaks of the values, so it is asked for again. -/
theorem Promise.grow {T W} (ms : List Model) (pr : Promise T W)
    (kept : ∀ c p f, (W.grow ms).Has (.call c) → c.callee = .value p → Holds T (W.grow ms) (.can p (.func f)) →
      (∀ d, (W.grow ms).Has (.is d (.func f)) → Ir.kept T d = true) → False) : Promise T (W.grow ms) := by
  have un {u} (h : u ∈ (W.grow ms).units) : ∃ v ∈ W.units, u = v.grow ms := by
    simp only [World.grow, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  have wide {v : Unit} {x} (h : May W v x) : May (W.grow ms) (v.grow ms) x := h.imp id fun h => ⟨h.1, .inl h.2⟩
  have may {v : Unit} {c : Call} {m : Model} {s} {x} (hv : v ∈ W.units) (hc : .call c ∈ v.steps) (hs : s ∈ Model.makes m c) (hx : x ∈ s.into) : May (W.grow ms) (v.grow ms) x := by
    obtain ⟨d, hd, e⟩ := (Model.only hs).1
    have := wide (pr.outs v hv c hc d hd)
    unfold May at this ⊢
    rw [(e x hx).1, (e x hx).2]; exact this
  have fns {F} (h : (W.grow ms).Fun F) : W.Fun F := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu; exact ⟨v, hv, h⟩
  have meth {i} (h : (W.grow ms).Meth i) : W.Meth i := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu; exact ⟨v, hv, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept⟩
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.is v hv d x h)
    · exact may hv hc h (by simp [Step.into])
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.copy v hv d x h)
    · exact may hv hc h (by simp [Step.into])
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.load v hv d x f h)
    · exact may hv hc h (by simp [Step.into])
    · obtain ⟨-, ⟨_, _, _, h, e⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
      exact .inl e.symm
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.join v hv d x f h)
    · exact may hv hc h (by simp [Step.into])
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu d w h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.dark v hv d w h)
    · exact may hv hc h (by simp [Step.into])
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu p f x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact .inl (pr.store v hv p f x h)
    · exact absurd rfl ((Model.only h).2.2.2.2 _ _ _)
    · obtain ⟨p, -⟩ := Model.stores_only h
      obtain ⟨hm, f, ek, ew, en, eu⟩ := rowOf_ok e' p
      refine .inr ⟨rfl, _, hm, ?_⟩
      rw [ew]
      exact ((pr.known v hv c' f hc ek).resolve_left fun e => eu e.symm).2
  · intro u hu c h o ho; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.outs v hv c h o ho)
    · exact absurd rfl ((Model.only h).2.1 _)
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu c f h e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.known v hv c f h e)
    · exact absurd rfl ((Model.only h).2.1 _)
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu d f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact wide (pr.taken v hv d f h)
    · exact absurd rfl ((Model.only h).2.2.1 _ _)
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu d t h i hi e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact (pr.impls v hv d t h i (meth hi) e)
    · exact absurd rfl ((Model.only h).2.2.2.1 _ _)
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h
  · intro u hu F h; obtain ⟨v, hv, rfl⟩ := un hu; exact pr.fn v hv F h
  · exact fun F h => pr.params F (fns h)
  · exact fun i hi F h => pr.method i (meth hi) F (fns h)
  · intro u hu c h r hr e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases Unit.grown h with h | ⟨c', m, hc, h⟩ | ⟨c', m, l, hc, e', h⟩
    · exact .inl (pr.rule v hv c h r hr e)
    · exact absurd rfl ((Model.only h).2.1 _)
    · obtain ⟨-, ⟨_, _, _, h, -⟩ | ⟨_, _, _, h⟩⟩ := Model.stores_only h <;> cases h

theorem Fits.grow {R W} (ms : List Model) (f : Fits R W) : Fits (R.grow ms) (W.grow ms) := by
  have un {u} (h : u ∈ (W.grow ms).units) : ∃ v ∈ W.units, u = v.grow ms := by
    simp only [World.grow, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [Read.grow, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
    exact List.mem_map.2 ⟨v, f.sub v hv, rfl⟩
  · intro u hu v hv e; obtain ⟨a, ha, rfl⟩ := un hu; obtain ⟨b, hb, rfl⟩ := un hv
    rw [f.once a ha b hb e]
  · intro u hu; obtain ⟨v, hv, rfl⟩ := un hu; exact f.names v hv
  · intro u hu w h; obtain ⟨v, hv, rfl⟩ := un hu
    simp only [Read.grow, List.mem_append]
    rcases h with h | ⟨rfl, x, hx, h⟩
    · exact .inl (f.having v hv w h)
    · right; simp only [ite_true, List.mem_flatMap]; exact ⟨x, hx, f.having v hv x h⟩

/-- info: 'Ir.Promise.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Promise.grow

end Ir
