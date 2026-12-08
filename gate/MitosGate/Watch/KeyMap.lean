module

@[expose] public section

namespace MitosGate.Watch

abbrev KeyMap (α β : Type) := List (α × β)

structure Delta (α β : Type) where
  key : α
  before : Option β
  after : Option β
  deriving DecidableEq, Repr

namespace KeyMap

def get? {α β : Type} [DecidableEq α] (m : KeyMap α β) (k : α) : Option β := m.lookup k

def keys {α β : Type} (m : KeyMap α β) : List α := m.map Prod.fst

def WF {α β : Type} (m : KeyMap α β) : Prop := m.keys.Nodup

instance {α β : Type} [DecidableEq α] (m : KeyMap α β) : Decidable m.WF :=
  inferInstanceAs (Decidable m.keys.Nodup)

def Equiv {α β : Type} [DecidableEq α] (m n : KeyMap α β) : Prop := ∀ k, m.get? k = n.get? k

def set {α β : Type} [DecidableEq α] (m : KeyMap α β) (k : α) (v : β) : KeyMap α β :=
  (k, v) :: m.filter fun p => p.1 != k

def erase {α β : Type} [DecidableEq α] (m : KeyMap α β) (k : α) : KeyMap α β :=
  m.filter fun p => p.1 != k

def ofList {α β : Type} [DecidableEq α] (l : List (α × β)) : KeyMap α β :=
  l.foldr (fun p m => m.set p.1 p.2) []

def diff {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β) : List (Delta α β) :=
  let ks := m.keys ++ n.keys.filter fun k => !m.keys.contains k
  ks.filterMap fun k =>
    if m.get? k = n.get? k then none else some ⟨k, m.get? k, n.get? k⟩

section
variable {α β : Type} [DecidableEq α]

theorem get?_nil (k : α) : get? ([] : KeyMap α β) k = none := rfl

theorem get?_cons (p : α × β) (m : KeyMap α β) (k : α) :
    get? (p :: m) k = if p.1 = k then some p.2 else get? m k := by
  obtain ⟨a, b⟩ := p
  rw [get?, get?, List.lookup_cons]
  by_cases h : a = k
  · simp [h]
  · have hk : (k == a) = false := by simpa using Ne.symm h
    simp [h, hk]

theorem get?_eq_none_iff {m : KeyMap α β} {k : α} : m.get? k = none ↔ k ∉ m.keys := by
  simp only [get?, keys, List.lookup_eq_none_iff, List.mem_map, bne_iff_ne]
  exact ⟨fun h ⟨p, hp, e⟩ => h p hp e.symm, fun h p hp e => h ⟨p, hp, e.symm⟩⟩

theorem get?_isSome_iff {m : KeyMap α β} {k : α} : (m.get? k).isSome ↔ k ∈ m.keys := by
  rw [Option.isSome_iff_ne_none, Ne, get?_eq_none_iff, Classical.not_not]

theorem mem_of_get? {m : KeyMap α β} {k : α} {v : β} (h : m.get? k = some v) : (k, v) ∈ m := by
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem get?_of_mem {m : KeyMap α β} {k : α} {v : β} (wf : m.WF) (h : (k, v) ∈ m) :
    m.get? k = some v := by
  induction m with
  | nil => simp at h
  | cons p m ih =>
    have hs := List.nodup_cons.mp wf
    rw [get?_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : ¬p.1 = k := fun e => hs.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp only [hne, ↓reduceIte]
      exact ih hs.2 h

theorem get?_iff_mem {m : KeyMap α β} (wf : m.WF) {k : α} {v : β} :
    m.get? k = some v ↔ (k, v) ∈ m :=
  ⟨mem_of_get?, get?_of_mem wf⟩

theorem get?_filter_ne (m : KeyMap α β) (k k' : α) :
    get? (m.filter fun p => p.1 != k) k' = if k' = k then none else m.get? k' := by
  induction m with
  | nil => simp [get?]
  | cons p m ih =>
    by_cases hp : p.1 = k
    · rw [List.filter_cons_of_neg (by simp [hp]), ih, get?_cons]
      by_cases hk : k' = k
      · simp [hk]
      · have : ¬p.1 = k' := fun e => hk (e ▸ hp)
        simp [hk, this]
    · rw [List.filter_cons_of_pos (by simp [hp]), get?_cons, get?_cons, ih]
      by_cases hk : p.1 = k'
      · have : ¬k' = k := fun e => hp (hk.trans e)
        simp [hk, this]
      · simp [hk]

theorem get?_set (m : KeyMap α β) (k : α) (v : β) (k' : α) :
    (m.set k v).get? k' = if k' = k then some v else m.get? k' := by
  rw [set, get?_cons, get?_filter_ne]
  by_cases hk : k' = k
  · simp [hk]
  · have : ¬k = k' := fun e => hk e.symm
    simp [hk, this]

theorem get?_erase (m : KeyMap α β) (k k' : α) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  get?_filter_ne m k k'

theorem keys_filter_ne (m : KeyMap α β) (k : α) :
    keys (m.filter fun p => p.1 != k) = m.keys.filter (· != k) := by
  simp only [keys, List.filter_map]
  rfl

theorem erase_WF {m : KeyMap α β} (k : α) (wf : m.WF) : (m.erase k).WF := by
  rw [WF, erase, keys_filter_ne]
  exact List.Nodup.sublist List.filter_sublist wf

theorem set_WF {m : KeyMap α β} (k : α) (v : β) (wf : m.WF) : (m.set k v).WF := by
  rw [WF, set, keys, List.map_cons, List.nodup_cons]
  refine ⟨?_, erase_WF k wf⟩
  change k ∉ keys (m.filter fun p => p.1 != k)
  rw [keys_filter_ne]
  simp

theorem ofList_WF (l : List (α × β)) : (ofList l).WF := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih => exact set_WF p.1 p.2 ih

theorem get?_ofList (l : List (α × β)) (k : α) : (ofList l).get? k = get? l k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change ((ofList l).set p.1 p.2).get? k = _
    rw [get?_set, get?_cons, ih]
    by_cases h : k = p.1
    · simp [h]
    · have : ¬p.1 = k := fun e => h e.symm
      simp [h, this]

theorem get?_map_self (l : List α) (g : α → β) (k : α) :
    get? (l.map fun a => (a, g a)) k = if k ∈ l then some (g k) else none := by
  induction l with
  | nil => simp [get?]
  | cons a l ih =>
    rw [List.map_cons, get?_cons, ih]
    by_cases h : a = k
    · simp [h]
    · have : ¬k = a := fun e => h e.symm
      simp [h, this]

theorem Equiv.refl (m : KeyMap α β) : m.Equiv m := fun _ => rfl

end

end KeyMap

def DiffNamesEveryChange : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β) (k : α),
    m.get? k ≠ n.get? k →
    ∃ d ∈ KeyMap.diff m n, d.key = k ∧ d.before = m.get? k ∧ d.after = n.get? k

theorem diffNamesEveryChange : DiffNamesEveryChange := by
  intro α β _ _ m n k h
  refine ⟨⟨k, m.get? k, n.get? k⟩, ?_, rfl, rfl, rfl⟩
  simp only [KeyMap.diff, List.mem_filterMap]
  refine ⟨k, ?_, by simp [h]⟩
  rw [List.mem_append, List.mem_filter]
  by_cases hm : k ∈ m.keys
  · exact .inl hm
  · refine .inr ⟨Classical.byContradiction fun hn => h ?_, by simp [hm]⟩
    rw [KeyMap.get?_eq_none_iff.mpr hm, KeyMap.get?_eq_none_iff.mpr hn]

def DiffNamesOnlyChanges : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β) (d : Delta α β),
    d ∈ KeyMap.diff m n →
    d.before = m.get? d.key ∧ d.after = n.get? d.key ∧ d.before ≠ d.after

theorem diffNamesOnlyChanges : DiffNamesOnlyChanges := by
  intro α β _ _ m n d h
  simp only [KeyMap.diff, List.mem_filterMap] at h
  obtain ⟨k, _, hk⟩ := h
  split at hk
  · simp at hk
  · next hne =>
    simp only [Option.some.injEq] at hk
    subst hk
    exact ⟨rfl, rfl, hne⟩

def DiffSelf : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m : KeyMap α β), KeyMap.diff m m = []

theorem diffSelf : DiffSelf := by
  intro α β _ _ m
  simp [KeyMap.diff]

def DiffOnePerKey : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β),
    m.WF → n.WF → ((KeyMap.diff m n).map (·.key)).Nodup

private theorem keys_of_diff {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β)
    (ks : List α) :
    ((ks.filterMap fun k =>
      if m.get? k = n.get? k then none else some (⟨k, m.get? k, n.get? k⟩ : Delta α β)).map
        (·.key)) = ks.filter fun k => decide (m.get? k ≠ n.get? k) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : m.get? k = n.get? k
    · rw [List.filterMap_cons_none (by simp [h]), List.filter_cons_of_neg (by simp [h]), ih]
    · rw [List.filterMap_cons_some (b := ⟨k, m.get? k, n.get? k⟩) (by simp [h]),
        List.filter_cons_of_pos (by simp [h]), List.map_cons, ih]

theorem diffOnePerKey : DiffOnePerKey := by
  intro α β _ _ m n hm hn
  rw [KeyMap.diff, keys_of_diff]
  refine List.Nodup.sublist List.filter_sublist ?_
  rw [List.nodup_append]
  refine ⟨hm, List.Nodup.sublist List.filter_sublist hn, fun a ha b hb e => ?_⟩
  subst e
  simp [ha] at hb

def DiffSeesOnlyLookups : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m m' n n' : KeyMap α β) (k : α),
    m.Equiv m' → n.Equiv n' →
    ((∃ d ∈ KeyMap.diff m n, d.key = k) ↔ (∃ d ∈ KeyMap.diff m' n', d.key = k))

theorem KeyMap.diff_names_iff {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β)
    (k : α) : (∃ d ∈ KeyMap.diff m n, d.key = k) ↔ m.get? k ≠ n.get? k := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hb, ha, hne⟩ := diffNamesOnlyChanges m n d hd
    rwa [hb, ha] at hne
  · intro h
    obtain ⟨d, hd, hk, _⟩ := diffNamesEveryChange m n k h
    exact ⟨d, hd, hk⟩

theorem diffSeesOnlyLookups : DiffSeesOnlyLookups := by
  intro α β _ _ m m' n n' k hm hn
  rw [KeyMap.diff_names_iff, KeyMap.diff_names_iff, hm k, hn k]

def SetKeepsWF : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m : KeyMap α β) (k : α) (v : β),
    m.WF → (m.set k v).WF

theorem setKeepsWF : SetKeepsWF := by
  intro α β _ _ m k v wf
  exact KeyMap.set_WF k v wf

namespace Fixture

def twoListings : KeyMap Nat Nat := [(1, 10), (2, 20), (1, 11)]

theorem theFirstListingOfAKeyIsRead :
    twoListings.get? 1 = some 10 ∧ twoListings.get? 3 = none := by decide

theorem aSetKeyReplacesEveryOlderEntry :
    twoListings.set 1 12 = [(1, 12), (2, 20)] ∧ (twoListings.set 3 30).get? 2 = some 20 := by
  decide

theorem anErasedKeyIsGone :
    twoListings.erase 1 = [(2, 20)] ∧ (twoListings.erase 1).get? 1 = none := by decide

theorem ofListKeepsTheFirstEntryOfEachKey :
    KeyMap.ofList [(1, 10), (2, 20), (1, 11)] = [(1, 10), (2, 20)] := by decide

theorem diffNamesAChangeAnArrivalAndALeaving :
    KeyMap.diff [(1, 10), (2, 20), (4, 40)] [(2, 21), (3, 30), (4, 40)] =
      [⟨1, some 10, none⟩, ⟨2, some 20, some 21⟩, ⟨3, none, some 30⟩] := by decide

end Fixture

end MitosGate.Watch
