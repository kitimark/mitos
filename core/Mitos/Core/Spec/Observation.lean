module

public import Mitos.Core
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! What the observation contract of `Mitos.Core` gives, and what an adequate model refuses. -/

namespace Mitos

/-! ## Types and fields -/

theorem declared?_eq_some {ts : List ObsType} {type : String} {names : List String}
    {t : ObsType} {sh : Shape} (h : declared? ts type names = some (t, sh)) :
    t ∈ ts ∧ t.name = type ∧ sh ∈ t.shapes ∧ sh.fields = names := by
  simp only [declared?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨t', ht, sh', hs, rfl, rfl⟩ := h
  exact ⟨List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht,
    List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs⟩

theorem field?_eq_some {o : Observation} {n : String} {f : Field} (h : o.field? n = some f) :
    f ∈ o.fields ∧ f.name = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A field name of an observation whose names are distinct finds that field. -/
theorem field?_of_mem {o : Observation} (hn : o.names.Nodup) {f : Field} (hf : f ∈ o.fields) :
    o.field? f.name = some f := by
  cases h : o.field? f.name with
  | none => exact absurd (List.find?_eq_none.1 h f hf) (by simp)
  | some g =>
    obtain ⟨hg, he⟩ := field?_eq_some h
    rw [List.inj_on_of_nodup_map hn hg hf he]

/-- An observation of a declared shape has a site, which is one of its fields. -/
theorem site_of_conforms {ts : List ObsType} (hok : TypesOk ts) {o : Observation}
    (h : Conforms ts o) :
    ∃ t sh f, declared? ts o.type o.names = some (t, sh) ∧ o.names.Nodup ∧ f ∈ o.fields ∧
      f.name = t.site ∧ site? ts o = some f.span := by
  obtain ⟨⟨t, sh⟩, hd⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ht, -, hs, hf⟩ := declared?_eq_some hd
  obtain ⟨hnd, hsite, -⟩ := (hok.2 t ht).2.2 sh hs
  rw [hf] at hnd hsite
  obtain ⟨f, hm, hn⟩ := List.mem_map.1 hsite
  refine ⟨t, sh, f, hd, hnd, hm, hn, ?_⟩
  have := field?_of_mem hnd hm
  rw [hn] at this
  simp [site?, hd, this]

private theorem type_eq {ts : List ObsType} (hok : TypesOk ts) {a b : Observation} {t t' : ObsType}
    {sh sh' : Shape} (ha : declared? ts a.type a.names = some (t, sh))
    (hb : declared? ts b.type b.names = some (t', sh')) (h : a.type = b.type) : t = t' := by
  obtain ⟨hm, hn, -⟩ := declared?_eq_some ha
  obtain ⟨hm', hn', -⟩ := declared?_eq_some hb
  exact List.inj_on_of_nodup_map hok.1 hm hm' (hn.trans (h.trans hn'.symm))

/-- A key that is built has the kind of its rule, whose shape and type are declared, and a gap has
no key. -/
theorem ident?_not_gap {ts : List ObsType} (hok : TypesOk ts) {o : Observation} {i : Identity}
    (h : ident? ts o = some i) :
    ∃ t ∈ ts, t.name = o.type ∧ t.gap = false ∧ ∃ sh ∈ t.shapes, ∃ k ∈ sh.key, i.kind = k.kind := by
  simp only [ident?, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨t, sh, hd, k, hk, hi⟩ := h
  obtain ⟨ht, hn, hs, -⟩ := declared?_eq_some hd
  obtain ⟨-, -, hkey⟩ := (hok.2 t ht).2.2 sh hs
  obtain ⟨ps, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  exact ⟨t, ht, hn, (hkey k hk).1, sh, hs, k, hk, rfl⟩

/-! ## No splicing -/

/-- **No observation is a mix of two others.** When `a`, `b` and `c` have one type and hold in one
file, and each field of `c` is a field of `a` or of `b`, then `c` is `a` or `b`. -/
theorem mix_holds {M : Model} (hok : TypesOk M.types)
    (hc : ∀ s o, M.Holds s o → Conforms M.types o) (hu : SiteUnique M) {s : String}
    {a b c : Observation} (ha : M.Holds s a) (hb : M.Holds s b) (h : M.Holds s c)
    (hta : c.type = a.type) (htb : c.type = b.type)
    (hmix : ∀ f ∈ c.fields, f ∈ a.fields ∨ f ∈ b.fields) : c = a ∨ c = b := by
  obtain ⟨t, sh, f, hd, -, hf, hn, hsite⟩ := site_of_conforms hok (hc s c h)
  have key : ∀ d, M.Holds s d → c.type = d.type → f ∈ d.fields → c = d := by
    intro d hdh htd hfd
    obtain ⟨t', sh', g, hd', hnd, hg, hgn, hsite'⟩ := site_of_conforms hok (hc s d hdh)
    obtain rfl := type_eq hok hd hd' htd
    have : f = g := List.inj_on_of_nodup_map hnd hfd hg (hn.trans hgn.symm)
    exact hu s c d h hdh htd (by rw [hsite, hsite', this])
  rcases hmix f hf with hfa | hfb
  · exact .inl (key a ha hta hfa)
  · exact .inr (key b hb htb hfb)

/-! ## Extractors of an adequate model -/

theorem mem_run_iff {M : Model} {x : Extractor} (hs : SoundWrt M x) (hc : CompleteWrt M x)
    {s : String} {o : Observation} : o ∈ x.run s ↔ M.Holds s o :=
  ⟨hs s o, hc s o⟩

/-- Two extractors that meet the obligations of one model find the same observations in each file,
and each of them once. -/
theorem run_perm {M : Model} (hok : TypesOk M.types) {x y : Extractor}
    (hx : Anchored M x) (hxs : SoundWrt M x) (hxc : CompleteWrt M x)
    (hy : Anchored M y) (hys : SoundWrt M y) (hyc : CompleteWrt M y) (s : String) :
    (x.run s).Perm (y.run s) := by
  have nodup : ∀ {z : Extractor}, Anchored M z → (z.run s).Nodup := by
    intro z hz
    refine (List.Pairwise.imp_of_mem ?_ (hz s).2)
    rintro a b ha - hab rfl
    obtain ⟨-, -, f, -, -, -, -, hsite⟩ := site_of_conforms hok ((hz s).1 a ha).1
    exact Nat.lt_irrefl _ ((hab _ hsite _ hsite).2 rfl)
  exact (List.perm_ext_iff_of_nodup (nodup hx) (nodup hy)).2 fun o =>
    (mem_run_iff hxs hxc).trans (mem_run_iff hys hyc).symm

def Extractor.empty : Extractor := ⟨fun _ => []⟩

/-- One answer for every file is never right, nothing and everything included. -/
theorem Model.Adequate.constant_not_sound_complete {M : Model} {ex : ModelExamples}
    {x : Extractor} (h : M.Adequate ex) (hx : ∀ s t, x.run s = x.run t) :
    ¬ (SoundWrt M x ∧ CompleteWrt M x) := fun ⟨hs, hc⟩ => by
  obtain ⟨g, hg, g', hg', o, ho, hne⟩ := h.told_apart
  have := hc _ _ ((h.exact g hg o).2 ho)
  rw [hx g.file g'.file] at this
  exact hne o ((h.exact g' hg' o).1 (hs _ _ this)) ⟨rfl, rfl⟩

/-- To give in each file all that some golden file holds is not right either. -/
theorem Model.Adequate.everything_not_sound {M : Model} {ex : ModelExamples} (h : M.Adequate ex) :
    ¬ SoundWrt M ⟨fun _ => ex.golden.flatMap (·.observations)⟩ := fun hs => by
  obtain ⟨g, hg, g', hg', o, ho, hne⟩ := h.told_apart
  exact hne o ((h.exact g' hg' o).1 (hs _ _ (List.mem_flatMap.2 ⟨g, hg, ho⟩))) ⟨rfl, rfl⟩

theorem Model.Adequate.sound_on_golden {M : Model} {ex : ModelExamples} {x : Extractor}
    (h : M.Adequate ex) (hs : SoundWrt M x) :
    ∀ g ∈ ex.golden, ∀ o ∈ x.run g.file, o ∈ g.observations :=
  fun g hg o ho => (h.exact g hg o).1 (hs g.file o ho)

theorem Model.Adequate.complete_on_golden {M : Model} {ex : ModelExamples} {x : Extractor}
    (h : M.Adequate ex) (hc : CompleteWrt M x) :
    ∀ g ∈ ex.golden, ∀ o ∈ g.observations, o ∈ x.run g.file :=
  fun g hg o ho => hc g.file o ((h.exact g hg o).2 ho)

/-- A sound extractor emits only what an adequate model declares. -/
theorem Model.Adequate.sound_declared {M : Model} {ex : ModelExamples} {x : Extractor}
    (h : M.Adequate ex) (hs : SoundWrt M x) : ∀ s, ∀ o ∈ x.run s, Conforms M.types o :=
  fun s o ho => h.conforms s o (hs s o ho)

theorem Model.Adequate.empty_not_complete {M : Model} {ex : ModelExamples} (h : M.Adequate ex) :
    ¬ CompleteWrt M .empty := fun hc =>
  h.constant_not_sound_complete (fun _ _ => rfl) ⟨fun _ _ ho => absurd ho List.not_mem_nil, hc⟩

theorem Model.nothing_holds_not_adequate (ts : List ObsType) (ex : ModelExamples) :
    ¬ Model.Adequate ⟨ts, fun _ _ => False⟩ ex := fun h =>
  h.empty_not_complete fun _ _ ho => ho.elim

theorem Model.everything_holds_not_adequate (ts : List ObsType) (ex : ModelExamples) :
    ¬ Model.Adequate ⟨ts, fun _ _ => True⟩ ex := fun h => by
  obtain ⟨g, -, g', hg', o, -, hne⟩ := h.told_apart
  exact hne o ((h.exact g' hg' o).1 trivial) ⟨rfl, rfl⟩

end Mitos
