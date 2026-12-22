module

public import Mitos.Core.Spec.Observation

@[expose] public section

/-! What the statements of `Mitos.Core.Spec.Observation` give, and the extractors and models that
they refuse. -/

namespace Mitos.Obs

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

/-! ## Admission -/

theorem mapM_eq_some_iff {α β : Type} {f : α → Option β} {as : List α} {bs : List β} :
    as.mapM f = some bs ↔ as.map f = bs.map some := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, List.map_cons, ih]
    constructor
    · rintro ⟨b, hb, bs', hbs, rfl⟩
      simp [hb, hbs]
    · cases bs with
      | nil => simp
      | cons b bs =>
        intro h
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨b, h.1, bs, h.2, rfl⟩

theorem read_eq_some {m : Mark} {text : String} {o : Observation} (h : m.read text = some o) :
    o.mark = m ∧ FieldsRead text o := by
  obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨type, ms⟩ := m
  rw [mapM_eq_some_iff] at hfs
  dsimp only at hfs
  simp only [Observation.mark, Mark.mk.injEq, true_and, FieldsRead]
  induction ms generalizing fs with
  | nil =>
    obtain rfl : fs = [] := by simpa using hfs.symm
    simp
  | cons x ms ih =>
    cases fs with
    | nil => simp at hfs
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq, Option.map_eq_some_iff] at hfs
      obtain ⟨⟨t, ht, rfl⟩, hrest⟩ := hfs
      obtain ⟨h1, h2⟩ := ih (h := by simp [Mark.read, mapM_eq_some_iff.2 hrest]) fs hrest
      refine ⟨by simp [h1], fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · simpa using ht
      · exact h2 f hf

/-- The wire loses nothing: the marks of an anchored observation read back as that observation. -/
theorem read_mark {text : String} {o : Observation} (h : FieldsRead text o) :
    o.mark.read text = some o := by
  obtain ⟨type, fs⟩ := o
  refine Option.map_eq_some_iff.2 ⟨fs, mapM_eq_some_iff.2 ?_, rfl⟩
  simp only [Observation.mark, List.map_map]
  refine List.map_congr_left fun f hf => ?_
  simp [h f hf, String.ofList_toList]

theorem mark_names (o : Observation) : o.mark.fields.map (·.1) = o.names := by
  simp [Observation.mark, Observation.names]

/-- All that an admitted observation says, and where each part comes from: its spans and its type
from the mark, its texts from the pinned bytes, and the rest from the trusted selection. -/
def From (p : Placed) (r : Reading) : Prop :=
  p.repo = r.repo ∧ p.rev = r.rev ∧ p.path = r.path ∧ p.origin = r.origin ∧ p.role = r.role ∧
    p.obs.mark = r.mark ∧ FieldsRead r.text p.obs ∧
    p.ident = ident? r.types p.obs ∧ some p.site = site? r.types p.obs ∧
    ∃ t sh, declared? r.types p.obs.type p.obs.names = some (t, sh) ∧
      p.scope = t.scope.within r.role ∧ p.gap = t.gap

theorem place_eq_some {r : Reading} {i : Nat} {p : Placed} (h : r.place i = some p) :
    p.id = i ∧ From p r := by
  simp only [Reading.place, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.exists] at h
  obtain ⟨t, sh, hd, o, ho, site, hsite, rfl⟩ := h
  obtain ⟨hm, hr⟩ := read_eq_some ho
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hm, hr, rfl, hsite.symm, t, sh, ?_, rfl, rfl⟩
  rw [← hm, mark_names] at hd
  exact hd

theorem mem_admit {rs : List Reading} {p : Placed} :
    p ∈ admit rs ↔ ∃ r, rs[p.id]? = some r ∧ r.place p.id = some p := by
  simp only [admit, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨r, i, hri, hp⟩
    obtain ⟨rfl, -⟩ := place_eq_some hp
    exact ⟨r, List.mk_mem_zipIdx_iff_getElem?.1 hri, hp⟩
  · rintro ⟨r, hr, hp⟩
    exact ⟨r, p.id, List.mk_mem_zipIdx_iff_getElem?.2 hr, hp⟩

/-- Every admitted observation traces to one reading. -/
theorem admit_from {rs : List Reading} {p : Placed} (h : p ∈ admit rs) :
    ∃ r, rs[p.id]? = some r ∧ From p r := by
  obtain ⟨r, hr, hp⟩ := mem_admit.1 h
  exact ⟨r, hr, (place_eq_some hp).2⟩

/-- The ids are the positions of the readings that admission does not refuse, in order. -/
theorem admit_ids (rs : List Reading) :
    (admit rs).map (·.id) = (rs.zipIdx.filter fun x => (x.1.place x.2).isSome).map (·.2) := by
  rw [admit, List.map_filterMap, ← List.filterMap_eq_map', List.filterMap_filter]
  congr 1
  funext x
  cases h : x.1.place x.2 with
  | none => simp [h]
  | some p => simp [h, (place_eq_some h).1]

theorem admit_ids_nodup (rs : List Reading) : ((admit rs).map (·.id)).Nodup := by
  rw [admit_ids]
  refine (List.Sublist.map _ List.filter_sublist).nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- Admission refuses nothing that an accepted extractor finds. -/
theorem place_of_anchored {M : Model} (hok : TypesOk M.types) {x : Extractor} (hx : Anchored M x)
    {r : Reading} (ht : r.types = M.types) {o : Observation} (ho : o ∈ x.run r.text)
    (hm : r.mark = o.mark) (i : Nat) : ∃ p, r.place i = some p ∧ p.obs = o := by
  obtain ⟨hc, hr⟩ := (hx r.text).1 o ho
  obtain ⟨t, sh, f, hd, -, -, -, hsite⟩ := site_of_conforms hok hc
  have hty : o.mark.type = o.type := rfl
  simp [Reading.place, ht, hm, mark_names, hty, hd, read_mark hr, hsite]

/-! ## The view -/

theorem view_eq_some {rows : List ViewRow} {p : Placed} {l : Located}
    (h : view rows p = some l) :
    l.id = p.id ∧ l.repo = p.repo ∧ l.rev = p.rev ∧ l.path = p.path ∧ l.origin = p.origin ∧
      l.role = p.role ∧ l.fact.scope = p.scope ∧ l.fact.span = p.site ∧ p.gap = false ∧
      (∃ row ∈ rows, row.type = p.obs.type ∧ l.fact.kind = row.kind ∧
        l.fact.ident.kind = row.identKind) ∧
      (∃ i, p.ident = some i ∧ l.fact.ident.key = i.key) ∧
      ∃ f ∈ p.obs.fields, f.span = l.fact.span ∧ f.text = l.fact.ident.key := by
  simp only [view, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
  obtain ⟨row, hrow, i, hi, f, hf, h⟩ := h
  split at h
  · rename_i hg
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg.1,
      ⟨row, List.mem_of_find?_eq_some hrow, by simpa using List.find?_some hrow, rfl, rfl⟩,
      ⟨i, hi, rfl⟩, f, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hg.2⟩
  · cases h

/-- The view leaves out no observation, other than a gap, that has a row and whose key is the
text at its site. -/
theorem view_isSome {rows : List ViewRow} {p : Placed} {row : ViewRow} {i : Identity} {f : Field}
    (hrow : row ∈ rows) (ht : row.type = p.obs.type) (hg : p.gap = false) (hi : p.ident = some i)
    (hf : p.obs.fields.find? (·.span == p.site) = some f) (hk : f.text = i.key) :
    (view rows p).isSome := by
  obtain ⟨r, hr⟩ : ∃ r, rows.find? (·.type == p.obs.type) = some r :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨row, hrow, by simp [ht]⟩)
  simp [view, hr, hi, hf, hg, hk]

/-- The view hands the resolver well-formed input. -/
theorem view_wellFormed (rows : List ViewRow) (rs : List Reading) :
    WellFormed ((admit rs).filterMap (view rows)) := by
  have : ((admit rs).filterMap (view rows)).map (·.id) =
      ((admit rs).filter fun p => (view rows p).isSome).map (·.id) := by
    rw [List.map_filterMap, ← List.filterMap_eq_map', List.filterMap_filter]
    congr 1
    funext p
    cases h : view rows p with
    | none => simp
    | some l => simp [(view_eq_some h).1]
  unfold WellFormed
  rw [this]
  exact (List.Sublist.map _ List.filter_sublist).nodup (admit_ids_nodup rs)

/-- Each key that the view shows is read at its span. -/
theorem view_anchored {rows : List ViewRow} {rs : List Reading} {l : Located}
    (h : l ∈ (admit rs).filterMap (view rows)) :
    ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList := by
  obtain ⟨p, hp, hl⟩ := List.mem_filterMap.1 h
  obtain ⟨hid, -, -, -, -, -, -, -, -, -, -, f, hf, hsp, ht⟩ := view_eq_some hl
  obtain ⟨r, hr, -, -, -, -, -, -, hread, -⟩ := admit_from hp
  exact ⟨r, hid ▸ hr, by rw [← hsp, ← ht]; exact hread f hf⟩

end Mitos.Obs
