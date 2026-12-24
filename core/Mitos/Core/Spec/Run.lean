module

public import Mitos.Core.Spec.Observation
public import Mitos.Core.Graph

@[expose] public section

/-!
# Admission

A worker prints marks. Admission reads them against pinned bytes and the types that the trusted
model declares (`admit`). The rules of `Mitos.Core.Spec.Rules` read the admitted observations.
-/

namespace Mitos.Run

/-- What a worker prints for an observation: all of it but the texts. -/
structure Mark where
  type   : String
  fields : List (String × Span)
  deriving DecidableEq, Repr

def _root_.Mitos.Observation.mark (o : Observation) : Mark :=
  ⟨o.type, o.fields.map fun f => (f.name, f.span)⟩

/-- A mark with what the trusted selection knows about its file. -/
structure Reading where
  repo   : String
  rev    : String
  path   : String
  text   : String
  origin : Assumption
  role   : Role
  /-- The types of the model that selected the file, never those of a mark or a report. -/
  types  : List ObsType
  mark   : Mark
  deriving DecidableEq, Repr

structure Placed where
  id     : Nat
  repo   : String
  rev    : String
  path   : String
  origin : Assumption
  role   : Role
  scope  : Scope
  gap    : Bool
  ident  : Option Identity
  site   : Span
  obs    : Observation
  deriving DecidableEq, Repr

/-- The observation at the mark's spans. One field that does not read refuses all of it. -/
def Mark.read (m : Mark) (text : String) : Option Observation :=
  (m.fields.mapM fun (n, sp) => (Span.text sp text.toList).map fun t =>
    (⟨n, sp, String.ofList t⟩ : Field)).map (⟨m.type, ·⟩)

def Reading.place (r : Reading) (id : Nat) : Option Placed := do
  let (t, _) ← declared? r.types r.mark.type (r.mark.fields.map (·.1))
  let o ← r.mark.read r.text
  let site ← site? r.types o
  pure { id, repo := r.repo, rev := r.rev, path := r.path, origin := r.origin, role := r.role
         scope := t.scope.within r.role, gap := t.gap, ident := ident? r.types o, site, obs := o }

/-- What admission needs of a reading, apart from `Reading.place`: the mark has a declared shape
with the type's site, and each of its spans reads in the file. -/
def Reading.Admissible (r : Reading) : Prop :=
  (∃ d ∈ declared? r.types r.mark.type (r.mark.fields.map (·.1)),
    d.1.site ∈ r.mark.fields.map (·.1)) ∧
    ∀ f ∈ r.mark.fields, (Span.text f.2 r.text.toList).isSome

instance (r : Reading) : Decidable r.Admissible := by unfold Reading.Admissible; infer_instance

/-- The reading at position `i` gives the observation with id `i`, or none. -/
def admit (rs : List Reading) : List Placed :=
  rs.zipIdx.filterMap fun (r, i) => r.place i

/-- All that an admitted observation says, and where each part comes from: its spans and its type
from the mark, its texts from the pinned bytes, and the rest from the trusted selection. -/
def From (p : Placed) (r : Reading) : Prop :=
  p.repo = r.repo ∧ p.rev = r.rev ∧ p.path = r.path ∧ p.origin = r.origin ∧ p.role = r.role ∧
    p.obs.mark = r.mark ∧ FieldsRead r.text p.obs ∧
    p.ident = ident? r.types p.obs ∧ some p.site = site? r.types p.obs ∧
    ∃ t sh, declared? r.types p.obs.type p.obs.names = some (t, sh) ∧
      p.scope = t.scope.within r.role ∧ p.gap = t.gap

def Admitted (rs : List Reading) (ps : List Placed) : Prop :=
  ∀ p ∈ ps, ∃ r, rs[p.id]? = some r ∧ From p r

/-- The declarations of `i` that production can run: in a source file and in runtime scope. A test
double, an example and a generated stub may declare `i` too, and none of them registers it. `decl`
holds the types that declare, since what requires `i` carries the same identity. A gap declares
nothing. -/
def registrations (decl : List String) (i : Identity) (ps : List Placed) : List Placed :=
  ps.filter fun p => decl.contains p.obs.type && !p.gap && p.ident == some i && p.role == .source && p.scope == .runtime

/-! ## What admission gives -/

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

theorem admit_admitted (rs : List Reading) : Admitted rs (admit rs) := by
  intro p h
  obtain ⟨r, hr, hp⟩ := mem_admit.1 h
  exact ⟨r, hr, (place_eq_some hp).2⟩

theorem read_isSome {m : Mark} {text : String} :
    (m.read text).isSome ↔ ∀ f ∈ m.fields, (Span.text f.2 text.toList).isSome := by
  obtain ⟨type, ms⟩ := m
  simp only [Mark.read, Option.isSome_map]
  induction ms with
  | nil => simp
  | cons x ms ih =>
    cases h : Span.text x.2 text.toList with
    | none => simp [List.mapM_cons, h]
    | some t =>
      simp only [List.mapM_cons, h, Option.map_some, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, List.mem_cons, forall_eq_or_imp, Option.isSome_some, true_and, ← ih]
      generalize ms.mapM (fun x : String × Span => (Span.text x.2 text.toList).map fun t =>
        (⟨x.1, x.2, String.ofList t⟩ : Field)) = z
      cases z <;> simp

/-- Admission refuses a reading exactly when it is not `Admissible`. -/
theorem place_isSome {r : Reading} {i : Nat} : (r.place i).isSome ↔ r.Admissible := by
  unfold Reading.Admissible
  rw [← read_isSome]
  cases hd : declared? r.types r.mark.type (r.mark.fields.map (·.1)) with
  | none => simp [Reading.place, hd]
  | some d =>
    obtain ⟨t, sh⟩ := d
    cases hr : r.mark.read r.text with
    | none => simp [Reading.place, hd, hr]
    | some o =>
      have hm := (read_eq_some hr).1
      have hn : o.names = r.mark.fields.map (·.1) := by rw [← hm, mark_names]
      have ht : o.type = r.mark.type := by rw [← hm]; rfl
      have : (o.field? t.site).isSome ↔ t.site ∈ r.mark.fields.map (·.1) := by
        rw [← hn, Observation.field?, List.find?_isSome]
        simp [Observation.names]
      simp only [Reading.place, hd, hr, site?, ht, hn, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.isSome_some, and_true, Option.mem_def, Option.some.injEq,
        exists_eq_left', ← this]
      cases o.field? t.site <;> simp

/-- The ids are the positions of the admissible readings, in order. -/
theorem admit_accounts (rs : List Reading) :
    (admit rs).map (·.id) = (rs.zipIdx.filter fun x => x.1.Admissible).map (·.2) := by
  rw [admit, List.map_filterMap, ← List.filterMap_eq_map', List.filterMap_filter]
  congr 1
  funext x
  have := place_isSome (r := x.1) (i := x.2)
  cases h : x.1.place x.2 with
  | none => simp_all
  | some p => simp_all [(place_eq_some h).1]

theorem admit_ids_nodup (rs : List Reading) : ((admit rs).map (·.id)).Nodup := by
  rw [admit_accounts]
  refine (List.Sublist.map _ List.filter_sublist).nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- `From` is all of admission: a reading and an id leave nothing open. -/
theorem From.place {p : Placed} {r : Reading} (h : From p r) : r.place p.id = some p := by
  obtain ⟨p1, p2, p3, p4, p5, pm, pt, pi, ps, t, sh, pd, pc, pg⟩ := h
  have hr := read_mark pt
  rw [← mark_names] at pd
  rw [pm] at hr pd
  rw [show p.obs.type = r.mark.type by rw [← pm]; rfl] at pd
  simp [Reading.place, pd, hr, ← ps, ← p1, ← p2, ← p3, ← p4, ← pi, ← pg, ← pc]
  rw [← p5]

theorem place_eq_some_iff {r : Reading} {i : Nat} {p : Placed} :
    r.place i = some p ↔ p.id = i ∧ From p r :=
  ⟨place_eq_some, fun ⟨h, hf⟩ => h ▸ hf.place⟩

theorem From.unique {p q : Placed} {r : Reading} (hp : From p r) (hq : From q r)
    (hid : p.id = q.id) : p = q :=
  Option.some.inj (hp.place.symm.trans (hid ▸ hq.place))

private theorem eq_of_ids {α : Type} {id : α → Nat} {as bs : List α}
    (h : as.map id = bs.map id) (u : ∀ a ∈ as, ∀ b ∈ bs, id a = id b → a = b) : as = bs := by
  have hlen : as.length = bs.length := by simpa using congrArg List.length h
  refine List.ext_getElem hlen fun i h₁ h₂ =>
    u _ (List.getElem_mem h₁) _ (List.getElem_mem h₂) ?_
  have := congrArg (·[i]?) h
  simpa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using this

theorem eq_admit_iff {rs : List Reading} {ps : List Placed} :
    ps = admit rs ↔ Admitted rs ps ∧
      ps.map (·.id) = (rs.zipIdx.filter fun x => x.1.Admissible).map (·.2) := by
  constructor
  · rintro rfl
    exact ⟨admit_admitted rs, admit_accounts rs⟩
  · rintro ⟨ha, hids⟩
    rw [← admit_accounts] at hids
    refine eq_of_ids hids fun p hp q hq hid => ?_
    obtain ⟨r, hr, hf⟩ := ha p hp
    obtain ⟨r', hr', hf'⟩ := admit_admitted rs q hq
    rw [hid, hr'] at hr
    cases hr
    exact hf.unique hf' hid

/-- Admission refuses nothing that an accepted extractor finds. -/
theorem place_of_anchored {M : Model} (hok : TypesOk M.types) {x : Extractor} (hx : Anchored M x)
    {r : Reading} (ht : r.types = M.types) {o : Observation} (ho : o ∈ x.run r.text)
    (hm : r.mark = o.mark) (i : Nat) : ∃ p, r.place i = some p ∧ p.obs = o := by
  obtain ⟨hc, hr⟩ := (hx r.text).1 o ho
  obtain ⟨t, sh, f, hd, -, -, -, hsite⟩ := site_of_conforms hok hc
  have hty : o.mark.type = o.type := rfl
  simp [Reading.place, ht, hm, mark_names, hty, hd, read_mark hr, hsite]

theorem mem_registrations {decl : List String} {i : Identity} {ps : List Placed} {p : Placed} :
    p ∈ registrations decl i ps ↔ p ∈ ps ∧ p.obs.type ∈ decl ∧ p.gap = false ∧ p.ident = some i ∧ p.role = .source ∧
      p.scope = .runtime := by
  simp only [registrations, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.contains_iff_mem, and_assoc]

/-- A registration comes from a reading of a source file whose type is in runtime scope. -/
theorem registration_reading {rs : List Reading} {decl : List String} {i : Identity}
    {p : Placed} (h : p ∈ registrations decl i (admit rs)) :
    ∃ r, rs[p.id]? = some r ∧ r.role = .source ∧ p.path = r.path ∧
      ∃ d ∈ declared? r.types r.mark.type (r.mark.fields.map (·.1)), d.1.scope = .runtime := by
  obtain ⟨hp, -, -, -, hrole, hscope⟩ := mem_registrations.1 h
  obtain ⟨r, hr, -, -, p3, -, p5, pm, -, -, -, t, sh, hd, hc, -⟩ := admit_admitted rs p hp
  have hsrc : r.role = .source := by rw [← p5, hrole]
  rw [← mark_names, pm, show p.obs.type = r.mark.type by rw [← pm]; rfl] at hd
  rw [hsrc, Scope.within_source] at hc
  exact ⟨r, hr, hsrc, p3, _, hd, by rw [← hc, hscope]⟩

end Mitos.Run
