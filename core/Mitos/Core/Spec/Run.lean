module

public import Mitos.Core.Spec.Observation
public import Mitos.Core.Spec.Resolve

@[expose] public section

/-!
# Admission and evidence

A worker prints marks. Admission reads them against pinned bytes and the types that the trusted
model declares (`admit`). The present resolver takes facts, which `view` makes from the admitted
observations until #1311 replaces both.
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

/-! ## The view of the present resolver -/

/-- How the present resolver reads a type: its fact kind, and the identity kind that it matches. -/
structure ViewRow where
  type      : String
  kind      : FactKind
  identKind : String
  deriving DecidableEq, Repr

/-- The fact that the present resolver reads for `p`. A gap has none. Neither has a key that is not
the text of the site, since a `Fact` anchors its key at its one span. -/
def view (rows : List ViewRow) (p : Placed) : Option Located := do
  let row ← rows.find? (·.type == p.obs.type)
  let i ← p.ident
  let f ← p.obs.fields.find? (·.span == p.site)
  if p.gap = false ∧ f.text = i.key then
    pure { id := p.id, repo := p.repo, rev := p.rev, path := p.path, origin := p.origin
           role := p.role
           fact := { kind := row.kind, ident := ⟨row.identKind, i.key⟩, span := p.site
                     scope := p.scope } }
  else none

/-- The facts that the present resolver reads. -/
def facts (rows : List ViewRow) (rs : List Reading) : List Located :=
  (admit rs).filterMap (view rows)

/-- All that a fact of the view says, and where each part comes from. -/
def Shows (rows : List ViewRow) (p : Placed) (l : Located) : Prop :=
  l.id = p.id ∧ l.repo = p.repo ∧ l.rev = p.rev ∧ l.path = p.path ∧ l.origin = p.origin ∧
    l.role = p.role ∧ l.fact.scope = p.scope ∧ l.fact.span = p.site ∧ p.gap = false ∧
    (∃ row, rows.find? (·.type == p.obs.type) = some row ∧ l.fact.kind = row.kind ∧
      l.fact.ident.kind = row.identKind) ∧
    (∃ i, p.ident = some i ∧ l.fact.ident.key = i.key) ∧
    ∃ f, p.obs.fields.find? (·.span == p.site) = some f ∧ f.text = l.fact.ident.key

/-- Each fact shows an admitted observation, so all of it traces to one reading. -/
def Traced (rows : List ViewRow) (rs : List Reading) (fs : List Located) : Prop :=
  ∀ l ∈ fs, ∃ r p, rs[l.id]? = some r ∧ From p r ∧ Shows rows p l

/-! ## Evidence -/

/-- The declarations of `i` that production can run: in a source file and in runtime scope. A test
double, an example and a generated stub may declare `i` too, and none of them registers it. -/
def registrations (i : Identity) (fs : List Located) : List Located :=
  fs.filter fun l => l.fact.kind == .provides && l.fact.ident == i && l.role == .source &&
    l.fact.scope == .runtime

structure Evidence where
  edge  : Edge
  chain : Chain
  deriving DecidableEq, Repr

def chainOf (fs : List Located) : Derivation → Option Chain
  | .direct r p => do
    let fr ← fs.find? (·.id == r)
    let fp ← fs.find? (·.id == p)
    pure (Chain.direct fr fp)
  | .bound r b p => do
    let fr ← fs.find? (·.id == r)
    let fb ← fs.find? (·.id == b)
    let fp ← fs.find? (·.id == p)
    pure (Chain.bound fr fb fp)

def graph (R : Resolver) (fs : List Located) : List Evidence :=
  (R fs).edges.filterMap fun e => (chainOf fs e.key).map fun c => { edge := e, chain := c }

def EveryEdgeEvidenced (rows : List ViewRow) (rs : List Reading) (fs : List Located)
    (g : List Evidence) : Prop :=
  ∀ x ∈ g, x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key ∧
    x.chain.repoKey = x.edge.repoKey ∧ x.chain.through = x.edge.through ∧
    Traced rows rs (x.chain.requirement :: x.chain.via ++ [x.chain.provision])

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

/-! ## What the view gives -/

theorem view_eq_some_iff {rows : List ViewRow} {p : Placed} {l : Located} :
    view rows p = some l ↔ Shows rows p l := by
  simp only [view, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Shows]
  constructor
  · rintro ⟨row, hrow, i, hi, f, hf, h⟩
    split at h
    · rename_i hg
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg.1, ⟨row, hrow, rfl, rfl⟩, ⟨i, hi, rfl⟩,
        f, hf, hg.2⟩
    · cases h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, hg, ⟨row, hrow, hk, hik⟩, ⟨i, hi, hkey⟩, f, hf, ht⟩
    refine ⟨row, hrow, i, hi, f, hf, ?_⟩
    rw [ite_eq_left ⟨hg, ht.trans hkey⟩]
    obtain ⟨id, repo, rev, path, ⟨kind, ⟨ik, key⟩, span, scope⟩, origin, role⟩ := l
    dsimp only at *
    subst_vars
    rfl

/-- The view leaves out no observation, other than a gap, that has a row and whose key is the
text at its site. -/
theorem view_isSome {rows : List ViewRow} {p : Placed} {row : ViewRow} {i : Identity} {f : Field}
    (hrow : row ∈ rows) (ht : row.type = p.obs.type) (hg : p.gap = false) (hi : p.ident = some i)
    (hf : p.obs.fields.find? (·.span == p.site) = some f) (hk : f.text = i.key) :
    (view rows p).isSome := by
  obtain ⟨r, hr⟩ : ∃ r, rows.find? (·.type == p.obs.type) = some r :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨row, hrow, by simp [ht]⟩)
  simp [view, hr, hi, hf, hg, hk]

theorem mem_facts {rows : List ViewRow} {rs : List Reading} {l : Located} :
    l ∈ facts rows rs ↔ ∃ p ∈ admit rs, Shows rows p l := by
  simp only [facts, List.mem_filterMap, view_eq_some_iff]

theorem facts_traced (rows : List ViewRow) (rs : List Reading) :
    Traced rows rs (facts rows rs) := by
  intro l hl
  obtain ⟨p, hp, hs⟩ := mem_facts.1 hl
  obtain ⟨r, hr, hf⟩ := admit_admitted rs p hp
  exact ⟨r, p, hs.1 ▸ hr, hf, hs⟩

/-- Each fact keeps the id of its observation, in order. -/
theorem facts_accounts (rows : List ViewRow) (rs : List Reading) :
    (facts rows rs).map (·.id) =
      ((admit rs).filter fun p => (view rows p).isSome).map (·.id) := by
  rw [facts, List.map_filterMap, ← List.filterMap_eq_map', List.filterMap_filter]
  congr 1
  funext p
  cases h : view rows p with
  | none => simp
  | some l => simp [(view_eq_some_iff.1 h).1]

/-- The view hands the resolver well-formed input. -/
theorem facts_wellFormed (rows : List ViewRow) (rs : List Reading) :
    WellFormed (facts rows rs) := by
  unfold WellFormed
  rw [facts_accounts]
  exact (List.Sublist.map _ List.filter_sublist).nodup (admit_ids_nodup rs)

private theorem traced_eq {rows : List ViewRow} {rs : List Reading} {fs gs : List Located}
    (hf : Traced rows rs fs) (hg : Traced rows rs gs) {l l' : Located} (hl : l ∈ fs)
    (hl' : l' ∈ gs) (hid : l.id = l'.id) : l = l' := by
  obtain ⟨r, p, hr, hp, hs⟩ := hf l hl
  obtain ⟨r', p', hr', hp', hs'⟩ := hg l' hl'
  rw [hid, hr'] at hr
  cases hr
  obtain rfl := hp.unique hp' (hs.1.symm.trans (hid.trans hs'.1))
  exact Option.some.inj ((view_eq_some_iff.2 hs).symm.trans (view_eq_some_iff.2 hs'))

theorem eq_facts_iff {rows : List ViewRow} {rs : List Reading} {fs : List Located} :
    fs = facts rows rs ↔ Traced rows rs fs ∧
      fs.map (·.id) = ((admit rs).filter fun p => (view rows p).isSome).map (·.id) := by
  constructor
  · rintro rfl
    exact ⟨facts_traced rows rs, facts_accounts rows rs⟩
  · rintro ⟨ht, hids⟩
    rw [← facts_accounts] at hids
    exact eq_of_ids hids fun l hl l' hl' => traced_eq ht (facts_traced rows rs) hl hl'

/-- Each key that the resolver reads is the text at its span. -/
theorem Shows.anchored {rows : List ViewRow} {r : Reading} {p : Placed} {l : Located}
    (hf : From p r) (hs : Shows rows p l) :
    l.fact.span.text r.text.toList = some l.fact.ident.key.toList := by
  obtain ⟨-, -, -, -, -, -, -, hsp, -, -, -, f, hm, ht⟩ := hs
  have he : f.span = p.site := by simpa using List.find?_some hm
  rw [hsp, ← he, ← ht]
  exact hf.2.2.2.2.2.2.1 f (List.mem_of_find?_eq_some hm)

/-! ## What the graph gives -/

theorem mem_registrations {i : Identity} {fs : List Located} {l : Located} :
    l ∈ registrations i fs ↔ l ∈ fs ∧ l.fact.kind = .provides ∧ l.fact.ident = i ∧
      l.role = .source ∧ l.fact.scope = .runtime := by
  simp only [registrations, List.mem_filter, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- A registration comes from a reading of a source file whose type is in runtime scope. -/
theorem registration_reading {rows : List ViewRow} {rs : List Reading} {i : Identity} {l : Located}
    (h : l ∈ registrations i (facts rows rs)) :
    ∃ r, rs[l.id]? = some r ∧ r.role = .source ∧ l.path = r.path ∧
      ∃ d ∈ declared? r.types r.mark.type (r.mark.fields.map (·.1)), d.1.scope = .runtime := by
  obtain ⟨hl, -, -, hrole, hscope⟩ := mem_registrations.1 h
  obtain ⟨r, p, hr, hp, hs⟩ := facts_traced rows rs l hl
  obtain ⟨-, -, -, h4, -, h6, h7, -⟩ := hs
  obtain ⟨-, -, p3, -, p5, pm, -, -, -, t, sh, hd, hc, -⟩ := hp
  have hsrc : r.role = .source := by rw [← p5, ← h6, hrole]
  rw [← mark_names, pm, show p.obs.type = r.mark.type by rw [← pm]; rfl] at hd
  rw [hsrc, Scope.within_source] at hc
  exact ⟨r, hr, hsrc, h4.trans p3, _, hd, by rw [← hc, ← h7, hscope]⟩

private theorem of_find?_id {fs : List Located} {i : Nat} {l : Located}
    (h : fs.find? (·.id == i) = some l) : l ∈ fs ∧ l.id = i :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 (List.find?_some (p := fun y : Located => y.id == i) h)⟩

private theorem find?_id {fs : List Located} (wf : WellFormed fs) {l : Located} (hl : l ∈ fs) :
    fs.find? (·.id == l.id) = some l := by
  have hs : (fs.find? (·.id == l.id)).isSome := List.find?_isSome.2 ⟨l, hl, beq_self_eq_true _⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hxm, hid⟩ := of_find?_id hx
  have hne := List.pairwise_map.1 wf
  rw [hx, List.Pairwise.forall_of_forall_of_flip (R := fun a b : Located => a.id = b.id → a = b)
    (fun _ _ _ => rfl) (hne.imp fun h e => absurd e h) (hne.imp fun h e => absurd e.symm h)
    hxm hl hid]

theorem chainOf_eq_some {fs : List Located} (wf : WellFormed fs) {k : Derivation} {c : Chain} :
    chainOf fs k = some c ↔ c.key = k ∧
      ((∃ r ∈ fs, ∃ p ∈ fs, c = Chain.direct r p) ∨
        ∃ r ∈ fs, ∃ b ∈ fs, ∃ p ∈ fs, c = Chain.bound r b p) := by
  constructor
  · intro h
    cases k with
    | direct r p =>
      simp only [chainOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fr, hr, fp, hp, rfl⟩ := h
      obtain ⟨hrm, rfl⟩ := of_find?_id hr
      obtain ⟨hpm, rfl⟩ := of_find?_id hp
      exact ⟨rfl, .inl ⟨fr, hrm, fp, hpm, rfl⟩⟩
    | bound r b p =>
      simp only [chainOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fr, hr, fb, hb, fp, hp, rfl⟩ := h
      obtain ⟨hrm, rfl⟩ := of_find?_id hr
      obtain ⟨hbm, rfl⟩ := of_find?_id hb
      obtain ⟨hpm, rfl⟩ := of_find?_id hp
      exact ⟨rfl, .inr ⟨fr, hrm, fb, hbm, fp, hpm, rfl⟩⟩
  · rintro ⟨rfl, ⟨r, hr, p, hp, rfl⟩ | ⟨r, hr, b, hb, p, hp, rfl⟩⟩
    · simp only [chainOf, Chain.direct, find?_id wf hr, find?_id wf hp, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
    · simp only [chainOf, Chain.bound, find?_id wf hr, find?_id wf hb, find?_id wf hp,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]

private theorem chainOf_derivation {fs : List Located} (wf : WellFormed fs) {c : Chain}
    (hc : c ∈ derivations fs) : chainOf fs c.key = some c := by
  refine (chainOf_eq_some wf).2 ⟨rfl, ?_⟩
  rcases mem_derivations.mp hc with ⟨r, hr, p, hp, -, rfl⟩ | ⟨r, hr, b, hb, p, hp, -, rfl⟩
  · exact .inl ⟨r, hr, p, hp, rfl⟩
  · exact .inr ⟨r, hr, b, hb, p, hp, rfl⟩

private theorem chain_facts_mem {fs : List Located} {c : Chain} (hc : c ∈ derivations fs) :
    ∀ l ∈ c.requirement :: c.via ++ [c.provision], l ∈ fs := by
  rcases mem_derivations.mp hc with ⟨r, hr, p, hp, -, rfl⟩ | ⟨r, hr, b, hb, p, hp, -, rfl⟩
  · simp only [Chain.direct, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro l (rfl | rfl) <;> assumption
  · simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro l (rfl | rfl | rfl) <;> assumption

theorem graph_keeps_edges {R : Resolver} {fs : List Located} (hs : Spec.Sound R)
    (wf : WellFormed fs) : (graph R fs).map (·.edge) = (R fs).edges := by
  rw [graph, List.map_filterMap, ← List.map_inj_right fun _ _ => Option.some.inj,
    List.map_filterMap_some_eq_filter_map_isSome, List.map_congr_left (g := some) fun e he => ?_,
    List.filter_eq_self.2 (List.forall_mem_map.2 fun _ _ => rfl)]
  obtain ⟨c, hc, hk, -, -⟩ := hs fs wf e he
  rw [← hk, chainOf_derivation wf hc]
  rfl

private theorem mem_graph {R : Resolver} {fs : List Located} (hs : Spec.Sound R)
    (wf : WellFormed fs) {x : Evidence} (hx : x ∈ graph R fs) :
    x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key ∧
      x.chain.repoKey = x.edge.repoKey ∧ x.chain.through = x.edge.through := by
  simp only [graph, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, c', hc', rfl⟩ := hx
  obtain ⟨c, hc, hk, hr, ht⟩ := hs fs wf e he
  rw [← hk, chainOf_derivation wf hc] at hc'
  cases hc'
  exact ⟨hc, hk, hr, ht⟩

theorem graph_evidenced {R : Resolver} {rows : List ViewRow} {rs : List Reading}
    {fs : List Located} (hs : Spec.Sound R) (wf : WellFormed fs) (ha : Traced rows rs fs) :
    EveryEdgeEvidenced rows rs fs (graph R fs) := by
  intro x hx
  obtain ⟨hc, hk, hr, ht⟩ := mem_graph hs wf hx
  exact ⟨hc, hk, hr, ht, fun l hl => ha l (chain_facts_mem hc l hl)⟩

theorem graph_chain_facts_read {R : Resolver} {rows : List ViewRow} {rs : List Reading}
    (hs : Spec.Sound R) :
    ∀ x ∈ graph R (facts rows rs), ∀ l ∈ x.chain.requirement :: x.chain.via ++ [x.chain.provision],
      ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList := by
  intro x hx l hl
  obtain ⟨-, -, -, -, ha⟩ :=
    graph_evidenced hs (facts_wellFormed rows rs) (facts_traced rows rs) x hx
  obtain ⟨r, p, hr, hp, hp'⟩ := ha l hl
  exact ⟨r, hr, hp'.anchored hp⟩

private theorem evidence_eq {x y : Evidence} (he : x.edge = y.edge) (hc : x.chain = y.chain) :
    x = y := by
  obtain ⟨e, c⟩ := x
  obtain ⟨e', c'⟩ := y
  dsimp only at he hc
  subst he hc
  rfl

theorem eq_graph_iff {R : Resolver} {fs : List Located} (hs : Spec.Sound R) (wf : WellFormed fs)
    {g : List Evidence} :
    g = graph R fs ↔ g.map (·.edge) = (R fs).edges ∧
      ∀ x ∈ g, x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key := by
  constructor
  · rintro rfl
    exact ⟨graph_keeps_edges hs wf, fun x hx => ⟨(mem_graph hs wf hx).1, (mem_graph hs wf hx).2.1⟩⟩
  · rintro ⟨hedges, hg⟩
    rw [← graph_keeps_edges hs wf] at hedges
    have hlen : g.length = (graph R fs).length := by
      simpa only [List.length_map] using congrArg List.length hedges
    refine List.ext_getElem hlen fun i h₁ h₂ => ?_
    have he : g[i].edge = (graph R fs)[i].edge := by
      have := congrArg (·[i]?) hedges
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      exact this
    obtain ⟨hc, hk⟩ := hg _ (List.getElem_mem h₁)
    obtain ⟨hc', hk', -⟩ := mem_graph hs wf (List.getElem_mem h₂)
    exact evidence_eq he (derivations_key_inj wf hc hc' (by rw [hk, hk', he]))

end Mitos.Run
