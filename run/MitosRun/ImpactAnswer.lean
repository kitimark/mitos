module

public import Mitos.Core.Respond.Obligation
public import Mitos.Impl.Respond
public import Mitos.Proofs.Respond
public import MitosRun.Impact

@[expose] public section

/-!
The answers of `mitos impact` and `mitos path` as one `Query.Result`, for the text and for the JSON (#1391).
`respond` puts the replies of `MitosRun.Impact` in the form of `Mitos.Query.Imports`. `respond_right` says
that the result is well formed and holds those replies, and `replies_right` says that they are those of
the spec.
-/

namespace MitosRun.Impact

open Mitos
open Mitos.LeanProvider (Loc Context Reason)
open Mitos.Modules (Step Affected)
open Mitos.Query (FileRef Subject Witness ImportStep ImportReason ImportGap Reached ImportAnswer Imports Body
  Response origins look)
open Mitos.Rules.LeanImport (Plain Valid joined fileValue fileOf)
open Mitos.Impl.Modules (setOf dict distinct)
open Run (Placed)

deriving instance Hashable for FileRef, ImportReason, ImportGap

/-! ## The form of an answer -/

/-- The file of a name. `ref` gives the name back to it (`loc_ref`). -/
def loc (f : FileRef) : Loc := Modules.locOf f.repo f.path

/-- What `replies` is asked, or `none` for a query that is not about imports. -/
def question : Query.Query → Option (Request × Option String)
  | .impact (.file f) c => some (.file (loc f), c)
  | .impact (.repository r) c => some (.repo r, c)
  | .path a b n c => some (.path (loc a) (loc b) n, c)
  | _ => none

def witnessOf (a : Rules.Answer) : Witness := ⟨a.key, a.assumes, a.status⟩

def stepOf (s : Step Loc) : ImportStep := ⟨s.imp, ref s.file, s.via.map witnessOf⟩

def importGap : Modules.Gap → ImportGap
  | .context w => .context w
  | .unread f => .unread (ref f)
  | .unresolved i w => .unresolved i (importReason w)
  | .outside f => .outside (ref f)
  | .unlisted r => .unlisted r

/-- The steps that lead into the subject or into another node of the answer, so the supports of an impact.
For a path, those between its ends. -/
def used (q : Request) (r : Reply) : List (Step Loc) :=
  match q, r.found with
  | .file x, .file l =>
    let near := setOf (x :: l.map (·.node))
    r.steps.filter fun s => near.get s.file
  | .repo x, .repo l =>
    let near := setOf (l.map (·.node))
    r.steps.filter fun s => s.file.repo == x || s.file.repo != s.user.repo && near.get s.file.repo
  | .path .., .path _ x => x.between
  | _, _ => []

/-- The position of a step in `ss`, by its import and its file. -/
def place (ss : List (Step Loc)) : Impl.Modules.Ask (Step Loc) Nat :=
  let at' := dict ((ss.map fun s => (s.imp, s.file)).zipIdx)
  { get := fun s => (at'.get (s.imp, s.file)).getD 0 }

def reached (ss : List (Step Loc)) : Found → Reached
  | .unknown what => .unknown what
  | .file l => .files (l.map fun m => ⟨ref m.node, m.distance, m.supports, m.status⟩)
  | .repo l => .repositories l
  | .path n x =>
    let at' := place ss
    .routes n (x.listed.map fun l => ⟨l.routes.map (·.map at'.get), l.longer⟩) x.sole

def answerOf (q : Request) (r : Reply) : ImportAnswer :=
  let ss := used q r
  { context := r.context.name, found := reached ss r.found, steps := ss.map stepOf
    -- `distinct` turns the order around, and the order of the reply is that of the text.
    gaps := (distinct (r.coverage.gaps.map importGap)).reverse, likely := r.coverage.likely }

def bodyOf (s : Snapshot) (q : Request) (rs : List Reply) : Body :=
  .imports ⟨(contexts s).map (·.name), rs.map (answerOf q)⟩

/-- The response to a query about imports. -/
def respond (s : Snapshot) (req : Query.Request) : Response :=
  if ¬ req.Ok then .error ⟨.invalidRequest, "The request is not well formed."⟩
  else match question req.query with
    | none => .error ⟨.invalidRequest, "The query is not about imports."⟩
    | some (q, only) => match replies s q only with
      | .error e => .error e
      | .ok rs =>
        let S := s.scan
        .result (Impl.Respond.assemble s S
          (Impl.Respond.sortBy Query.Gap.order (Impl.Respond.gapsBy s S.placed)) req (bodyOf s q rs))

/-! ## Names of files -/

theorem loc_ref {f : Loc} (h : Plain f) : loc (ref f) = f := by
  obtain ⟨r, p⟩ := f
  simp only [loc, ref, Modules.locOf, String.toList_ofList, Rules.LeanImport.segments_joined h.1 h.2]

theorem ref_inj {f g : Loc} (hf : Plain f) (hg : Plain g) (h : ref f = ref g) : f = g := by
  rw [← loc_ref hf, h, loc_ref hg]

theorem segments_plain (cs : List Char) : ∀ a ∈ Rules.LeanImport.segments cs, '/' ∉ a := by
  induction cs with
  | nil => simp [Rules.LeanImport.segments]
  | cons c cs ih =>
    simp only [Rules.LeanImport.segments]
    split
    · simpa using ih
    · next hc =>
      cases e : Rules.LeanImport.segments cs with
      | nil => simp
      | cons a l =>
        rw [e] at ih
        simp only [List.modifyHead_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
        exact ⟨by simpa [Ne.symm hc] using ih.1, ih.2⟩

theorem plain_fileOf (p : Placed) : Plain (fileOf p) :=
  ⟨by simp [fileOf, Rules.LeanImport.segments_ne_nil], fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    simpa using segments_plain _ x hx⟩

theorem joined_segments (cs : List Char) :
    joined ((Rules.LeanImport.segments cs).map String.ofList) = cs := by
  induction cs with
  | nil => simp [Rules.LeanImport.segments, joined]
  | cons c cs ih =>
    have hne := Rules.LeanImport.segments_ne_nil cs
    simp only [Rules.LeanImport.segments]
    cases e : Rules.LeanImport.segments cs with
    | nil => exact absurd e hne
    | cons a l =>
      rw [e] at ih
      split
      · next hc => rw [List.map_cons, List.map_cons, joined, ← List.map_cons, ih]; simp [hc]
      · cases l <;> simp_all [joined]

theorem ref_loc (f : FileRef) : ref (loc f) = f := by
  simp [ref, loc, Modules.locOf, joined_segments]

theorem ref_fileOf (p : Placed) : ref (fileOf p) = ⟨p.repo, p.path⟩ := by
  simp [ref, fileOf, joined_segments]

/-! ## The steps -/

/-- What a step says of its import. -/
structure Known (s : Snapshot) (x : Step Loc) (p : Placed) : Prop where
  mem : p ∈ s.placed
  id : p.id = x.imp
  gap : p.gap = false
  user : x.user = fileOf p
  file : Plain x.file
  some : x.via ≠ []
  keys : (x.via.map (·.key)).Nodup
  all : ∀ a ∈ x.via, a.key.support = [x.imp] ∧ a.assumes = [p.origin] ∧ a.status = x.status

theorem known_step {s : Snapshot} {c : Context} {ss : List (Step Loc)} (hv : Valid (contexts s))
    (hc : c ∈ contexts s) (h : Modules.AreSteps (contexts s) s.scan c ss) {x : Step Loc} (hx : x ∈ ss) :
    ∃ p, Known s x p := by
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.2.1 x hx
  have key : ∀ a ∈ x.via, a.key.support = [x.imp] ∧ p.gap = false := fun a ha => by
    obtain ⟨d, hd, hk⟩ := List.mem_map.1 ((h6 a.key).1 (List.mem_map_of_mem ha))
    have hd := (List.mem_filter.1 hd).1
    have hq := (Rules.mem_derivations.1 hd).1
    obtain ⟨m, t, g, -, -, hk', -⟩ := (Rules.LeanImport.witness_iff hv hc hq).1 ⟨d, hd, hk, rfl⟩
    refine ⟨by rw [hk', h1], ?_⟩
    simp only [Rules.LeanImport.table, Rules.LeanImport.isImport, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact hq.1.1
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h4
  exact ⟨p, hp, h1.symm, (key a ha).2, h2, hv.files c hc _ h3, h4, h5,
    fun a ha => ⟨(key a ha).1, (h7 a ha).2⟩⟩

/-- What an answer needs of the steps that it names. -/
structure Named (s : Snapshot) (ss : List (Step Loc)) : Prop where
  nodup : (ss.map fun x => (x.imp, x.file)).Nodup
  known : ∀ x ∈ ss, ∃ p, Known s x p

theorem Named.sub {s : Snapshot} {ss l : List (Step Loc)} (h : Named s ss) (hn : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ ss) : Named s l where
  nodup := hn.map_on fun _ hx _ hy he => List.inj_on_of_nodup_map h.nodup (hs _ hx) (hs _ hy) he
  known x hx := h.known x (hs x hx)

/-- The evidence of a step is its import. -/
theorem Known.look {s : Snapshot} (hs : s.Ok) {x : Step Loc} {p : Placed} (h : Known s x p) {ev : List Placed}
    {is : List Nat} (ha : Mitos.Respond.Agree s ev is) (hi : x.imp ∈ is) : look ev x.imp = Option.some p := by
  refine (ha _ hi).trans ?_
  rw [← h.id]
  exact Mitos.Respond.look_eq_some (Mitos.Respond.placed_nodup hs) h.mem

theorem Named.refs {s : Snapshot} {ss : List (Step Loc)} (h : Named s ss) :
    ∀ i ∈ (ss.map stepOf).flatMap ImportStep.refs, ∃ x ∈ ss, x.imp = i := by
  intro i hi
  obtain ⟨_, hy, hi⟩ := List.mem_flatMap.1 hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨x, hx, ?_⟩
  obtain ⟨p, hp⟩ := h.known x hx
  simp only [ImportStep.refs, stepOf, List.flatMap_map, List.mem_cons, List.mem_flatMap, witnessOf] at hi
  rcases hi with rfl | ⟨a, ha, hi⟩
  · rfl
  · rw [(hp.all a ha).1] at hi; exact (List.mem_singleton.1 hi).symm

theorem Named.ok {s : Snapshot} (hs : s.Ok) {ss : List (Step Loc)} (h : Named s ss) {ev : List Placed}
    (ha : Mitos.Respond.Agree s ev ((ss.map stepOf).flatMap ImportStep.refs)) :
    ((ss.map stepOf).map fun x => (x.imp, x.file)).Nodup ∧ ∀ x ∈ ss.map stepOf, x.Ok ev := by
  constructor
  · rw [List.map_map]
    refine List.Nodup.map_on (fun x hx y hy he => ?_) (List.Nodup.of_map _ h.nodup)
    obtain ⟨p, hp⟩ := h.known x hx
    obtain ⟨q, hq⟩ := h.known y hy
    simp only [Function.comp, stepOf, Prod.mk.injEq] at he
    exact List.inj_on_of_nodup_map h.nodup hx hy (Prod.ext he.1 (ref_inj hp.file hq.file he.2))
  · intro _ hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨p, hp⟩ := h.known x hx
    have hl := hp.look hs ha (List.mem_flatMap.2 ⟨_, hy, List.mem_cons_self⟩)
    refine ⟨by simpa [stepOf] using hp.some, by simpa [stepOf, Function.comp_def, witnessOf] using hp.keys, ?_⟩
    simp only [stepOf, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, witnessOf]
    intro a hm
    obtain ⟨h1, h2, h3⟩ := hp.all a hm
    exact ⟨h1, by simp [origins, h1, h2, hl, List.eraseDups_cons], fun b hb => by rw [h3, (hp.all b hb).2.2]⟩

/-! ## The positions -/

theorem lookup_zipIdx {α : Type} [DecidableEq α] {l : List α} {k : α} (h : k ∈ l) :
    ∃ i, l.zipIdx.lookup k = some i ∧ l[i]? = some k := by
  cases hl : l.zipIdx.lookup k with
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    have := List.lookup_eq_none_iff.1 hl (l[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
    simp at this
  | some i =>
    obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 hl
    exact ⟨i, rfl, List.mem_zipIdx_iff_getElem?.1 (e ▸ by simp : (k, i) ∈ l.zipIdx)⟩

/-- The position of a step finds that step. -/
theorem place_spec {ss : List (Step Loc)} (hn : (ss.map fun x => (x.imp, x.file)).Nodup) {x : Step Loc}
    (hx : x ∈ ss) : ss[(place ss).get x]? = some x := by
  obtain ⟨i, h1, h2⟩ := lookup_zipIdx (List.mem_map_of_mem (f := fun x : Step Loc => (x.imp, x.file)) hx)
  simp only [place, Impl.Modules.dict_eq, h1, Option.getD_some]
  rw [List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨y, hy, he⟩ := h2
  rw [hy, List.inj_on_of_nodup_map hn (List.mem_of_getElem? hy) hx he]

/-! ## The routes -/

section
variable {α : Type} {ss : List (Step α)}

theorem chain_take {p t : List (Step α)} {x : Step α} {a b : α} (hp : p ≠ [])
    (h : Modules.Chain (p ++ x :: t) a b) : Modules.Chain p a x.user := by
  induction p generalizing a with
  | nil => exact absurd rfl hp
  | cons s p ih =>
    cases p with
    | nil => exact ⟨h.1, (Modules.Chain.head h.2).symm⟩
    | cons s' p => exact ⟨h.1, ih (by simp) h.2⟩

/-- Each step of a route is between its ends. -/
theorem between_of_route {a b : α} {w : List (Step α)} (h : Modules.IsRoute ss a b w) {x : Step α}
    (hx : x ∈ w) : (x.user = a ∨ Modules.Affects ss x.user a) ∧
      (x.file = b ∨ Modules.Affects ss b x.file) := by
  obtain ⟨p, t, rfl⟩ := List.append_of_mem hx
  obtain ⟨hs, hc, -⟩ := h
  constructor
  · by_cases hp : p = []
    · subst hp; exact .inl (Modules.Chain.head hc)
    · exact .inr ((chain_take hp hc).affects fun y hy => hs y (by simp [hy]))
  · have hd := hc.drop
    cases t with
    | nil => exact .inl hd.2
    | cons y t => exact .inr (Modules.Chain.affects (fun z hz => hs z (by simp [List.mem_cons.1 hz])) hd.2)

/-- The last step to a node is one of its own that `counts`. The steps that do not count lead nowhere. -/
theorem own_step {counts : Step α → Prop} (hc : ∀ s ∈ ss, counts s ∨ s.file = s.user) {x y : α}
    (h : Modules.Affects ss x y) :
    ∃ s ∈ ss, s.user = y ∧ (s.file = x ∨ counts s ∧ Modules.Affects ss x s.file) := by
  induction h with
  | single h => obtain ⟨s, hs, hf, hu⟩ := h; exact ⟨s, hs, hu, .inl hf⟩
  | tail hab h ih =>
    obtain ⟨s, hs, rfl, rfl⟩ := h
    rcases hc s hs with h | h
    · exact ⟨s, hs, rfl, .inr ⟨h, hab⟩⟩
    · rw [← h]; exact ih

theorem affects_sure {x y : α} (h : Modules.Affects (Modules.sure ss) x y) : Modules.Affects ss x y :=
  Relation.TransGen.mono (fun _ _ ⟨s, hs, k⟩ => ⟨s, (List.mem_filter.1 hs).1, k⟩) _ _ h

/-- What `Ranked` asks of an impact, in the words of the spec. -/
theorem impact_supports {counts : Step α → Prop} (hc : ∀ s ∈ ss, counts s ∨ s.file = s.user) {x : α}
    {l : List (Affected α)} (h : Modules.IsImpact counts ss x l) (hs : Modules.StatusExact ss x l) :
    (∀ m ∈ l, 1 ≤ m.distance ∧ m.supports ≠ [] ∧
      (m.status = .confirmed → ∃ s ∈ ss, s.imp ∈ m.supports ∧ s.status = .confirmed ∧
        (s.file = x ∨ counts s ∧ Modules.Affects ss x s.file))) ∧
      ∀ s ∈ ss, (s.file = x ∨ counts s ∧ Modules.Affects ss x s.file) → ∃ m ∈ l, s.imp ∈ m.supports := by
  constructor
  · intro m hm
    obtain ⟨⟨r, hl, -, hr⟩, -, -, hi⟩ := h.2.2.2 m hm
    refine ⟨?_, ?_, fun hc' => ?_⟩
    · rw [← hl]
      cases r with
      | nil => exact hr.elim
      | cons _ _ => simp
    · obtain ⟨s, hs, hu, hf⟩ := own_step hc ((h.2.2.1 m.node).1 (List.mem_map_of_mem hm))
      exact List.ne_nil_of_mem ((hi s.imp).2 ⟨s, hs, rfl, hu, hf⟩)
    · obtain ⟨s, hs, hu, hf⟩ := own_step (fun s h => hc s (List.mem_filter.1 h).1) ((hs m hm).1 hc')
      obtain ⟨hs, hc⟩ := List.mem_filter.1 hs
      have hf := hf.imp_right (And.imp_right affects_sure)
      exact ⟨s, hs, (hi s.imp).2 ⟨s, hs, rfl, hu, hf⟩, by simpa using hc, hf⟩
  · intro s hs hf
    have : Modules.Affects ss x s.user := by
      rcases hf with hf | ⟨-, hf⟩
      · exact .single ⟨s, hs, hf, rfl⟩
      · exact .tail hf ⟨s, hs, rfl, rfl⟩
    obtain ⟨m, hm, he⟩ := List.mem_map.1 ((h.2.2.1 _).2 this)
    exact ⟨m, hm, ((h.2.2.2 m hm).2.2.2 s.imp).2 ⟨s, hs, rfl, he.symm, hf⟩⟩

theorem sole_step {a b : α} {l : List Nat} (h : Modules.AreSole ss a b l) {i : Nat} (hi : i ∈ l) :
    ∃ x ∈ ss, x.imp = i ∧ (x.user = a ∨ Modules.Affects ss x.user a) ∧
      (x.file = b ∨ Modules.Affects ss b x.file) := by
  obtain ⟨h1, h2⟩ := (h.2 i).1 hi
  obtain ⟨w, hw⟩ := Modules.affects_iff_route.1 h1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Modules.sole_on_every_route h2 hw)
  exact ⟨x, hw.1 x hx, rfl, between_of_route hw hx⟩

end

/-! ## One reply -/

section
variable {s : Snapshot} {q : Request} {r : Reply}

theorem named_steps (hv : Valid (contexts s)) (hc : r.context ∈ contexts s) (hr : r.Right s q) :
    Named s r.steps := ⟨hr.1.1, fun _ => known_step hv hc hr.1⟩

theorem used_sub (hr : r.Right s q) : (used q r).Nodup ∧ ∀ x ∈ used q r, x ∈ r.steps := by
  have hn : r.steps.Nodup := .of_map _ hr.1.1
  obtain ⟨-, -, hr⟩ := hr
  unfold used
  split
  · exact ⟨hn.filter _, fun _ h => (List.mem_filter.1 h).1⟩
  · exact ⟨hn.filter _, fun _ h => (List.mem_filter.1 h).1⟩
  · next e =>
    rw [e] at hr
    obtain ⟨-, -, -, -, hb, -⟩ := hr
    exact ⟨hb.1 hn, fun x h => ((hb.2 x).1 h).1⟩
  · simp

/-- The supports of an impact are among the steps of its answer. -/
theorem supports_used (hr : r.Right s q) :
    (∀ x l, q = .file x → r.found = .file l → ∀ m ∈ l, m.supports ⊆ (used q r).map (·.imp)) ∧
      ∀ x l, q = .repo x → r.found = .repo l → ∀ m ∈ l, m.supports ⊆ (used q r).map (·.imp) := by
  obtain ⟨-, -, hr⟩ := hr
  constructor
  · rintro x l rfl e m hm i hi
    simp only [e] at hr
    obtain ⟨-, ⟨-, -, hn, hl⟩, -⟩ := hr
    obtain ⟨y, hy, rfl, -, hf⟩ := ((hl m hm).2.2.2 i).1 hi
    refine List.mem_map_of_mem ?_
    simp only [used, e, Impl.Modules.setOf_eq, List.mem_filter, List.contains_iff_mem, List.mem_cons]
    exact ⟨hy, hf.imp_right fun h => (hn _).2 h.2⟩
  · rintro x l rfl e m hm i hi
    simp only [e] at hr
    obtain ⟨-, ⟨-, -, hn, hl⟩, -⟩ := hr
    obtain ⟨y, hy, rfl, -, hf⟩ := ((hl m hm).2.2.2 i).1 hi
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    refine List.mem_map.2 ⟨z, ?_, rfl⟩
    simp only [used, e, Impl.Modules.setOf_eq, List.mem_filter, List.contains_iff_mem, Bool.or_eq_true,
      beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hz, hf.imp_right fun h => ⟨h.1, (hn _).2 h.2⟩⟩

theorem node_plain {x : Loc} {l : List (Affected Loc)} (hn : Named s r.steps)
    (hl : Modules.IsImpact (fun _ => True) r.steps x l) : ∀ m ∈ l, Plain m.node := fun m hm => by
  have := (hl.2.2.1 m.node).1 (List.mem_map_of_mem hm)
  obtain ⟨y, hy, -, he⟩ : ∃ y ∈ r.steps, True ∧ y.user = m.node := by
    cases this with
    | single h => exact h.imp fun _ h => ⟨h.1, trivial, h.2.2⟩
    | tail _ h => exact h.imp fun _ h => ⟨h.1, trivial, h.2.2⟩
  obtain ⟨p, hp⟩ := hn.known y hy
  rw [← he, hp.user]; exact plain_fileOf p

/-- The steps of an impact are those that the spec counts as supports. -/
theorem mem_used (hr : r.Right s q) (y : Step Loc) :
    (∀ x l, q = .file x → r.found = .file l →
      (y ∈ used q r ↔ y ∈ r.steps ∧ (y.file = x ∨ True ∧ Modules.Affects r.steps x y.file))) ∧
    ∀ x l, q = .repo x → r.found = .repo l →
      (y ∈ used q r ↔ y ∈ r.steps ∧ (y.file.repo = x ∨
        y.file.repo ≠ y.user.repo ∧ Modules.Affects (Modules.ofRepos r.steps) x y.file.repo)) := by
  obtain ⟨-, -, hr⟩ := hr
  constructor
  · rintro x l rfl e
    simp only [e] at hr
    simp only [used, e, Impl.Modules.setOf_eq, List.mem_filter, List.contains_iff_mem, List.mem_cons,
      hr.2.1.2.2.1, true_and]
  · rintro x l rfl e
    simp only [e] at hr
    simp only [used, e, Impl.Modules.setOf_eq, List.mem_filter, List.contains_iff_mem, Bool.or_eq_true,
      beq_iff_eq, Bool.and_eq_true, bne_iff_ne, hr.2.1.2.2.1]

/-- An impact in the form of the answer. `g` takes a step to the nodes of the impact, and `f` names a node. -/
theorem ranked {α β : Type} {g : Step Loc → Step α} {f : α → β} {inside : Nat → β → Prop} {us ss : List (Step Loc)}
    {counts : Step α → Prop} {x : α} {l : List (Affected α)}
    (hg : ∀ y, (g y).imp = y.imp ∧ (g y).status = y.status)
    (hc : ∀ y, counts y ∨ y.file = y.user) (h : Modules.IsImpact counts (ss.map g) x l)
    (hs : Modules.StatusExact (ss.map g) x l)
    (hu : ∀ y, y ∈ us ↔ y ∈ ss ∧ ((g y).file = x ∨ counts (g y) ∧ Modules.Affects (ss.map g) x (g y).file))
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a.node = f b.node → a.node = b.node)
    (hi : ∀ y ∈ us, inside y.imp (f (g y).user)) (hw : ∀ y ∈ us, ∃ a ∈ y.via, a.status = y.status) :
    Query.Ranked inside (l.map fun m => ⟨f m.node, m.distance, m.supports, m.status⟩) (us.map stepOf) := by
  obtain ⟨h1, h2⟩ := impact_supports (fun y _ => hc y) h hs
  refine ⟨?_, by simpa [Function.comp_def] using h.2.1, fun m' hm' => ?_, fun y' hy' => ?_⟩
  · rw [List.map_map]
    exact List.Nodup.map_on (fun a ha b hb he => List.inj_on_of_nodup_map h.1 ha hb (hf a ha b hb he))
      (.of_map _ h.1)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨a, b, c⟩ := h1 m hm
    refine ⟨a, b, (h.2.2.2 m hm).2.2.1, fun i hi' => ?_, fun hc' => ?_⟩
    · obtain ⟨z, hz, rfl, hn, hz'⟩ := ((h.2.2.2 m hm).2.2.2 i).1 hi'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      have hy := (hu y).2 ⟨hy, hz'⟩
      rw [(hg y).1]
      exact ⟨hn ▸ hi y hy, List.mem_map.2 ⟨_, List.mem_map_of_mem hy, rfl⟩⟩
    · obtain ⟨z, hz, hi', hz', hz''⟩ := c hc'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      have hy := (hu y).2 ⟨hy, hz''⟩
      obtain ⟨a, ha, hs⟩ := hw y hy
      exact ⟨_, List.mem_map_of_mem hy, (by rwa [(hg y).1] at hi' : y.imp ∈ m.supports), _, List.mem_map_of_mem ha,
        by rw [← hz', (hg y).2]; exact hs⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨hy, hz⟩ := (hu y).1 hy
    obtain ⟨m, hm, hi⟩ := h2 (g y) (List.mem_map_of_mem hy) hz
    exact ⟨_, List.mem_map_of_mem hm, (by rwa [(hg y).1] at hi : y.imp ∈ m.supports)⟩

/-- A route by the positions of its steps leads from its start to its end. -/
theorem follows {ev : List Placed} {ss : List (Step Loc)} (hn : (ss.map fun x => (x.imp, x.file)).Nodup)
    (hi : ∀ y ∈ ss, Query.InFile ev y.imp (ref y.user)) {w : List (Step Loc)} (hw : ∀ y ∈ w, y ∈ ss)
    {a b : Loc} (h : Modules.Chain w a b) :
    Query.Follows ev (ss.map stepOf) (w.map (place ss).get) (ref a) (ref b) := by
  induction w generalizing a with
  | nil => exact h.elim
  | cons y w ih =>
    have hy := hw y List.mem_cons_self
    have at' : (ss.map stepOf)[(place ss).get y]? = some (stepOf y) := by
      rw [List.getElem?_map, place_spec hn hy]; rfl
    cases w with
    | nil => exact ⟨_, at', h.1 ▸ hi y hy, congrArg ref h.2⟩
    | cons z w =>
      exact ⟨_, at', h.1 ▸ hi y hy, ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h.2⟩

/-- **The answer of a right reply is of the kind that was asked for**, and it agrees with its steps. -/
theorem reached_ok {req : Query.Query} {only : Option String} (hv : Valid (contexts s))
    (hc : r.context ∈ contexts s) (hr : r.Right s q) (hq : question req = some (q, only)) {ev : List Placed}
    (hev : ∀ y ∈ used q r, ∃ p, Known s y p ∧ look ev y.imp = some p) :
    (reached (used q r) r.found).Ok ev ((used q r).map stepOf) req := by
  have hn := named_steps hv hc hr
  have hu := used_sub hr
  have hm := mem_used hr
  have hnu := hn.sub hu.1 hu.2
  have stands : ∀ y ∈ used q r, Query.InFile ev y.imp (ref y.user) := fun y hy => by
    obtain ⟨p, hp, hl⟩ := hev y hy
    exact ⟨p, hl, by rw [hp.user, ref_fileOf]; exact ⟨rfl, rfl⟩⟩
  have wit : ∀ y ∈ used q r, ∃ a ∈ y.via, a.status = y.status := fun y hy => by
    obtain ⟨p, hp, -⟩ := hev y hy
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hp.some
    exact ⟨a, ha, (hp.all a ha).2.2⟩
  obtain ⟨-, -, hr⟩ := hr
  cases e : r.found with
  | unknown w =>
    have h0 : used q r = [] := by cases q <;> simp [used, e]
    have hw : w ≠ [] := by rw [e] at hr; cases q <;> exact hr.2
    rw [h0]
    cases req <;> exact ⟨hw, rfl⟩
  | file l =>
    cases q <;> simp only [e] at hr
    next x =>
    match req, hq with
    | .impact (.file f) c, hq =>
      obtain ⟨-, hl, hs⟩ := hr
      have hp := node_plain hn hl
      rw [← List.map_id r.steps] at hl hs
      exact ranked (g := id) (f := ref) (fun _ => ⟨rfl, rfl⟩) (fun _ => .inl trivial) hl hs
        (fun y => by rw [List.map_id]; exact (hm y).1 x l rfl e)
        (fun a ha b hb he => ref_inj (hp a ha) (hp b hb) he) stands wit
  | repo l =>
    cases q <;> simp only [e] at hr
    next x =>
    match req, hq with
    | .impact (.repository f) c, hq =>
      obtain ⟨-, hl, hs⟩ := hr
      have := ranked (inside := Query.InRepo ev) (f := id) (fun _ => ⟨rfl, rfl⟩) (fun y => (ne_or_eq y.file y.user)) hl hs
        (fun y => (hm y).2 x l rfl e) (fun _ _ _ _ he => he)
        (fun y hy => (stands y hy).imp fun _ h => ⟨h.1, h.2.1⟩) wit
      show Query.Ranked _ l _
      simpa using this
  | path n x =>
    cases q <;> simp only [e] at hr
    next a b k =>
    match req, hq with
    | .path f g k' c, hq =>
      cases hq
      obtain ⟨-, hk, -, hl, hb, ho⟩ := hr
      have between : ∀ z, z ∈ used (.path (loc f) (loc g) k) r ↔ _ := fun z => by
        simp only [used, e]; exact hb.2 z
      refine ⟨hk, ⟨ho.1, fun i hi => ?_⟩, fun l hm => ?_⟩
      · obtain ⟨z, hz, rfl, h⟩ := sole_step ho hi
        exact List.mem_map.2 ⟨_, List.mem_map_of_mem ((between z).2 ⟨hz, h⟩), rfl⟩
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨-, hl⟩ := hl
      obtain ⟨h1, h2, -⟩ := hl y hy
      have mem : ∀ w ∈ y.routes, ∀ z ∈ w, z ∈ used (.path (loc f) (loc g) k) r := fun w hw z hz =>
        have hw := ((h2 w).1 hw).1
        (between z).2 ⟨hw.1 z hz, between_of_route hw hz⟩
      constructor
      · refine List.Nodup.map_on (fun w hw v hv he => ?_) h1
        have back : ∀ u ∈ y.routes, (u.map (place (used (.path (loc f) (loc g) k) r)).get).map
            (fun i => (used (.path (loc f) (loc g) k) r)[i]?) = u.map some := fun u hu => by
          rw [List.map_map]
          exact List.map_congr_left fun z hz => place_spec hnu.nodup (mem u hu z hz)
        exact List.map_injective_iff.2 (fun _ _ => Option.some.inj) (by rw [← back w hw, he, back v hv])
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
        have h := (h2 w).1 hw
        refine ⟨by simpa using h.2, ?_⟩
        have := follows hnu.nodup stands (mem w hw) h.1.2.1
        rwa [ref_loc, ref_loc] at this

/-- **An answer names nothing but imports of the snapshot.** -/
theorem answer_refs (hv : Valid (contexts s)) (hc : r.context ∈ contexts s) (hr : r.Right s q) :
    ∀ i ∈ (answerOf q r).refs, ∃ p ∈ s.placed, p.id = i ∧ p.gap = false := by
  have hn := named_steps hv hc hr
  have hu := used_sub hr
  have hs := supports_used hr
  have hnu := hn.sub hu.1 hu.2
  obtain ⟨-, hg, hr⟩ := hr
  have step : ∀ x ∈ r.steps, ∃ p ∈ s.placed, p.id = x.imp ∧ p.gap = false := fun x hx =>
    have ⟨p, hp⟩ := hn.known x hx; ⟨p, hp.mem, hp.id, hp.gap⟩
  have ofUsed : ∀ i ∈ (used q r).map (·.imp), ∃ p ∈ s.placed, p.id = i ∧ p.gap = false := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact step x (hu.2 x hx)
  have imp : ∀ {p : Placed}, Rules.LeanImport.isImport p = true → p.gap = false := fun h => by
    simp only [Rules.LeanImport.isImport, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  intro i hi
  simp only [ImportAnswer.refs, answerOf, List.mem_append] at hi
  rcases hi with ((hi | hi) | hi) | hi
  · cases e : r.found with
    | unknown w => simp [e, reached, Reached.refs] at hi
    | file l =>
      cases q <;> simp only [e] at hr
      next x =>
      simp only [e, reached, Reached.refs, List.flatMap_map, List.mem_flatMap] at hi
      obtain ⟨m, hm, hi⟩ := hi
      exact ofUsed i (hs.1 x l rfl e m hm hi)
    | repo l =>
      cases q <;> simp only [e] at hr
      next x =>
      simp only [e, reached, Reached.refs, List.mem_flatMap] at hi
      obtain ⟨m, hm, hi⟩ := hi
      exact ofUsed i (hs.2 x l rfl e m hm hi)
    | path n x =>
      cases q <;> simp only [e] at hr
      simp only [e, reached, Reached.refs] at hi
      obtain ⟨x, hx, rfl, -⟩ := sole_step hr.2.2.2.2.2 hi
      exact step x hx
  · obtain ⟨x, hx, rfl⟩ := hnu.refs i hi
    exact step x (hu.2 x hx)
  · obtain ⟨g, hg', hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨g, hm, rfl⟩ := List.mem_map.1 (Proofs.Modules.mem_distinct.1 (List.mem_reverse.1 hg'))
    cases g <;> simp only [importGap, ImportGap.refs, List.mem_singleton, List.not_mem_nil] at hi
    subst hi
    have := (hg.1.2 _).1 hm
    simp only [Modules.gapsOf, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false,
      false_or, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, Modules.Gap.unresolved.injEq] at this
    obtain ⟨p, ⟨hp, hq, -⟩, _, -, rfl, -⟩ := this
    exact ⟨p, hp, rfl, imp hq⟩
  · have := (hg.2.2 i).1 hi
    simp only [Modules.likely, Rules.LeanImport.noContext, List.mem_map, List.mem_filter, Bool.and_eq_true] at this
    obtain ⟨p, ⟨⟨hp, hq, -⟩, -⟩, rfl⟩ := this
    exact ⟨p, hp, rfl, imp hq⟩

end

/-! ## The whole result -/

theorem question_query {req : Query.Query} {q : Request} {only : Option String}
    (h : question req = some (q, only)) : req.aboutImports = true ∧ req.context = only := by
  unfold question at h
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem question_none {req : Query.Query} (h : req.aboutImports = true) : ∃ q, question req = some q := by
  unfold question
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  next h1 h2 h3 =>
    cases req with
    | impact x c => cases x <;> simp_all
    | path a b n c => simp_all
    | _ => cases h

variable {s : Snapshot} {q : Request} {only : Option String} {rs : List Reply}

theorem body_ok (hs : s.Ok) {req : Query.Request} (hq : question req.query = some (q, only))
    (h : replies s q only = .ok rs) (G : List Query.Gap) :
    Proofs.Respond.BodyOk s G req (bodyOf s q rs) := by
  obtain ⟨-, hv, ho, hc, hr⟩ := replies_right hs h
  have hin : ∀ r ∈ rs, r.context ∈ contexts s := fun r hm => by
    have : r.context ∈ chosen (contexts s) q only := hc ▸ List.mem_map_of_mem hm
    unfold chosen at this
    split at this <;> exact (List.mem_filter.1 this).1
  have refs : ∀ i ∈ (bodyOf s q rs).refs, ∃ p ∈ s.placed, p.id = i ∧ p.gap = false := by
    intro i hi
    obtain ⟨a, ha, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 ha
    exact answer_refs hv (hin r hm) (hr r hm) i hi
  have hnames : (rs.map (answerOf q)).map (·.context) = (chosen (contexts s) q only).map (·.name) := by
    rw [← hc]; simp [Function.comp_def, answerOf]
  obtain ⟨h1, h2⟩ := question_query hq
  refine ⟨fun i hi => ?_, refs, fun ev _ ha _ => ⟨h1, hv.names, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, hp, rfl, -⟩ := refs i hi; exact List.mem_map_of_mem hp
  · dsimp only
    rw [hnames]
    unfold chosen
    split <;> exact List.filter_sublist.map _
  · rw [h2]
    cases only with
    | some c =>
      dsimp only
      rw [hnames, chosen, ← Function.comp_def (· == c), ← List.filter_map, List.filter_beq,
        List.count_eq_one_of_mem hv.names (ho c rfl)]
      rfl
    | none =>
      intro a ha
      obtain ⟨r, hm, rfl⟩ := List.mem_map.1 ha
      have hc : r.context ∈ chosen (contexts s) q none := hc ▸ List.mem_map_of_mem hm
      have hu := (List.mem_filter.1 hc).2
      have hr := (hr r hm).2.2
      cases e : r.found with
      | unknown w =>
        rw [e] at hr
        have : w = unknown r.context q ∧ w ≠ [] := by cases q <;> exact hr
        simp_all
      | _ => simp [answerOf, e, reached, Reached.isUnknown]
  · intro a ha'
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 ha'
    have hr := hr r hm
    have hn := (named_steps hv (hin r hm) hr).sub (used_sub hr).1 (used_sub hr).2
    have agree := (Mitos.Respond.Agree.mono (ev := ev) ha fun i hi =>
      List.mem_flatMap.2 ⟨_, ha', by
        simp only [ImportAnswer.refs, answerOf, List.mem_append]; exact .inl (.inl (.inr hi))⟩ :
      Mitos.Respond.Agree s ev (((used q r).map stepOf).flatMap ImportStep.refs))
    obtain ⟨o1, o2⟩ := hn.ok hs agree
    exact ⟨reached_ok hv (hin r hm) hr hq fun y hy => (hn.known y hy).imp fun _ hp => ⟨hp, hp.look hs agree
      (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hy, List.mem_cons_self⟩)⟩, o1, o2, List.nodup_reverse.2 (Proofs.Modules.nodup_distinct _), hr.2.1.2.1⟩

/-- The body holds the replies to the request that the spec takes (`Reply.Right`), in the form of `answerOf`,
one for each context that answers. -/
def Holds (s : Snapshot) (req : Query.Request) (b : Body) : Prop :=
  ∃ q only rs, question req.query = some (q, only) ∧ Modules.Covered s ∧
    rs.map (·.context) = chosen (contexts s) q only ∧ (∀ x ∈ rs, x.Right s q) ∧ b = bodyOf s q rs

/-- **A result holds the right replies.** It is well formed, repeats the request and gives the gaps
of the snapshot. -/
theorem respond_right (hs : s.Ok) {req : Query.Request} {r : Query.Result} (h : respond s req = .result r) :
    r.Ok ∧ r.request = req ∧ r.diagnostics = [] ∧ Mitos.Respond.CoverageExact s r ∧ Holds s req r.body := by
  unfold respond at h
  split at h
  · cases h
  next ho =>
  split at h
  · cases h
  next q only hq =>
  split at h
  · cases h
  next rs hrs =>
  cases h
  have ha := Proofs.Respond.assembled s req fun _ => bodyOf s q rs
  obtain ⟨h1, -, -, h2, h3⟩ := replies_right hs hrs
  exact ⟨ha.ok hs (body_ok hs hq hrs _) (not_not.1 ho), rfl, rfl, ⟨ha.read, ha.excluded, ha.mem_gaps⟩,
    q, only, rs, hq, h1, h2, h3, rfl⟩

/-- **An error has the right code**: `invalid_request` for a request that is not well formed, is about
something else or names no context of the snapshot, `incomplete_scan` when no extractor looked for a type that the
answer needs, and `malformed_snapshot` for contexts that no answer can tell apart. -/
theorem respond_error {req : Query.Request} {e : Query.Failure} (h : respond s req = .error e) :
    (e.code = .invalidRequest ∧ (¬ req.Ok ∨ req.query.aboutImports = false ∨
      ∃ c ∈ req.query.context, c ∉ (contexts s).map (·.name))) ∨
    (e.code = .incompleteScan ∧ req.Ok ∧ ¬ Modules.Covered s) ∨
    (e.code = .malformedSnapshot ∧ req.Ok ∧ ¬ Valid (contexts s)) := by
  unfold respond at h
  split at h
  next ho => cases h; exact .inl ⟨rfl, .inl ho⟩
  next ho =>
  have ho := not_not.1 ho
  split at h
  next hq =>
    cases h
    refine .inl ⟨rfl, .inr (.inl ?_)⟩
    by_contra hn
    obtain ⟨q, hq'⟩ := question_none (by simpa using hn)
    rw [hq] at hq'; cases hq'
  next q only hq =>
  split at h
  next e' he =>
    cases h
    simp only [replies] at he
    split at he
    next hm => cases he; exact .inr (.inl ⟨rfl, ho, fun hc => hm (missing_eq_nil_iff.2 hc)⟩)
    split at he
    next hv => cases he; exact .inr (.inr ⟨rfl, ho, fun h => by simp [valid_iff.2 h] at hv⟩)
    split at he
    next hc =>
      cases he
      refine .inl ⟨rfl, .inr (.inr ?_)⟩
      rw [(question_query hq).2]
      obtain ⟨n, hn, hc⟩ := (Option.any_eq_true _ _).1 hc
      refine ⟨n, hn, fun hm => ?_⟩
      obtain ⟨c, hm', rfl⟩ := List.mem_map.1 hm
      simpa using List.all_eq_true.1 hc c hm'
    · cases he
  · cases h

end MitosRun.Impact
