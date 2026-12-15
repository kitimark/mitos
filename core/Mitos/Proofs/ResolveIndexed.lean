module

public import Mitos.Impl.Resolve
public import Std.Data.HashMap

@[expose] public section

/-!
`Impl.resolve` with its scans replaced by lookups (#1162). `resolveOne` filters every fact for
providers, and again for each binder, once per fact: O(n² · (1 + B)). Here the `provides` facts
are indexed by identity and the `binds` facts by the identity they bind from, each list in the
order of the facts, so a requirement reads only its own matches. `resolve_eq_resolveIndexed`
proves the two equal, and `@[csimp]` makes compiled code that imports this module call
`resolveIndexed`. No statement and no proof about `resolve` changes, and the kernel still reduces
`resolve` itself.

The module is under `Mitos/Proofs/`, not `Mitos/Impl/`, because its theorems are facts about
`resolve` and its helpers (#1184). A mutant in `eval/mutants/` edits `Mitos/Impl/`, and its hole
run builds every `Mitos/Impl/` module but no `Mitos/Proofs/` one. Here, a mutant of `resolveOne`
would break `resolve_eq_resolveIndexed` and read UNBOUND, not be judged against the Challenge. The
declarations keep their `Mitos.Impl` names, so the `csimp` entry is still
`Mitos.Impl.resolve_eq_resolveIndexed`. No module of the comparator's solution imports this one.
-/

namespace Mitos.Impl

/-- An identity as a key of a hash map. -/
def identKey (i : Identity) : String × String := (i.kind, i.key)

theorem identKey_inj {i j : Identity} : identKey i = identKey j ↔ i = j := by
  cases i; cases j; simp [identKey]

abbrev FactIndex := Std.HashMap (String × String) (List Located)

/-- The facts of `fs` that `keep` holds for, by `identKey` of their identity, in the order of
`fs`. -/
def indexBy (keep : Located → Bool) (fs : List Located) : FactIndex :=
  fs.foldr (fun l m =>
    if keep l then m.insert (identKey l.fact.ident) (l :: m.getD (identKey l.fact.ident) [])
    else m) {}

theorem indexBy_getD (keep : Located → Bool) (fs : List Located) (k : String × String) :
    (indexBy keep fs).getD k [] = fs.filter fun l => keep l && identKey l.fact.ident == k := by
  induction fs with
  | nil => simp [indexBy]
  | cons l fs ih =>
    simp only [indexBy, List.foldr_cons] at ih ⊢
    by_cases hk : keep l = true
    · simp only [hk, ↓reduceIte, Std.HashMap.getD_insert, Bool.true_and, List.filter_cons]
      by_cases he : identKey l.fact.ident = k
      · simp [he, ih]
      · simp [he, ih]
    · simp [hk, ih]

def isProvides (l : Located) : Bool := l.fact.kind == .provides

def isBinds (l : Located) : Bool :=
  match l.fact.kind with
  | .binds _ => true
  | _ => false

/-- The providers that binder `b` leads requirement `r` to, read from the `provides` index. -/
def boundIdx (provs : FactIndex) (r b : Located) : List Located :=
  match b.fact.kind with
  | .binds t => if t == r.fact.ident then [] else provs.getD (identKey t) []
  | _ => []

/-- The row of `resolveOne` for requirement `r`, given all its ends. -/
def assembleWith (fs : List Located) (r : Located) (direct : List Located)
    (groups : List (Located × List Located)) (req : Bool) (allEnds : List Located) :
    List Edge × List Nat :=
  (direct.map (fun p => mkEdge fs r p ((summarizeEnds allEnds).accepts p.id)) ++
    groups.flatMap (fun (b, ps) =>
      ps.map fun p => mkBoundEdge fs r b p ((summarizeEnds allEnds).accepts p.id)),
   if req && allEnds.isEmpty then [r.id] else [])

/-- The row of `resolveOne` for requirement `r`, from its providers and its binder groups. -/
def assemble (fs : List Located) (r : Located) (direct : List Located)
    (groups : List (Located × List Located)) (req : Bool) : List Edge × List Nat :=
  assembleWith fs r direct groups req (direct ++ groups.flatMap Prod.snd)

/-- `resolveOne`, with providers and binders read from the indexes. -/
def resolveOneIdx (fs : List Located) (provs binds : FactIndex) (r : Located) :
    List Edge × List Nat :=
  if r.fact.kind == .requires then
    assemble fs r (provs.getD (identKey r.fact.ident) [])
      ((binds.getD (identKey r.fact.ident) []).map fun b => (b, boundIdx provs r b)) true
  else ([], [])

def resolveIndexed : Resolver := fun fs =>
  let provs := indexBy isProvides fs;
  let binds := indexBy isBinds fs;
  let rows := fs.map (resolveOneIdx fs provs binds);
  { edges := rows.flatMap Prod.fst
    unresolved := rows.flatMap Prod.snd }

/-- A `flatMap` skips the elements whose image is empty. -/
theorem flatMap_filter_of_nil {α β : Type} {f : α → List β} (q : α → Bool)
    (h : ∀ a, q a = false → f a = []) (l : List α) : l.flatMap f = (l.filter q).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true
    · simp [hq, ih]
    · simp [hq, ih, h a (by simpa using hq)]

theorem resolveOne_eq_assemble (fs : List Located) (r : Located) :
    resolveOne fs r =
      assemble fs r (providers fs r) (fs.map fun b => (b, boundProviders fs r b))
        (isRequirement r) := rfl

/-- A group with no providers adds no edge and no end. -/
theorem assemble_filter (fs : List Located) (r : Located) (d : List Located)
    (gs : List (Located × List Located)) (req : Bool) :
    assemble fs r d (gs.filter fun g => !g.2.isEmpty) req = assemble fs r d gs req := by
  have hn : ∀ g : Located × List Located, (!g.2.isEmpty) = false → g.2 = [] := by
    intro g h; simpa using h
  have hends : (gs.filter fun g => !g.2.isEmpty).flatMap Prod.snd = gs.flatMap Prod.snd :=
    (flatMap_filter_of_nil _ hn gs).symm
  unfold assemble assembleWith
  rw [hends, ← flatMap_filter_of_nil (fun g => !g.2.isEmpty) (fun g h => by simp [hn g h]) gs]

theorem identKey_beq (i j : Identity) : (identKey i == identKey j) = (i == j) := by
  rw [Bool.eq_iff_iff]; simp [identKey_inj]

theorem providers_eq_getD {fs : List Located} {r : Located} (hr : r.fact.kind = .requires) :
    providers fs r = (indexBy isProvides fs).getD (identKey r.fact.ident) [] := by
  rw [indexBy_getD, providers]
  refine List.filter_congr fun p _ => ?_
  rw [matchesB, hr, identKey_beq]
  simp only [isProvides, beq_self_eq_true, Bool.true_and]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact eq_comm

theorem boundProviders_nil {fs : List Located} {r b : Located}
    (h : (isBinds b && identKey b.fact.ident == identKey r.fact.ident) = false) :
    boundProviders fs r b = [] := by
  unfold boundProviders
  rcases hk : b.fact.kind with _ | _ | t
  · rfl
  · rfl
  · have hne : b.fact.ident ≠ r.fact.ident := by
      simpa [isBinds, hk, identKey_inj] using h
    rw [List.filter_eq_nil_iff]
    intro p _
    simp [boundB, hne]

theorem boundProviders_eq_boundIdx {fs : List Located} {r b : Located}
    (hr : r.fact.kind = .requires) (hb : b.fact.ident = r.fact.ident) :
    boundProviders fs r b = boundIdx (indexBy isProvides fs) r b := by
  unfold boundProviders boundIdx
  rcases hk : b.fact.kind with _ | _ | t
  · rfl
  · rfl
  · by_cases htr : t = r.fact.ident
    · dsimp only
      simp only [htr, beq_self_eq_true, ↓reduceIte]
      rw [List.filter_eq_nil_iff]
      intro p _ h
      simp only [boundB, hk, htr, hr, hb, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        FactKind.binds.injEq] at h
      simp_all
      exact h.2 h.1.1.symm
    · dsimp only
      have : (t == r.fact.ident) = false := by simpa using htr
      simp only [this, Bool.false_eq_true, ↓reduceIte, indexBy_getD]
      refine List.filter_congr fun p _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [boundB, hr, hb, hk, isProvides, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        identKey_inj, FactKind.binds.injEq, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1.symm, h2⟩, fun h => htr (h1 ▸ h)⟩

theorem resolveOneIdx_eq (fs : List Located) (r : Located) :
    resolveOneIdx fs (indexBy isProvides fs) (indexBy isBinds fs) r = resolveOne fs r := by
  rw [resolveOne_eq_assemble, resolveOneIdx]
  by_cases hr : r.fact.kind = .requires
  · have hreq : isRequirement r = true := by simp [isRequirement, hr]
    simp only [hr, beq_self_eq_true, ↓reduceIte, hreq, ← providers_eq_getD hr]
    rw [← assemble_filter, ← assemble_filter fs r _ (fs.map _)]
    congr 1
    let q : Located → Bool := fun b => isBinds b && identKey b.fact.ident == identKey r.fact.ident
    have hbs : ∀ b ∈ fs.filter q,
        boundIdx (indexBy isProvides fs) r b = boundProviders fs r b := by
      intro b hb
      have := (List.mem_filter.1 hb).2
      simp only [q, Bool.and_eq_true, beq_iff_eq, identKey_inj] at this
      exact (boundProviders_eq_boundIdx hr this.2).symm
    rw [indexBy_getD, List.map_congr_left (fun b hb => by rw [hbs b hb]), List.filter_map,
      List.filter_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun b _ => ?_
    simp only [Function.comp_apply]
    by_cases hqb : q b = true
    · simp only [q] at hqb; simp [hqb]
    · have := boundProviders_nil (fs := fs) (by simpa [q] using hqb)
      simp only [q] at hqb
      simp [this]
  · have hreq : isRequirement r = false := by simp [isRequirement, hr]
    have hp : providers fs r = [] := by
      rw [providers, List.filter_eq_nil_iff]
      intro p _
      simp [matchesB, hr]
    have hb : ∀ b, boundProviders fs r b = [] := by
      intro b
      unfold boundProviders
      split
      · rw [List.filter_eq_nil_iff]; intro p _; simp [boundB, hr]
      · rfl
    have : (r.fact.kind == .requires) = false := by simpa using hr
    simp [this, assemble, assembleWith, hp, hb, hreq]

@[csimp] theorem resolve_eq_resolveIndexed : @resolve = @resolveIndexed := by
  funext fs
  have h : fs.map (resolveOne fs) =
      fs.map (resolveOneIdx fs (indexBy isProvides fs) (indexBy isBinds fs)) :=
    List.map_congr_left fun r _ => (resolveOneIdx_eq fs r).symm
  simp only [resolve, resolveIndexed, h]

end Mitos.Impl
