module

public import Cli.Links
import all Cli.Links
import all Cli.Imports

public section

/-!
# What the readers found gets into the ledger

`Read.accounted` joins the readers to `reply_all` in `Cli.Kept`: if each reader tells the truth, then in a `COMPLETE` answer no
check is missing. What a reader has to get right is `Read.Honest`. The first theorems are a part of that, on what an import means.
-/

namespace Cli
open Mitos

/-- The source folders of the packages that the package of `file` can see. -/
def nearSources (ps : List Package) (file : String) : List String :=
  ((ps.map fun p => (p.dir, sources (closure ps p.dir))).lookup (((owner? ps file).map (·.dir)).getD "")).getD []

/-- **No file that an import can mean is lost.** Each source folder that the file's own package sees counts, not only the first. -/
theorem resolver_near {ps : List Package} {has : FileSet} {file mod src : String} (hs : src ∈ nearSources ps file)
    (hf : has.contains (moduleFile src mod) = true) : moduleFile src mod ∈ resolver ps has file mod := by
  have hm : moduleFile src mod ∈ ((nearSources ps file).map (moduleFile · mod)).eraseDups.filter has.contains :=
    List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨src, hs, rfl⟩), hf⟩
  unfold resolver; dsimp only; split
  · next h => exact absurd (h ▸ hm) (by simp)
  · exact hm

/-- If nothing near fits, each package of the repository counts. So an import without a file here comes from outside. -/
theorem resolver_none {ps : List Package} {has : FileSet} {file mod : String} (h : resolver ps has file mod = []) :
    ∀ src ∈ sources ps, has.contains (moduleFile src mod) = false := by
  intro src hs
  unfold resolver at h; dsimp only at h; split at h
  · have := List.filter_eq_nil_iff.1 h _ (List.mem_eraseDups.2 (List.mem_map.2 ⟨src, hs, rfl⟩))
    simpa using this
  · next hne => exact absurd h hne

/-- It gives no file that is not there. -/
theorem resolver_there {ps : List Package} {has : FileSet} {file mod f : String} (h : f ∈ resolver ps has file mod) :
    has.contains f = true := by
  unfold resolver at h; dsimp only at h; split at h <;> exact (List.mem_filter.1 h).2

/-- What the readers have to get right about the code `W`. Lean: `headers` has each file that a check can compile, and
`resolve` has what each import means. Lake and `mitos.toml`: each build is in `builds` or under a hole. `mitos.toml` and
the scripts: each reading is in `reads`. -/
structure Read.Honest (r : Read) (W : World) : Prop where
  imports : ∀ l, W l → l.rel = "imports" → ∃ h ∈ r.headers, h.file = l.src ∧ (h.bad.isSome = true ∨ l ∈ r.importsOf h)
  builds : ∀ l, W l → l.rel = "builds" → l ∈ r.builds ∨ ∃ o ∈ r.buildHoles, o.covers (fun _ _ => true) l = true
  reads : ∀ l, W l → l.rel = "reads" → l ∈ r.reads ∨ ∃ o ∈ r.readHoles, o.covers (fun _ _ => true) l = true

theorem owner?_mem {ps : List Package} {f : String} {p : Package} (h : owner? ps f = some p) : p ∈ ps := by
  have : ∀ (l : List Package) (o : Option Package), (∀ q, o = some q → q ∈ ps) → (∀ q ∈ l, q ∈ ps) →
      ∀ q, l.foldl (fun best p => match best with
        | some b => if b.dir.length < p.dir.length then some p else best
        | none => some p) o = some q → q ∈ ps := by
    intro l
    induction l with
    | nil => intro o ho _ q hq; exact ho q hq
    | cons x l ih =>
      intro o ho hl
      refine ih _ (fun q hq => ?_) fun q hq => hl q (List.mem_cons_of_mem _ hq)
      dsimp only at hq
      split at hq
      · split at hq
        · cases hq; exact hl _ List.mem_cons_self
        · exact ho q hq
      · cases hq; exact hl _ List.mem_cons_self
  exact this _ none (by simp) (fun q hq => (List.mem_filter.1 hq).1) p h

theorem Read.unit_mem (r : Read) (f : String) : r.unit f ∈ r.units := by
  unfold Read.unit Read.units
  rw [List.mem_eraseDups]
  cases h : owner? r.packages f with
  | none => simp
  | some p => exact List.mem_append_left _ (List.mem_map.2 ⟨p, owner?_mem h, rfl⟩)

/-- **No step between the readers and the core drops a fact.** -/
theorem Read.accounted (r : Read) {W : World} (h : r.Honest W) : Accounted r.ledger checksQuery.rels W := by
  have part {u : String} (hu : u ∈ r.units) {p : Part} (hp : p ∈ [({ unit := u, who := ["Lean"], read := ["imports"], links := (r.headers.filter (r.unit ·.file == u)).flatMap r.importsOf, holes := (r.headers.filter (r.unit ·.file == u)).filterMap Read.holeOf } : Part), { unit := u, read := ["builds", "reads"] }]) :
      p ∈ r.ledger.parts := List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, hp⟩)
  intro l hl hr
  have hr : l.rel = "imports" ∨ l.rel = "builds" ∨ l.rel = "reads" := by
    have : checksQuery.rels = ["reads", "builds", "imports"] := by decide
    rw [this] at hr; simp at hr; rcases hr with h | h | h <;> simp [h]
  rcases hr with hr | hr | hr
  · obtain ⟨d, hd, hf, hi⟩ := h.imports l hl hr
    have hm : d ∈ r.headers.filter (r.unit ·.file == r.unit d.file) := List.mem_filter.2 ⟨hd, by simp⟩
    rcases hi with hb | hi
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hb
      refine .inr ⟨{ rel := "imports", src := .name d.file, why := s!"Lean could not read the imports of {d.file}: {e}" },
        List.mem_append_left _ (List.mem_flatMap.2 ⟨_, part (r.unit_mem d.file) List.mem_cons_self,
          List.mem_filterMap.2 ⟨d, hm, by simp [Read.holeOf, he]⟩⟩), ?_⟩
      simp [Hole.covers, Region.has, hr, hf]
    · exact .inl (List.mem_flatMap.2 ⟨_, part (r.unit_mem d.file) List.mem_cons_self, List.mem_flatMap.2 ⟨d, hm, hi⟩⟩)
  · rcases h.builds l hl hr with hb | ⟨o, ho, hc⟩
    · exact .inl (List.mem_flatMap.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hb⟩)
    · exact .inr ⟨o, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ List.mem_cons_self, ho⟩), hc⟩
  · rcases h.reads l hl hr with hb | ⟨o, ho, hc⟩
    · exact .inl (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hb⟩)
    · exact .inr ⟨o, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ho⟩), hc⟩

/-- The search is never for something that nobody read: `gather` has no hole of the kind "nobody read". -/
theorem Read.not_silent (r : Read) : r.ledger.silent checksQuery.rels = [] := by
  have : checksQuery.rels = ["reads", "builds", "imports"] := by decide
  refine List.eq_nil_iff_forall_not_mem.2 fun h hh => ?_
  obtain ⟨u, hu, hh⟩ := List.mem_flatMap.1 hh
  obtain ⟨x, hx, -⟩ := List.mem_map.1 hh
  obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
  rw [Bool.not_eq_true', List.any_eq_false] at hn
  rw [this] at hx
  have hy : x = "reads" ∨ x = "builds" ∨ x = "imports" := by simpa using hx
  rcases List.mem_append.1 hu with hu | hu
  · have p1 := hn { unit := u, who := ["Lean"], read := ["imports"], links := _, holes := _ }
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, List.mem_cons_self⟩))
    have p2 := hn { unit := u, read := ["builds", "reads"] }
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, by simp⟩))
    simp at p1 p2; rcases hy with rfl | rfl | rfl <;> simp_all
  · rw [List.mem_singleton] at hu; subst hu
    have p (q : Part) (hq : q ∈ [({ unit := theChecks, who := ["Lake", "mitos.toml"], read := ["builds"], links := r.builds, holes := r.buildHoles } : Part),
      { unit := theChecks, who := ["mitos.toml", "scripts"], read := ["reads"], links := r.reads, holes := r.readHoles }, { unit := theChecks, read := ["imports"] }]) :=
      hn q (List.mem_append_right _ hq)
    simp at p; rcases hy with rfl | rfl | rfl <;> simp_all

end Cli
