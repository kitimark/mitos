module

public import Mitos.Core.Spec.Observation
public import Mitos.Impl.Snapshot

public section

/-! `Impl.Snapshot.ok` decides `Snapshot.Ok`. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot

theorem distinct_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (as : List α) (seen : Std.HashSet α),
      distinct seen as = true ↔ as.Nodup ∧ ∀ a ∈ as, a ∉ seen
  | [], seen => by simp [distinct]
  | a :: as, seen => by
    have ha : (!seen.contains a) = true ↔ a ∉ seen := by
      rw [← Std.HashSet.contains_iff_mem]; simp
    rw [distinct, Bool.and_eq_true, ha, distinct_iff as, List.nodup_cons, List.forall_mem_cons]
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or]
    constructor
    · rintro ⟨h, hn, hs⟩
      exact ⟨⟨fun hk => (hs a hk).1 rfl, hn⟩, h, fun x hx => (hs x hx).2⟩
    · rintro ⟨⟨hk, hn⟩, h, hs⟩
      exact ⟨h, hn, fun x hx => ⟨fun e => hk (e ▸ hx), hs x hx⟩⟩

theorem distinct_empty {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {as : List α} : distinct ∅ as = true ↔ as.Nodup := by simp [distinct_iff]

/-! ## The ids -/

theorem idsFrom_iff : ∀ {es : List Entry} {n m : Nat}, idsFrom n es = some m ↔
    m = n + es.length ∧ es.map (·.id) = List.range' n es.length
  | [], n, m => by simp [idsFrom, eq_comm]
  | e :: es, n, m => by
    by_cases h : e.id = n
    · simp [idsFrom, h, idsFrom_iff (es := es), List.range'_succ]; omega
    · simp [idsFrom, h, List.range'_succ]

theorem fileIds_iff : ∀ {fs : List File} {n : Nat}, (fileIds n fs).isSome ↔
    (fs.flatMap (·.found)).map (·.id) = List.range' n (fs.flatMap (·.found)).length
  | [], n => by simp [fileIds]
  | f :: fs, n => by
    simp only [fileIds, Option.isSome_bind, List.flatMap_cons, List.map_append, List.length_append,
      ← List.range'_append_1]
    cases h : idsFrom n f.found with
    | none =>
      simp only [Option.any_none, Bool.false_eq_true, false_iff]
      intro he
      have := (List.append_inj he (by simp)).1
      rw [(idsFrom_iff (m := _)).2 ⟨rfl, this⟩] at h
      cases h
    | some m =>
      obtain ⟨rfl, hm⟩ := idsFrom_iff.1 h
      simp only [Option.any_some, fileIds_iff (fs := fs), hm, List.append_cancel_left_eq]

/-! ## The observations of a file -/

/-- The observations from here on, after a last site at `start` for each of `types`. -/
def After (ts : List ObsType) (start : Nat) (types : List String) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ sp ∈ site? ts e.obs, start ≤ sp.start ∧ (start = sp.start → e.obs.type ∉ types)

theorem before_iff {ts : List ObsType} {e : Entry} {sp : Span} (h : site? ts e.obs = some sp)
    (es : List Entry) :
    (∀ o ∈ es.map (·.obs), Before ts e.obs o) ↔ After ts sp.start [e.obs.type] es := by
  simp only [Before, After, h, Option.mem_def, Option.some.injEq, forall_eq', List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_singleton]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, fun c d => by have := b d.symm; omega⟩
  · rintro ⟨a, b⟩
    exact ⟨a, fun c => Nat.lt_of_le_of_ne a fun d => b d c.symm⟩

theorem foundOk_iff {ts : List ObsType} (hts : TypesOk ts) :
    ∀ {es : List Entry} {start : Nat} {types : List String},
      foundOk ts start types es = true ↔ FoundOk ts es ∧ After ts start types es
  | [], _, _ => by simp [foundOk, FoundOk, After]
  | e :: es, start, types => by
    have hf : FoundOk ts (e :: es) ↔ (Conforms ts e.obs ∧
        ∀ f ∈ e.obs.fields, f.text.utf8ByteSize = f.span.len) ∧
          (∀ o ∈ es.map (·.obs), Before ts e.obs o) ∧ FoundOk ts es := by
      simp only [FoundOk, List.forall_mem_cons, List.map_cons, List.pairwise_cons]
      tauto
    rw [hf]
    cases hs : site? ts e.obs with
    | none =>
      simp only [foundOk, hs, Bool.and_false, Bool.false_eq_true, false_iff]
      rintro ⟨⟨⟨hc, -⟩, -⟩, -⟩
      obtain ⟨_, _, _, _, _, _, _, h⟩ := site_of_conforms hts hc
      rw [hs] at h
      cases h
    | some sp =>
      have hc : Conforms ts e.obs := by
        simp only [site?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨d, hd, -⟩ := hs
        simp [Conforms, hd]
      have ha : After ts start types (e :: es) ↔
          (start ≤ sp.start ∧ (start = sp.start → e.obs.type ∉ types)) ∧ After ts start types es := by
        simp [After, hs]
      simp only [before_iff hs, ha, foundOk, hs, hc, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        true_and]
      split
      · next hlt =>
        rw [foundOk_iff hts]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h3, h2⟩, ⟨by omega, by omega⟩, fun x hx y hy => ?_⟩
          have := (h3 x hx y hy).1
          exact ⟨by omega, by omega⟩
        · rintro ⟨⟨h1, h3, h2⟩, -⟩
          exact ⟨h1, h2, h3⟩
      · next hlt =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', foundOk_iff hts]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
          refine ⟨⟨h1, fun x hx y hy => ?_, h4⟩, ⟨by omega, fun _ => by simpa using h3⟩,
            fun x hx y hy => ?_⟩
          · obtain ⟨a, b⟩ := h5 x hx y hy
            exact ⟨by omega, fun c => by have := b (by omega); simp_all⟩
          · obtain ⟨a, b⟩ := h5 x hx y hy
            exact ⟨a, fun c => fun d => b c (List.mem_cons_of_mem _ d)⟩
        · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
          have he : sp.start = start := by omega
          refine ⟨h1, ⟨he, by simpa using h5 he.symm⟩, h3, fun x hx y hy => ?_⟩
          obtain ⟨a, b⟩ := h2 x hx y hy
          obtain ⟨c, d⟩ := h6 x hx y hy
          refine ⟨c, fun e => ?_⟩
          have := b (by omega)
          simp only [List.mem_cons, not_or] at this ⊢
          exact ⟨this.1, d e⟩

theorem fileOk_iff {s : Mitos.Snapshot} (hts : ∀ x ∈ s.extractors, TypesOk x.types) (f : File) :
    fileOk s f = true ↔ f.Ok s := by
  have ht : ∀ x ts, s.types? x = some ts → TypesOk ts := fun x ts h => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hts y (List.mem_of_find?_eq_some hy)
  obtain ⟨x, repo, path, o⟩ := f
  simp only [fileOk, File.Ok, Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  cases x with
  | none => simp
  | some x =>
    cases h : s.types? x with
    | none => simp [h]
    | some ts => simp [h, foundOk_iff (ht x ts h), After]

theorem ok_iff (s : Mitos.Snapshot) : ok s = true ↔ s.Ok := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    distinct_empty, List.all_eq_true, decide_eq_true_eq, fileIds_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩
    exact ⟨a, ⟨b, c⟩, d, e, f, g, h, fun x hx => (fileOk_iff f x).1 (i x hx),
      by rw [List.range_eq_range']; exact j⟩
  · rintro ⟨a, ⟨b, c⟩, d, e, f, g, h, i, j⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, fun x hx => (fileOk_iff f x).2 (i x hx)⟩,
      by rw [List.range_eq_range'] at j; exact j⟩

end Mitos.Proofs.Snapshot
