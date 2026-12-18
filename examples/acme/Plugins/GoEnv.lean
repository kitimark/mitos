module

public import Mitos.Core
public import Models.GoEnv

public section

namespace GoEnv

open Models.GoLex Models.GoEnv

/-- Check import syntax only for literals that can name the os package.
    Share these positions across all reader calls in this file. -/
def osImports (ts : List Token) : List Nat :=
  (ts.zipIdx.filter fun p =>
    p.1.plain?.any (fun k => decide (k.2 = "os".toList)) &&
      decide (ImportPath ts p.2)).map Prod.snd

def hasName (ts : List Token) (js : List Nat) (n : Option (List Char)) : Bool :=
  js.any fun j => decide
    ((n = some "os".toList ∧ ts[j - 1]?.any Token.isAlias = false) ∨
     (ts[j - 1]?.any Token.isAlias = true ∧ ts[j - 1]?.map Token.text = n))

theorem hasName_iff (ts : List Token) (n : Option (List Char)) :
    hasName ts (osImports ts) n = true ↔ OsName ts n := by
  simp only [hasName, List.any_eq_true, decide_eq_true_eq, osImports, List.mem_map,
    List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨⟨t, j⟩, ⟨hm, hp, hi⟩, rfl⟩, hn⟩
    refine ⟨j, (List.mem_zipIdx' hm).1, hi, ?_, hn⟩
    rw [List.mk_mem_zipIdx_iff_getElem?.1 hm]
    exact hp
  · rintro ⟨j, hj, hi, hp, hn⟩
    have ht := List.getElem?_eq_getElem hj
    refine ⟨j, ⟨(ts[j], j), ⟨List.mk_mem_zipIdx_iff_getElem?.2 ht, ?_, hi⟩, rfl⟩, hn⟩
    rw [ht] at hp
    exact hp

/-- The precomputed positions for this particular token stream. -/
abbrev Imports (ts : List Token) := { js : List Nat // js = osImports ts }

/-- Check the indexed token before doing any list lookups. Only a reader name
can start a call, and its sole argument is two tokens later. -/
def entry? (ts : List Token) (imports : Imports ts)
    (p : Token × Nat) : Option Entry :=
  letI : ∀ n, Decidable (OsName ts n) := fun n =>
    decidable_of_iff (hasName ts imports.val n = true) (by
      rw [imports.property]
      exact hasName_iff ts n)
  if Token.isReader p.1 then
    if EnvCall ts p.2 then ts[p.2 + 2]?.bind Token.path? else none
  else none

def entries (ts : List Token) : List Entry :=
  -- A generated table can contain "os" as data and no reader identifiers.
  if ts.any Token.isReader then
    ts.zipIdx.filterMap (entry? ts ⟨osImports ts, rfl⟩)
  else []

theorem entries_eq (ts : List Token) :
    entries ts = ts.zipIdx.filterMap (entry? ts ⟨osImports ts, rfl⟩) := by
  unfold entries
  split
  · rfl
  · rename_i h
    symm
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨t, i⟩ hm
    have ht : t ∈ ts := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    have hr : ¬ Token.isReader t = true := fun hr => h (List.any_eq_true.mpr ⟨t, ht, hr⟩)
    unfold entry?
    exact if_neg hr

def extractor : Mitos.Extractor where
  run s := (entries (tokens s.toList)).map fact

theorem entry?_eq_some {ts : List Token} {imports : Imports ts}
    {p : Token × Nat} {e : Entry} :
    entry? ts imports p = some e ↔ Token.isReader p.1 = true ∧ EnvCall ts p.2 ∧
      ts[p.2 + 2]?.bind Token.path? = some e := by
  unfold entry?
  split
  · rename_i hr
    split
    · rename_i hc
      exact ⟨fun h => ⟨hr, hc, h⟩, fun h => h.2.2⟩
    · simp [*]
  · simp [*]

theorem mem_entries {cs : List Char} {e : Entry} :
    e ∈ entries (tokens cs) ↔ Reads cs e := by
  rw [entries_eq, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t, m⟩, hm, he⟩
    exact ⟨m, (List.mem_zipIdx' hm).1, (entry?_eq_some.mp he).2⟩
  · rintro ⟨m, hm, hc, he⟩
    have ht := List.getElem?_eq_getElem hm
    refine ⟨((tokens cs)[m], m), List.mk_mem_zipIdx_iff_getElem?.2 ht,
      entry?_eq_some.mpr ⟨?_, hc, he⟩⟩
    simpa [ht] using hc.1

theorem mem_run {s : String} {f : Mitos.Fact} :
    f ∈ extractor.run s ↔ model.Holds s f := by
  simp only [extractor, List.mem_map, mem_entries, model, eq_comm (a := f)]

/-- Each lexer step consumes a nonempty piece of text. Every subsequent token
starts at or beyond the end of that piece, even when comments are skipped. -/
theorem lex_order (n : Nat) (cs : List Char) (start : Nat) :
    (lex.go n cs start).Pairwise fun a b => a.start < b.start := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lex.go]
    | cons c cs =>
      have hs := (step_spec (c :: cs) (by simp)).2
      rcases hstep : step (c :: cs) with ⟨k, text, rest⟩
      rw [hstep] at hs
      rw [lex.go, hstep]
      cases k with
      | none => exact ih rest _
      | some kind =>
        refine List.pairwise_cons.2 ⟨?_, ih rest _⟩
        intro t ht
        obtain ⟨pre, _, _, h⟩ := lex.go_anchor _ _ _ t ht
        have hpos : 0 < Mitos.utf8Len text := by
          cases text with
          | nil => exact (hs rfl).elim
          | cons d ds =>
            rw [Mitos.utf8Len_cons]
            exact Nat.add_pos_left d.utf8Size_pos _
        change start < t.start
        rw [h]
        omega

/-- A key starts one byte after its opening quote or backquote. -/
theorem path_start {t : Token} {e : Entry} (h : Token.path? t = some e) :
    e.1 = t.start + 1 := by
  unfold Token.path? at h
  split at h
  · rename_i o p hp
    split at h
    · contradiction
    · cases h
      unfold Token.plain? at hp
      split at hp
      · split at hp <;> cases hp <;> rfl
      · split at hp <;> cases hp <;> rfl
      · contradiction
  · contradiction

theorem entries_order (cs : List Char) :
    (entries (tokens cs)).Pairwise fun a b => a.1 < b.1 := by
  have hts : (tokens cs).Pairwise fun a b => a.start < b.start :=
    (lex_order (cs.length + 1) cs 0).filter _
  rw [entries_eq, List.pairwise_filterMap, List.pairwise_iff_getElem]
  intro i j hi hj hij a ha b hb
  simp only [List.getElem_zipIdx, Nat.zero_add] at ha hb
  obtain ⟨ta, hta, hpa⟩ := Option.bind_eq_some_iff.mp (entry?_eq_some.mp ha).2.2
  obtain ⟨tb, htb, hpb⟩ := Option.bind_eq_some_iff.mp (entry?_eq_some.mp hb).2.2
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hta
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp htb
  rw [path_start hpa, path_start hpb]
  exact Nat.add_lt_add_right (hts.rel_getElem_of_lt hi' hj' (Nat.add_lt_add_right hij 2)) 1

theorem anchored : Mitos.Anchored extractor := by
  intro s
  refine ⟨Mitos.InFileOrder.of_lt ?_, fun _ hf => holds_anchored (mem_run.mp hf)⟩
  exact (entries_order s.toList).map fact fun _ _ h => h

theorem sound : Mitos.SoundWrt Models.GoEnv.model extractor :=
  fun _ _ hf => mem_run.mp hf

theorem complete : Mitos.CompleteWrt Models.GoEnv.model extractor :=
  fun _ f hf => ⟨f, mem_run.mpr hf, rfl, rfl⟩

end GoEnv
