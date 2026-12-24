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
    (p : Token × Nat) : Option Stretch :=
  letI : ∀ n, Decidable (OsName ts n) := fun n =>
    decidable_of_iff (hasName ts imports.val n = true) (by
      rw [imports.property]
      exact hasName_iff ts n)
  if Token.isReader p.1 then
    if EnvCall ts p.2 then ts[p.2 + 2]?.bind Token.path? else none
  else none

/-! ## One pass over the tokens

`osImports` and `entry?` read the token list by position, which costs the position each time. The
array versions below read each token once and are proved equal to them. -/

/-- `import` just before `j`. -/
def direct (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import")

/-- `import` and an alias just before `j`. -/
def aliased (a : Array Token) : Nat → Bool
  | 0 => false
  | 1 => false
  | i + 2 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any Token.isAlias

/-- `import` at `j - 1` and `(` at `j`: a group opens after `j`. -/
def opens (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any (Token.isPunct '(')

/-- An import group is open at `j`: an `import (` before `j` with no `)` between its `(` and `j`. -/
def Open (ts : List Token) (j : Nat) : Prop :=
  ∃ i, i + 1 < j ∧ ts[i]?.any (Token.isWord "import") = true ∧
    ts[i + 1]?.any (Token.isPunct '(') = true ∧
    ∀ k, i + 1 < k → k < j → ts[k]?.any (Token.isPunct ')') = false

theorem open_zero (ts : List Token) : ¬ Open ts 0 := by
  rintro ⟨i, h, -⟩
  omega

theorem opens_open {ts : List Token} {j : Nat} (h : opens ts.toArray j = true) :
    Open ts (j + 1) := by
  cases j with
  | zero => simp [opens] at h
  | succ i =>
    simp only [opens, List.getElem?_toArray, Bool.and_eq_true] at h
    exact ⟨i, by omega, h.1, h.2, fun k h1 h2 => by omega⟩

theorem open_succ (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    (opens ts.toArray j || (op && !(ts.toArray[j]'(by simpa using hj)).isPunct ')')) = true ↔
      Open ts (j + 1) := by
  simp only [List.getElem_toArray]
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  cases hc : ts[j].isPunct ')' with
  | true =>
    simp only [Bool.not_true, Bool.and_false, Bool.or_false]
    constructor
    · exact opens_open
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · have := hno j h (by omega)
        rw [hget] at this
        simp [hc] at this
      · have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, hop]
    constructor
    · rintro (ho | ⟨i, hi, himp, hpar, hno⟩)
      · exact opens_open ho
      · refine ⟨i, by omega, himp, hpar, fun k h1 h2 => ?_⟩
        rcases Nat.lt_or_ge k j with h | h
        · exact hno k h1 h
        · have : k = j := by omega
          subst this
          rw [hget]
          exact hc
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact Or.inr ⟨i, h, himp, hpar, fun k h1 h2 => hno k h1 (by omega)⟩
      · left
        have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]

theorem not_punct_of_string {t : Token} {c : Char} (h : t.isString = true) :
    t.isPunct c = false := by
  unfold Token.isString at h
  unfold Token.isPunct
  cases hk : t.kind <;> simp_all

/-- The scan's test at `j` is the model's `ImportPath`. -/
theorem path_iff (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    ImportPath ts j ↔
      (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) = true := by
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, hop]
  constructor
  · rintro ⟨hstr, i, hi, himp, hcase⟩
    rw [hget] at hstr
    have hstr' : ts[j].isString = true := hstr
    refine ⟨hstr', ?_⟩
    rcases hcase with rfl | ⟨rfl, hal⟩ | ⟨hpar, hno⟩
    · left; left
      simp only [direct, List.getElem?_toArray]
      exact himp
    · left; right
      simp only [aliased, List.getElem?_toArray, himp, hal, Bool.and_self]
    · right
      refine ⟨i, ?_, himp, hpar, fun k h1 h2 => hno k h2 h1⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact h
      · exfalso
        have : j = i + 1 := by omega
        subst this
        rw [hget] at hpar
        have hp : ts[i + 1].isPunct '(' = true := hpar
        rw [not_punct_of_string hstr'] at hp
        exact Bool.false_ne_true hp
  · rintro ⟨hstr, (hd | ha) | ho⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [direct] at hd
      | succ i =>
        simp only [direct, List.getElem?_toArray] at hd
        exact ⟨i, by omega, hd, Or.inl rfl⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [aliased] at ha
      | succ j =>
        cases j with
        | zero => simp [aliased] at ha
        | succ i =>
          simp only [aliased, List.getElem?_toArray, Bool.and_eq_true] at ha
          exact ⟨i, by omega, ha.1, Or.inr (Or.inl ⟨rfl, ha.2⟩)⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      obtain ⟨i, hi, himp, hpar, hno⟩ := ho
      exact ⟨i, by omega, himp, Or.inr (Or.inr ⟨hpar, fun k h2 h1 => hno k h1 h2⟩)⟩

/-- `osImports` in one pass, with `op` the flag of an open import group at `j`. -/
def osScan (a : Array Token) (j : Nat) (op : Bool) : List Nat :=
  if h : j < a.size then
    let t := a[j]
    let rest := osScan a (j + 1) (opens a j || (op && !t.isPunct ')'))
    if t.isString && (direct a j || aliased a j || op) &&
        t.plain?.any (fun k => decide (k.2 = "os".toList)) then j :: rest else rest
  else []
termination_by a.size - j

theorem osScan_eq (ts : List Token) (j : Nat) (op : Bool) (hop : op = true ↔ Open ts j) :
    osScan ts.toArray j op = (((ts.drop j).zipIdx j).filter fun p =>
      p.1.plain?.any (fun k => decide (k.2 = "os".toList)) &&
        decide (ImportPath ts p.2)).map Prod.snd := by
  rw [osScan]
  split
  · rename_i hj
    have hj' : j < ts.length := by simpa using hj
    have ih := osScan_eq ts (j + 1) _ (open_succ ts j hj' op hop)
    have hx : (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) =
        decide (ImportPath ts j) := by
      rw [Bool.eq_iff_iff, ← path_iff ts j hj' op hop, decide_eq_true_iff]
    rw [List.drop_eq_getElem_cons hj', List.zipIdx_cons, List.filter_cons]
    dsimp only
    rw [ih, List.getElem_toArray, hx, Bool.and_comm]
    split <;> rfl
  · rename_i hj
    have : ts.length ≤ j := by simpa using hj
    simp [List.drop_eq_nil_of_le this]
termination_by ts.length - j

theorem osScan_osImports (ts : List Token) : osScan ts.toArray 0 false = osImports ts := by
  rw [osScan_eq ts 0 false (by simp [open_zero]), osImports, List.drop_zero]

def hasNameA (a : Array Token) (js : List Nat) (n : Option (List Char)) : Bool :=
  js.any fun j => decide
    ((n = some "os".toList ∧ a[j - 1]?.any Token.isAlias = false) ∨
     (a[j - 1]?.any Token.isAlias = true ∧ a[j - 1]?.map Token.text = n))

/-- `EnvCall`, by array reads. -/
abbrev EnvCallA (a : Array Token) (js : List Nat) (m : Nat) : Prop :=
  a[m]?.any Token.isReader = true ∧
  a[m + 1]?.any (Token.isPunct '(') = true ∧
  a[m + 2]?.any Token.isString = true ∧
  (a[m + 3]?.any (Token.isPunct ')') = true ∨
   (a[m + 3]?.any (Token.isPunct ',') = true ∧ a[m + 4]?.any (Token.isPunct ')') = true)) ∧
  ((a[m - 1]?.any (Token.isPunct '.') = false ∧ hasNameA a js (some ['.']) = true) ∨
   (2 ≤ m ∧ a[m - 1]?.any (Token.isPunct '.') = true ∧
    (m < 3 ∨ a[m - 3]?.any (Token.isPunct '.') = false) ∧
    a[m - 2]?.any (fun t => t.kind == .ident && decide (t.text ≠ ['_'])) = true ∧
    hasNameA a js (a[m - 2]?.map Token.text) = true))

theorem envCallA_iff (ts : List Token) (m : Nat) :
    EnvCallA ts.toArray (osImports ts) m ↔ EnvCall ts m := by
  have h (n) : hasNameA ts.toArray (osImports ts) n = true ↔ OsName ts n := by
    rw [← hasName_iff]; simp only [hasNameA, hasName, List.getElem?_toArray]
  simp only [EnvCallA, EnvCall, h, List.getElem?_toArray]

def entryA? (a : Array Token) (js : List Nat) (p : Token × Nat) : Option Stretch :=
  if Token.isReader p.1 then
    if EnvCallA a js p.2 then a[p.2 + 2]?.bind Token.path? else none
  else none

theorem entryA?_eq (ts : List Token) :
    entryA? ts.toArray (osImports ts) = entry? ts ⟨osImports ts, rfl⟩ := by
  funext p
  unfold entryA? entry?
  by_cases hc : EnvCall ts p.2
  · rw [ite_eq_left ((envCallA_iff ts p.2).2 hc), ite_eq_left hc, List.getElem?_toArray]
  · rw [ite_eq_right (hc ∘ (envCallA_iff ts p.2).1), ite_eq_right hc]

def entries (ts : List Token) : List Stretch :=
  -- A generated table can contain "os" as data and no reader identifiers.
  if ts.any Token.isReader then
    let a := ts.toArray
    ts.zipIdx.filterMap (entryA? a (osScan a 0 false))
  else []

theorem entries_eq (ts : List Token) :
    entries ts = ts.zipIdx.filterMap (entry? ts ⟨osImports ts, rfl⟩) := by
  unfold entries
  split
  · simp only [osScan_osImports, entryA?_eq]
  · rename_i h
    symm
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨t, i⟩ hm
    have ht : t ∈ ts := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    have hr : ¬ Token.isReader t = true := fun hr => h (List.any_eq_true.mpr ⟨t, ht, hr⟩)
    unfold entry?
    exact ite_eq_right hr

/-- A reader name is a token of the file, so a file whose bytes hold neither name has no entry and is
not lexed. -/
def mayRead (s : String) : Bool := s.contains "Getenv" || s.contains "LookupEnv"

theorem entries_of_not_mayRead {s : String} (h : mayRead s = false) :
    entries (tokens s.toList) = [] := by
  unfold entries
  refine ite_eq_right fun hr => ?_
  obtain ⟨t, ht, hr⟩ := List.any_eq_true.1 hr
  obtain ⟨pre, post, hs, -⟩ := Models.GoLex.mem_tokens_anchor ht
  have hi : t.text <:+: s.toList := ⟨pre, post, hs.symm⟩
  simp only [mayRead, Bool.or_eq_false_iff, String.contains_string_eq_false_iff] at h
  simp only [Token.isReader, readers, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr.2 with e | e
  · exact h.1 (e ▸ hi)
  · exact h.2 (e ▸ hi)

def extractor : Mitos.Extractor where
  run s := if mayRead s then (entries (tokens s.toList)).map observation else []

theorem run_eq (s : String) : extractor.run s = (entries (tokens s.toList)).map observation := by
  simp only [extractor]
  split
  · rfl
  · rename_i h
    rw [entries_of_not_mayRead (Bool.eq_false_iff.2 h), List.map_nil]

theorem entry?_eq_some {ts : List Token} {imports : Imports ts}
    {p : Token × Nat} {e : Stretch} :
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

theorem mem_entries {cs : List Char} {e : Stretch} :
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

theorem mem_run {s : String} {o : Mitos.Observation} :
    o ∈ extractor.run s ↔ model.Holds s o := by
  simp only [run_eq, List.mem_map, mem_entries, model, eq_comm (a := o)]

theorem entries_order (cs : List Char) :
    (entries (tokens cs)).Pairwise fun a b => a.1 < b.1 := by
  have hts : (tokens cs).Pairwise fun a b => a.start < b.start :=
    Models.GoLex.tokens_sorted cs
  rw [entries_eq, List.pairwise_filterMap, List.pairwise_iff_getElem]
  intro i j hi hj hij a ha b hb
  simp only [List.getElem_zipIdx, Nat.zero_add] at ha hb
  obtain ⟨ta, hta, hpa⟩ := Option.bind_eq_some_iff.mp (entry?_eq_some.mp ha).2.2
  obtain ⟨tb, htb, hpb⟩ := Option.bind_eq_some_iff.mp (entry?_eq_some.mp hb).2.2
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hta
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp htb
  rw [path?_start hpa, path?_start hpb]
  exact Nat.add_lt_add_right (hts.rel_getElem_of_lt hi' hj' (Nat.add_lt_add_right hij 2)) 1

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Mitos.Before model.types) := by
  rw [run_eq]
  refine List.pairwise_map.2 ((entries_order s.toList).imp fun {a b} h =>
    Mitos.Before.of_lt fun x hx y hy => ?_)
  cases Option.some.inj ((site_observation a).symm.trans hx)
  cases Option.some.inj ((site_observation b).symm.trans hy)
  exact h

theorem sound : Mitos.SoundWrt Models.GoEnv.model extractor :=
  fun _ _ h => mem_run.mp h

theorem anchored : Mitos.Anchored Models.GoEnv.model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨key, h, rfl⟩ := sound s o ho
  exact ⟨conforms key, reads_read h⟩

theorem complete : Mitos.CompleteWrt Models.GoEnv.model extractor :=
  fun _ _ h => mem_run.mpr h

end GoEnv
