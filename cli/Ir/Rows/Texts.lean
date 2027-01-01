module

public import Ir.Solved
public import Ir.Rows.Basic

public section

/-!
# The texts at a place, by the exact rule

`Only` follows no text. But it has each way from one place to another, so the texts of a place are what the steps write on the ways to it. `Text` is the meaning,
`texts` looks for them, and nobody trusts it: `textsOk` looks at what it found, and if that is not enough, nothing is known. `words_found` says that nothing is missing.

Only the places that a name needs are looked at.
-/

namespace Ir.Rows
open Ir Std

@[expose] def unknown : Val := .mix ["", ""]
/-- What nobody knows, and what a library gives, can be each text. -/
@[expose] def strangeVal : Val → Bool | .any => true | .obj o _ => decide (o = Only.outside) || Only.Name.isBox o | _ => false
@[expose] def strange (vs : List Val) : Bool := vs.any strangeVal

/-- **The texts that can be at a place**, if only what gets outside can be called from there. `us` has the texts, and `qs` are the units that the exact rule was asked for. -/
inductive Text (L : Only.Rules) (K : Only.Code) (us qs : List Unit) : Name → Val → Prop
  | is {d v} : (∃ u ∈ us, Step.is d v ∈ u.steps) → v.words = true → Text L K us qs d v
  | link {a q v} : Only.Only L K qs (.link a q) → Text L K us qs a v → Text L K us qs q v
  | join {d a b v w} : (∃ u ∈ us, Step.join d a b ∈ u.steps) → Text L K us qs a v → Text L K us qs b w → Text L K us qs d (v.join w)
  | lib {p v} : Only.Only L K qs (.put p v) → strangeVal v = true → Text L K us qs p unknown

/-- A place by its number, or by its name if nothing leads there. -/
inductive Spot where | nr (i : Nat) | name (n : Name)
  deriving BEq, Hashable, DecidableEq, Inhabited

@[expose] def spot (X : Only.Ans) (p : Name) : Spot := match X.place[p]? with | some i => .nr i | none => .name p

abbrev Table := Spot → Option (List Val)

/-! ### When one text says at least as much as another -/

/-- `["a", "b"]` is each text that begins with `a` and ends with `b`. -/
@[expose] def coversB (u v : Val) : Bool := u == v || match u.pieces with
  | [p, q] => match v.pieces.head?, v.pieces.getLast? with
    | some a, some b => p.toList.isPrefixOf a.toList && q.toList.isSuffixOf b.toList && (v.pieces.length != 1 || p.toList.length + q.toList.length ≤ a.toList.length)
    | _, _ => false
  | _ => false
@[expose] def covered (us : List Val) (v : Val) : Bool := us.contains unknown || us.any (coversB · v)

theorem lang_first {p ps s} (h : Lang (p :: ps) s) : ∃ r, s.toList = p.toList ++ r := by
  obtain ⟨_, _, e, ⟨rfl, rfl⟩ | ⟨x, t, h, rfl⟩⟩ := h.inv <;> cases e
  · exact ⟨[], by simp⟩
  · exact ⟨(x ++ t).toList, by simp⟩

theorem lang_last {ps s b} (h : Lang ps s) (e : ps.getLast? = some b) : ∃ r, s.toList = r ++ b.toList := by
  induction h with
  | one => simp at e; subst e; exact ⟨[], by simp⟩
  | @more p x t ps h ih =>
    have : ps ≠ [] := fun n => by subst n; exact h.nil
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil this
    obtain ⟨r, hr⟩ := ih (by simpa [List.getLast?_cons_cons] using e)
    exact ⟨p.toList ++ x.toList ++ r, by simp [hr]⟩

theorem covers_lang {u v : Val} (h : coversB u v = true) {s} (l : Lang v.pieces s) : Lang u.pieces s := by
  simp only [coversB, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact l
  split at h
  · rename_i p q hu
    rw [hu]
    split at h
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix] at h
      obtain ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, n⟩ := h
      -- It is enough that `s` is `p`, something, and `q`.
      suffices ∃ m, s.toList = p.toList ++ (m ++ q.toList) by
        obtain ⟨m, hm⟩ := this
        have : s = p ++ (String.ofList m ++ q) := by apply String.toList_inj.1; simp [hm]
        rw [this]; exact .more .one
      cases hv : v.pieces with
      | nil => simp [hv] at ha
      | cons c cs =>
        rw [hv] at ha hb n l; simp at ha; subst ha
        cases cs with
        | nil =>
          simp at hb; subst hb
          have := l.single; subst this
          have n := n.resolve_left (by simp)
          have len : p.toList.length ≤ b'.length := by have := congrArg List.length hb'; simp at this n; omega
          obtain ⟨m, hm⟩ := List.prefix_of_prefix_length_le (l₁ := p.toList) (l₂ := b') ⟨a', ha'⟩ ⟨q.toList, hb'⟩ len
          exact ⟨m, by rw [← hb', ← hm]; simp⟩
        | cons d ds =>
          obtain ⟨_, _, e, ⟨e', -⟩ | ⟨x, t, h, rfl⟩⟩ := l.inv <;> cases e
          · cases e'
          obtain ⟨r, hr⟩ := lang_last h (by simpa [List.getLast?_cons_cons] using hb)
          exact ⟨a' ++ x.toList ++ r ++ b', by simp [hr, ← ha', ← hb']⟩
    · cases h
  · cases h

theorem covered_lang {us : List Val} {v : Val} (h : covered us v = true) : ∃ u ∈ us, ∀ s, Lang v.pieces s → Lang u.pieces s := by
  simp only [covered, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with h | ⟨u, hu, h⟩
  · exact ⟨_, h, fun s _ => by have := Val.lang_any s; simpa [Val.pieces, unknown] using this⟩
  · exact ⟨u, hu, fun _ => covers_lang h⟩

/-! ### The check -/

/-- All that is at the first spot is at the second one, if somebody asks for the second. -/
@[expose] def flows (T : Table) (a q : Spot) : Bool := match T q with
  | none => true
  | some vs => match T a with | none => false | some ws => ws.all (covered vs)

@[expose] def textsOk (X : Only.Ans) (us : List Unit) (T : Table) : Bool :=
  us.all (fun u => u.steps.all fun
    | .is d v => !v.words || match T (spot X d) with | none => true | some vs => covered vs v
    | .join d a b => match T (spot X d) with
      | none => true
      | some vs => match T (spot X a), T (spot X b) with
        -- It is enough if it holds with one or both sides not known: a text that grows in a loop is found so.
        | some as, some bs => vs.contains unknown || [as, [unknown]].any fun as => [bs, [unknown]].any fun bs => as.all fun v => bs.all fun w => covered vs (v.join w)
        | _, _ => false
    | _ => true) &&
  (List.range X.to.size).all (fun i => (Only.at' X.to i).list.all fun j => flows T (.nr i) (.nr j)) &&
  (List.range X.vals.size).all fun i => match T (.nr i) with
    | none => true
    | some vs => vs.contains unknown || (Only.at' X.vals i).list.all fun k => (X.val[k]?).all (!strangeVal ·)

theorem join_mono {u u' v v' : Val} (h : ∀ s, Lang v.pieces s → Lang u.pieces s) (h' : ∀ s, Lang v'.pieces s → Lang u'.pieces s) :
    ∀ s, Lang (v.join v').pieces s → Lang (u.join u').pieces s := by
  intro s l; obtain ⟨a, b, ha, hb, e⟩ := Val.lang_join.1 l; exact Val.lang_join.2 ⟨a, b, h a ha, h' b hb, e⟩

/-- **No text is missing in a table that passes the check.** -/
theorem text_found {L : Only.Rules} {K : Only.Code} {X : Only.Ans} {us qs : List Unit} {T : Table} (cl : Only.closed L K X qs = true) (ok : textsOk X us T = true)
    {p v} (h : Text L K us qs p v) : ∀ vs, T (spot X p) = some vs → ∃ u ∈ vs, ∀ s, Lang v.pieces s → Lang u.pieces s := by
  simp only [textsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  induction h with
  | @is d v h w =>
    intro vs hv; obtain ⟨u, hu, hs⟩ := h
    have := o1 u hu _ hs; simp only [w, Bool.not_true, Bool.false_or, hv] at this
    exact covered_lang this
  | @join d a b v w h _ _ i1 i2 =>
    intro vs hv; obtain ⟨u, hu, hs⟩ := h
    have := o1 u hu _ hs; simp only [hv] at this
    split at this
    · rename_i as bs ha hb
      obtain ⟨x, hx, l1⟩ := i1 _ ha; obtain ⟨y, hy, l2⟩ := i2 _ hb
      have any (v : Val) : ∀ s, Lang v.pieces s → Lang unknown.pieces s := fun s _ => Val.lang_any s
      have : ∃ x y : Val, covered vs (x.join y) = true ∧ (∀ s, Lang v.pieces s → Lang x.pieces s) ∧ ∀ s, Lang w.pieces s → Lang y.pieces s := by
        rcases Bool.or_eq_true_iff.1 this with h | h
        · exact ⟨x, y, Bool.or_eq_true_iff.2 (.inl h), l1, l2⟩
        · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.all_eq_true, List.mem_singleton, forall_eq] at h
          rcases h with (h | h) | h | h
          · exact ⟨x, y, h x hx y hy, l1, l2⟩
          · exact ⟨x, _, h x hx, l1, any w⟩
          · exact ⟨_, y, h y hy, any v, l2⟩
          · exact ⟨_, _, h, any v, any w⟩
      obtain ⟨x, y, this, l1, l2⟩ := this
      obtain ⟨z, hz, l⟩ := covered_lang this
      exact ⟨z, hz, fun s h => l s (join_mono l1 l2 s h)⟩
    · cases this
  | @link a q v h _ ih =>
    intro vs hv
    have has := Only.only_found L K cl h
    simp only [Only.Ans.Has] at has
    split at has
    · rename_i i j ha hq
      have sa : spot X a = .nr i := by simp [spot, ha]
      have sq : spot X q = .nr j := by simp [spot, hq]
      rw [sa] at ih; rw [sq] at hv
      rcases Bool.or_eq_true_iff.1 has with e | e
      · rw [beq_iff_eq.1 e] at ih; exact ih vs hv
      · have small : i < X.to.size := by
          apply Classical.byContradiction; intro n
          simp [Only.at', Array.getElem?_eq_none (Nat.le_of_not_lt n), Only.Bag.has] at e
        have := o2 i small j (Only.Bag.has_list e)
        simp only [flows, hv] at this
        split at this
        · cases this
        · rename_i ws hw
          obtain ⟨x, hx, l⟩ := ih ws hw
          obtain ⟨z, hz, l'⟩ := covered_lang (List.all_eq_true.1 this x hx)
          exact ⟨z, hz, fun s h => l' s (l s h)⟩
    · cases has
  | @lib p v h st =>
    intro vs hv
    have has := Only.only_found L K cl h
    simp only [Only.Ans.Has] at has
    split at has
    · rename_i i k hp hk
      have sp : spot X p = .nr i := by simp [spot, hp]
      rw [sp] at hv
      have small : i < X.vals.size := by
        apply Classical.byContradiction; intro n
        simp [Only.at', Array.getElem?_eq_none (Nat.le_of_not_lt n), Only.Bag.has] at has
      have := o3 i small; simp only [hv] at this
      rcases Bool.or_eq_true_iff.1 this with h | h
      · exact ⟨_, List.contains_iff_mem.1 h, fun _ l => l⟩
      · have val : X.val[k]? = some v := by
          have cl := cl
          simp only [Only.closed, Bool.and_eq_true, List.all_eq_true] at cl
          exact beq_iff_eq.1 (cl.1.1.2 (v, k) (HashMap.mem_toList_iff_getElem?_eq_some.2 hk))
        have := List.all_eq_true.1 h k (Only.Bag.has_list has)
        simp [val, st] at this
    · cases has

/-! ### The search. Nothing here is trusted. -/

/-- More than this is as good as not known. -/
def most : Nat := 150

/-- The places in the order in which a walk over what they rest on leaves them, and for each one the ring that it is in. -/
def ringsOf (n : Nat) (rests : Nat → List Nat) : List Nat × Array Nat := Id.run do
  let mut on : Array (List Nat) := Array.replicate n []
  for i in [0:n] do for j in rests i do on := on.modify j (i :: ·)
  let mut seen := Array.replicate n false
  let mut order : List Nat := []
  for r in [0:n] do
    if seen[r]! then continue
    seen := seen.set! r true
    let mut stack := [(r, rests r)]
    repeat match stack with
      | [] => break
      | (x, []) :: more => order := x :: order; stack := more
      | (x, y :: ys) :: more =>
        stack := (x, ys) :: more
        if !seen[y]! then seen := seen.set! y true; stack := (y, rests y) :: stack
  let mut ring := Array.replicate n n
  for r in order do
    if ring[r]! != n then continue
    let mut stack := [r]
    ring := ring.set! r r
    repeat match stack with
      | [] => break
      | x :: more =>
        stack := more
        for y in on[x]! do if ring[y]! == n then ring := ring.set! y r; stack := y :: stack
  return (order, ring)

/-- The texts at the spots that these places need. A text that is put together from itself, as in a loop, has a part that is not known. -/
def texts (X : Only.Ans) (us : List Unit) (seeds : List Name) : HashMap Spot (List Val) := Id.run do
  let mut says : HashMap Spot (List Val) := ∅
  let mut joins : HashMap Spot (List (Spot × Spot)) := ∅
  for u in us do for s in u.steps do
    match s with
    | .is d v => if v.words then let d := spot X d; says := says.insert d (v :: says.getD d [])
    | .join d a b => let d := spot X d; joins := joins.insert d ((spot X a, spot X b) :: joins.getD d [])
    | _ => pure ()
  let mut back : Array (Array Nat) := Array.replicate X.vals.size #[]
  for i in [0:X.to.size] do for j in X.to[i]!.list do back := back.modify j (·.push i)
  -- All spots that are needed, with a number, and what each one rests on.
  let mut nr : HashMap Spot Nat := ∅
  let mut spots : Array Spot := #[]
  for p in seeds do let s := spot X p; if !nr.contains s then nr := nr.insert s spots.size; spots := spots.push s
  let mut links : Array (Array Nat) := #[]
  let mut pairs : Array (Array (Nat × Nat)) := #[]
  let mut k := 0
  repeat
    if k ≥ spots.size then break
    let s := spots[k]!
    let mut ls := #[]
    let mut ps := #[]
    for t in (match s with | .nr i => (back[i]?.getD #[]).toList.map Spot.nr | .name _ => []) do
      if !nr.contains t then nr := nr.insert t spots.size; spots := spots.push t
      ls := ls.push nr[t]!
    for (a, b) in joins.getD s [] do
      for t in [a, b] do if !nr.contains t then nr := nr.insert t spots.size; spots := spots.push t
      ps := ps.push (nr[a]!, nr[b]!)
    links := links.push ls; pairs := pairs.push ps; k := k + 1
  let n := spots.size
  let (ls, ps) := (links, pairs)
  let (_, rings) := ringsOf n fun i => ls[i]!.toList ++ ps[i]!.toList.flatMap fun (a, b) => [a, b]
  -- A ring is cut where it puts something to a text, and not where it puts "" there. What is a ring still is cut everywhere.
  let bare (i : Nat) := says.getD spots[i]! [] == [.text ""] && ls[i]!.isEmpty && ps[i]!.isEmpty
  let cuts := (Array.range n).map fun i => ps[i]!.any fun (a, b) => (rings[a]! == rings[i]! && !bare b) || (rings[b]! == rings[i]! && !bare a)
  let (order, left) := ringsOf n fun i => ls[i]!.toList ++ if cuts[i]! then [] else ps[i]!.toList.flatMap fun (a, b) => [a, b]
  let cut (i x : Nat) : Bool := rings[x]! == rings[i]! && (cuts[i]! || left[x]! == left[i]!)
  let mut on : Array (Array Nat) := Array.replicate n #[]         -- who rests on it
  for i in [0:n] do
    for j in links[i]! do on := on.modify j (·.push i)
    for (a, b) in pairs[i]! do on := on.modify a (·.push i); on := on.modify b (·.push i)
  let mut vals : Array (List Val) := Array.replicate n []
  for i in [0:n] do
    let lib := match spots[i]! with | .nr j => (Only.at' X.vals j).list.any fun k => (X.val[k]?).any strangeVal | .name _ => false
    vals := vals.set! i ((if lib then [unknown] else []) ++ says.getD spots[i]! []).eraseDups
  -- What a spot rests on comes first, so most of it is done in one pass.
  let mut todo := order.reverse
  let mut waits := Array.replicate n true
  -- What a library gives can be each text, and the others there say nothing more. A text that only comes here and is not known leaves the others as they are.
  let mut full := vals.map (· == [unknown])
  let maybe : HashSet Nat := .ofList (us.flatMap fun u => u.steps.flatMap fun | .join _ a b => [a, b].filterMap fun x => if x.text.endsWith ifAny then nr[spot X x]? else none | _ => [])
  repeat
    let i :: more := todo | break
    todo := more
    waits := waits.set! i false
    let old := vals[i]!
    if full[i]! then continue
    let mut set : HashSet Val := HashSet.ofList old
    let mut new := old
    for j in links[i]! do for v in vals[j]! do if !set.contains v then set := set.insert v; new := v :: new
    for (a, b) in pairs[i]! do
      -- A part without any text is a number, or comes from a caller that nobody sees.
      let part (x : Nat) := if maybe.contains x && vals[x]!.isEmpty then [] else if cut i x || vals[x]!.isEmpty then [unknown] else vals[x]!
      if (part a).length * (part b).length > most then new := unknown :: new; set := set.insert unknown else
      for v in part a do for w in part b do
        let z := v.join w
        let z := if z.pieces.length > 12 || z.pieces.any (·.length > 2000) then unknown else z
        if !set.contains z then set := set.insert z; new := z :: new
    if new.length > most then new := [unknown]; full := full.set! i true
    if new.length != old.length || full[i]! then
      vals := vals.set! i new
      for j in on[i]! do if !waits[j]! then waits := waits.set! j true; todo := j :: todo
  return (List.range n).foldl (fun m i => m.insert spots[i]! vals[i]!) ∅

/-- The spots that the check refuses. -/
def refused (X : Only.Ans) (us : List Unit) (T : Table) : List Spot := Id.run do
  let mut out := []
  for u in us do for s in u.steps do match s with
    | .is d v => if v.words then if let some vs := T (spot X d) then unless covered vs v do out := spot X d :: out
    | .join d a b => if let some vs := T (spot X d) then
      let ok := match T (spot X a), T (spot X b) with
        | some as, some bs => vs.contains unknown || [as, [unknown]].any fun as => [bs, [unknown]].any fun bs => as.all fun v => bs.all fun w => covered vs (v.join w)
        | _, _ => false
      unless ok do out := spot X d :: out
    | _ => pure ()
  for i in [0:X.to.size] do for j in X.to[i]!.list do unless flows T (.nr i) (.nr j) do out := .nr j :: out
  for i in [0:X.vals.size] do if let some vs := T (.nr i) then
    unless vs.contains unknown || (Only.at' X.vals i).list.all fun k => (X.val[k]?).all (!strangeVal ·) do out := .nr i :: out
  return out

/-- What the check refuses is not known, and the rest stays. -/
def settled (X : Only.Ans) (us : List Unit) (t : HashMap Spot (List Val)) : HashMap Spot (List Val) := Id.run do
  let mut t := t
  for _ in [0:100] do
    if textsOk X us (t[·]?) then return t
    for s in refused X us (t[·]?) do t := t.insert s [unknown]
  return t

/-! ### What the names ask for -/

structure Words where
  ans : Only.Ans
  table : HashMap Spot (List Val)

/-- If the check refuses what was found, no text is known. -/
def words (X : Only.Ans) (us : List Unit) (seeds : List Name) : Words :=
  let t := settled X us (texts X us seeds)
  { ans := X, table := if textsOk X us (t[·]?) then t else ∅ }

/-- What is there that is no text. -/
def Words.others (W : Words) (p : Name) : List Val := match W.ans.place[p]? with | some i => (Only.at' W.ans.vals i).list.filterMap (W.ans.val[·]?) | none => []
/-- The same texts, and a text or a mix in any case. -/
@[expose] def tidy (v : Val) : Val := match v.pieces with | [s] => .text s | ps => .mix ps
theorem tidy_pieces (v : Val) : (tidy v).pieces = v.pieces := by
  obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil v.pieces_ne
  cases ps <;> (unfold tidy; rw [e]; rfl)
/-- The texts at a place. One that nobody asked for before is not known. -/
def Words.texts (W : Words) (p : Name) : List Val := ((W.table[spot W.ans p]?).getD [unknown]).map tidy
/-- All values at a place, with the texts. -/
def Words.vals (W : Words) (p : Name) : List Val := W.others p ++ W.texts p

/-- **Each text that can be at a place is one of its values**, or a part of it is not known. -/
theorem words_found {L : Only.Rules} {K : Only.Code} {X : Only.Ans} {us qs : List Unit} (seeds : List Name) (cl : Only.closed L K X qs = true) {p v}
    (h : Text L K us qs p v) : ∃ u, tidy u ∈ (words X us seeds).vals p ∧ ∀ s, Lang v.pieces s → Lang u.pieces s := by
  have dark : ∃ u ∈ ([unknown] : List Val), ∀ s, Lang v.pieces s → Lang u.pieces s :=
    ⟨unknown, by simp, fun s _ => by have := Val.lang_any s; simpa [Val.pieces, unknown] using this⟩
  suffices ∃ u ∈ ((words X us seeds).table[spot X p]?).getD [unknown], ∀ s, Lang v.pieces s → Lang u.pieces s by
    obtain ⟨u, hu, l⟩ := this; exact ⟨u, List.mem_append_right _ (List.mem_map_of_mem hu), l⟩
  unfold words; simp only
  split
  · rename_i ok
    cases e : (settled X us (texts X us seeds))[spot X p]? with
    | none => simpa [e] using dark
    | some vs => simpa [e] using text_found cl ok h vs e
  · simpa using dark

/-- info: 'Ir.Rows.words_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words_found

end Ir.Rows
