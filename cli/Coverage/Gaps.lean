module

public import Coverage.Stored
import all Coverage.Judge

public section

/-!
# What `mitos` cannot do, counted and put into groups

All numbers come from the stored results. Each gap is in one group, by its cause: a row of `eval/coverage/causes.tsv` that the case names, or else the
issue of the case.
-/

namespace Coverage

/-! ### Groups -/

section
variable {α κ : Type} [DecidableEq κ]

/-- What has the same key stands together. The first of a group decides where the group stands. -/
def groupBy (key : α → κ) (xs : List α) : List (κ × List α) :=
  (xs.map key).eraseDups.map fun k => (k, xs.filter (key · = k))

private theorem mem_eraseDups {k : κ} {l : List κ} : k ∈ l.eraseDups ↔ k ∈ l := by simp

private theorem nodup_eraseDups (l : List κ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) as
      simp only [List.length_cons] at h
      omega

/-- No two groups have one key. -/
theorem groupBy_keys (key : α → κ) (xs : List α) : ((groupBy key xs).map (·.1)).Nodup := by
  simpa [groupBy, Function.comp_def] using nodup_eraseDups (xs.map key)

/-- **What has a key is in the group of this key, and in no other.** -/
theorem mem_groupBy (key : α → κ) {xs : List α} {x : α} (h : x ∈ xs) (g : κ × List α) (hg : g ∈ groupBy key xs) :
    x ∈ g.2 ↔ g.1 = key x := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
  simp [h, eq_comm]

/-- So there is such a group for each. -/
theorem has_group (key : α → κ) {xs : List α} {x : α} (h : x ∈ xs) : ∃ g ∈ groupBy key xs, x ∈ g.2 :=
  ⟨(key x, xs.filter (key · = key x)), List.mem_map.2 ⟨key x, by simpa using ⟨x, h, rfl⟩, rfl⟩, by simp [h]⟩

private theorem sum_count (key : α → κ) (x : α) (ks : List κ) (hk : ks.Nodup) :
    (ks.map fun k => if key x = k then 1 else 0).sum = if key x ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hk
    simp only [List.map_cons, List.sum_cons, ih hk.2, List.mem_cons]
    by_cases h : key x = k
    · simp [h, hk.1]
    · simp [h]

/-- **The groups together have as many as there are,** also counted by any property `p`. So no gap is lost and none counts twice. -/
theorem groupBy_countP (key : α → κ) (p : α → Bool) (xs : List α) : ((groupBy key xs).map (·.2.countP p)).sum = xs.countP p := by
  have go (ks : List κ) (hk : ks.Nodup) (ys : List α) (hy : ∀ y ∈ ys, key y ∈ ks) :
      (ks.map fun k => (ys.filter (key · = k)).countP p).sum = ys.countP p := by
    induction ys with
    | nil => clear hk hy; induction ks <;> simp_all
    | cons y ys ih =>
      have here := sum_count key y ks hk
      rw [ite_eq_left (hy y (by simp))] at here
      have rest := ih fun z hz => hy z (by simp [hz])
      have split (k : κ) : ((y :: ys).filter (key · = k)).countP p =
          (ys.filter (key · = k)).countP p + (if key y = k then 1 else 0) * (if p y then 1 else 0) := by
        by_cases h : key y = k <;> cases hp : p y <;> simp [h, hp]
      simp only [split]
      have add (f g : κ → Nat) (ks : List κ) : (ks.map fun k => f k + g k * (if p y then 1 else 0)).sum = (ks.map f).sum + (ks.map g).sum * (if p y then 1 else 0) := by
        induction ks with
        | nil => simp
        | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]; omega
      rw [add, rest, here, List.countP_cons]
      simp
  simpa [groupBy, Function.comp_def] using go _ (nodup_eraseDups _) xs fun y hy => by simpa using ⟨y, hy, rfl⟩

end

/-! ### Results -/

/-- What a case is for the list of gaps: the worse of its two results. -/
def Results.worst (r : Results) : Result := if r.to.rank ≤ r.back.rank then r.to else r.back

/-- A case is a gap exactly if one of its two results is not right. -/
theorem worst_right (r : Results) : r.worst.right = true ↔ r.to.right = true ∧ r.back.right = true := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp [Results.worst, Result.right, Result.rank]

/-! ### Causes -/

/-- Why `mitos` cannot do something. -/
structure Cause where
  id : String
  issue : Option String
  says : String
  deriving DecidableEq, Repr

/-- `eval/coverage/causes.tsv`: the id, the issue or `-`, and one sentence. -/
def causesOf (text : String) : Except String (List Cause) :=
  ((text.splitOn "\n").zipIdx 1).foldlM (init := []) fun causes (line, n) => do
    if line == "" || line.startsWith "#" then return causes
    let (id, issue, says) ← match line.splitOn "\t" with
      | [id, issue, says] => pure (id, issue, says)
      | _ => throw s!"line {n}: it does not have an id, an issue and a sentence with a tab between them"
    if id == "" || says == "" then throw s!"line {n}: the id or the sentence is empty"
    unless issue == "-" || issue.startsWith "#" && (issue.drop 1).all (·.isDigit) do throw s!"line {n}: {issue} is neither an issue such as #12 nor -"
    if causes.any (·.id == id) then throw s!"line {n}: {id} is there twice"
    return causes ++ [⟨id, if issue == "-" then none else some issue, says⟩]

#guard (causesOf "# x\na\t#1\tb c\nb\t-\td\n").toOption == some [⟨"a", some "#1", "b c"⟩, ⟨"b", none, "d"⟩]
#guard [ "a\tb\tc", "a\t-", "a\t-\tb\na\t-\tc", "\t-\tb"].all fun t => (causesOf t).toOption.isNone

/-! ### As text -/

/-- In percent with one digit after the point, rounded. -/
def percent (n all : Nat) : String :=
  if all == 0 then "-" else let t := (2000 * n + all) / (2 * all); s!"{t / 10}.{t % 10}%"

#guard [percent 1 3, percent 2 3, percent 0 5, percent 5 5, percent 1 2000, percent 0 0] == ["33.3%", "66.7%", "0.0%", "100.0%", "0.1%", "-"]

/-- One line of a table. -/
def cells (cs : List String) : String := s!"| {" | ".intercalate cs} |"

/-- The columns after the first ones: how many are right, and how many of each other result. -/
def resultColumns : List String := ["all", "right", "missed", "resolved", "open", "too wide", "error"]

def resultCells (rs : List Result) : List String :=
  let each (n : Nat) := if n == 0 then "0" else s!"{n} ({percent n rs.length})"
  toString rs.length :: each (rs.countP (·.right)) :: [Result.missed, .resolved, .open_, .tooWide, .error].map fun r => each (rs.count r)

/-- **The columns of a line add up to its first number.** -/
theorem columns_sum (rs : List Result) :
    rs.countP (·.right) + rs.count .missed + rs.count .resolved + rs.count .open_ + rs.count .tooWide + rs.count .error = rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.count_cons, List.countP_cons, List.length_cons]
    generalize rs.countP (·.right) = right at ih ⊢
    cases r <;> simp +decide only [reduceIte] <;> omega

/-- A gap: what was asked, the worst result, and its cause, if somebody wrote one down. -/
structure Gap where
  asked : String
  result : Result
  cause : Option String

/-- The gaps by their cause, as a table and then with their names. The largest group comes first, and what has no cause yet comes last. -/
def causesText (causes : List Cause) (gaps : List Gap) : String :=
  let groups := (groupBy (·.cause) gaps).mergeSort fun a b => if a.1.isNone || b.1.isNone then a.1.isSome else a.2.length ≥ b.2.length
  let about (c : Option String) : String × String × String := match c with
    | none => ("no cause yet", "-", "nobody has looked why")
    | some id => match causes.find? (·.id == id) with
      | some c => (id, c.issue.getD "-", c.says)
      | none => (id, id, "only the issue says why")
  let line := fun ((c, gs) : Option String × List Gap) =>
    let (id, issue, says) := about c
    let n (r : Result) := toString (gs.countP (·.result == r))
    cells [id, issue, toString gs.length, n .missed, n .resolved, n .open_, n .tooWide, n .error, says]
  let all (r : Result) := toString (gaps.countP (·.result == r))
  "\n".intercalate (
    [cells ["Cause", "Issue", "Gaps", "missed", "resolved", "open", "too wide", "error", "What is really the reason"], cells (["---", "---"] ++ List.replicate 6 "---:" ++ ["---"])] ++
    groups.map line ++ [cells ["**all**", "", toString gaps.length, all .missed, all .resolved, all .open_, all .tooWide, all .error, s!"{groups.length} groups, and each gap is in one"], ""] ++
    groups.map fun (c, gs) => s!"- {(about c).1}: {", ".intercalate (gs.map (·.asked))}")

end Coverage
