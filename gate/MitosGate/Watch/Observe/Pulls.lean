module

public import Lean.Data.Json
public import MitosGate.DecideList
public import MitosGate.Watch.Route
public import MitosGate.Watch.Observe.Posts
import all Init.Data.ByteArray.Lex

@[expose] public section

namespace MitosGate.Watch

open Lean (Json)
open Land (Pr)

structure Names where
  items : List String
  deriving DecidableEq, Repr

def Names.of (xs : List String) : Names := ⟨(DecideList.sortStrings xs).eraseDups⟩

def NamesOfIgnoresOrderAndRepeats : Prop :=
  ∀ xs ys : List String, (∀ x, x ∈ xs ↔ x ∈ ys) → Names.of xs = Names.of ys

private theorem mem_insertLine (x y : String) (ys : List String) :
    y ∈ DecideList.insertLine x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [DecideList.insertLine]
  | cons z zs ih =>
    unfold DecideList.insertLine
    split
    · simp only [List.mem_cons, ih]
      exact or_left_comm
    · simp only [List.mem_cons]

private theorem mem_sortStrings (x : String) (xs : List String) :
    x ∈ DecideList.sortStrings xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [DecideList.sortStrings]
  | cons y ys ih => simp only [DecideList.sortStrings, mem_insertLine, ih, List.mem_cons]

private theorem insertLine_sorted (x : String) (ys : List String) (h : ys.Pairwise (· ≤ ·)) :
    (DecideList.insertLine x ys).Pairwise (· ≤ ·) := by
  induction ys with
  | nil => simp [DecideList.insertLine]
  | cons y ys ih =>
    have hs := List.pairwise_cons.mp h
    unfold DecideList.insertLine
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hs.2⟩
      rcases (mem_insertLine x z ys).mp hz with rfl | hz
      · exact Std.not_gt_of_lt hlt
      · exact hs.1 z hz
    · next hge =>
      have hxy : x ≤ y := Std.not_lt.mp hge
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Std.le_trans hxy (hs.1 z hz)

private theorem sortStrings_sorted (xs : List String) :
    (DecideList.sortStrings xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [DecideList.sortStrings]
  | cons y ys ih => exact insertLine_sorted y _ ih

private theorem eraseDups_strictly_sorted :
    ∀ l : List String, l.Pairwise (· ≤ ·) → l.eraseDups.Pairwise (· < ·)
  | [], _ => by simp
  | a :: as, h => by
    have hs := List.pairwise_cons.mp h
    rw [List.eraseDups_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, eraseDups_strictly_sorted _ (hs.2.sublist List.filter_sublist)⟩
    rw [List.mem_eraseDups, List.mem_filter] at hb
    have hne : a ≠ b := fun e => by simp [e] at hb
    exact Classical.byContradiction fun hlt =>
      hne (Std.le_antisymm (hs.1 b hb.1) (Std.not_lt.mp hlt))
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Names.mem_of (xs : List String) (x : String) : x ∈ (Names.of xs).items ↔ x ∈ xs := by
  simp only [Names.of, List.mem_eraseDups, mem_sortStrings]

theorem namesOfIgnoresOrderAndRepeats : NamesOfIgnoresOrderAndRepeats := by
  intro xs ys h
  have sorted (zs : List String) : (Names.of zs).items.Pairwise (· < ·) :=
    eraseDups_strictly_sorted _ (sortStrings_sorted zs)
  have nodup (zs : List String) : (Names.of zs).items.Nodup :=
    List.Pairwise.imp (S := (· ≠ ·)) (fun {a b} (hlt : a < b) (e : a = b) =>
      Std.lt_irrefl (e ▸ hlt)) (sorted zs)
  have perm : (Names.of xs).items.Perm (Names.of ys).items :=
    (List.perm_ext_iff_of_nodup (nodup xs) (nodup ys)).mpr fun x => by
      rw [Names.mem_of, Names.mem_of, h]
  have items : (Names.of xs).items = (Names.of ys).items :=
    perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba (Std.not_gt_of_lt hab)) (sorted xs)
      (sorted ys)
  cases hx : Names.of xs
  cases hy : Names.of ys
  simp_all

structure OpenPull where
  number : Pr
  login : Option String
  author : Author
  labels : Names
  assignees : Names
  head : String
  deriving DecidableEq, Repr

inductive PullNow
  | open (p : OpenPull)
  | closed (c : ClosedPull)
  deriving DecidableEq, Repr

structure CiRun where
  id : Nat
  sha : String
  status : String
  created : Epoch
  deriving DecidableEq, Repr

inductive Run
  | pending
  | done (conclusion : String)
  deriving DecidableEq, Repr

def Run.isDone : Run → Bool
  | .done _ => true
  | .pending => false

inductive Listed
  | gate
  | prove
  | scorecard
  | coderabbit
  deriving DecidableEq, Repr

def Listed.ofName? : String → Option Listed
  | "gate" => some .gate
  | "prove" => some .prove
  | "scorecard-comment" => some .scorecard
  | "CodeRabbit" => some .coderabbit
  | _ => none

def Listed.all : List Listed := [.gate, .prove, .scorecard, .coderabbit]

structure CheckRun where
  id : Nat
  name : Option Listed
  run : Run
  deriving DecidableEq, Repr

structure HeadRead (owner : String) where
  head : OwnedHead owner
  checks : Except Excerpt (List CheckRun)
  reviews : Except Excerpt (Reading Said)
  look : Option (Except Excerpt (List CiRun))

structure Fixed where
  serverNow : Epoch
  runs : List CiRun
  pulls : List OpenPull
  closed : List ClosedPull
  main : String
  posts : List Said
  refused : List Refused

def Plan.heads (owner : String) (fixed : Fixed) : List (OwnedHead owner) :=
  (fixed.pulls.filterMap fun p => OwnedHead.of? owner p.number p.login p.head).eraseDups

def HeadsComeFromOpenPulls : Prop :=
  ∀ (owner : String) (fixed : Fixed), ∀ h ∈ Plan.heads owner fixed,
    ∃ p ∈ fixed.pulls, p.number = h.pr ∧ p.login = some owner ∧ p.head = h.sha.text

theorem headsComeFromOpenPulls : HeadsComeFromOpenPulls := by
  intro owner fixed h hh
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hh)
  obtain ⟨hl, hn, hs⟩ := OwnedHead.of?_eq_some e
  exact ⟨p, hp, hn.symm, hl, hs.symm⟩

def OutsidePullsAreNeverRead : Prop :=
  ∀ (owner : String) (fixed : Fixed) (due : OwnedHead owner → Bool) (r : Route owner) (n : Pr),
    r ∈ Plan.perHead (Plan.heads owner fixed) due → r.about = some n →
    ∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner ∧
      ∃ h : OwnedHead owner, (r = .checks h ∨ r = .reviews h ∨ r = .runsAt h) ∧ p.head = h.sha.text

theorem outsidePullsAreNeverRead : OutsidePullsAreNeverRead := by
  intro owner fixed due r n hr hn
  simp only [Plan.perHead, List.mem_flatMap] at hr
  obtain ⟨h, hh, hr⟩ := hr
  obtain ⟨p, hp, hnum, hl, hs⟩ := headsComeFromOpenPulls owner fixed h hh
  have hcase : r = .checks h ∨ r = .reviews h ∨ r = .runsAt h := by
    split at hr <;> simp at hr <;> rcases hr with rfl | rfl | rfl <;> simp
  have hpr : h.pr = n := by
    rcases hcase with rfl | rfl | rfl <;> exact Option.some.inj hn
  exact ⟨p, hp, hnum.trans hpr, hl, h, hcase, hs⟩

namespace Fixture

theorem namesKeepACommaInsideAName :
    Names.of ["needs-rebase", "a,b", "needs-rebase"] = ⟨["a,b", "needs-rebase"]⟩ := by
  decide +kernel

def openPullOf (login : Option String) (author : Author) : OpenPull :=
  ⟨7, login, author, ⟨[]⟩, ⟨[]⟩, "0123456789abcdef0123456789abcdef01234567"⟩

def fixedOf (pulls : List OpenPull) : Fixed := ⟨⟨0⟩, [], pulls, [], "", [], []⟩

theorem aPullWithNoUserIsNobodysHead :
    Plan.heads "" (fixedOf [openPullOf none .outside]) = [] := by decide +kernel

theorem aPullOfAnotherLoginIsNotAHead :
    Plan.heads "o" (fixedOf [openPullOf (some "someone") .outside]) = [] := by decide +kernel

theorem aPullOnTwoPagesIsOneHead :
    (Plan.heads "o" (fixedOf [openPullOf (some "o") .own, openPullOf (some "o") .own])).map
      (·.pr) = [7] := by decide +kernel

end Fixture

namespace Field

def arr (k : String) (j : Json) : Except String (Array Json) := do
  match (← get k j).getArr? with
  | .ok a => return a
  | .error _ => throw s!".{k}: expected a list"

def sha (k : String) (j : Json) : Except String String := do
  let s ← str k j
  if Speech.isSha s.toList then return s else throw s!".{k}: expected 40 hex digits"

def names (k inner : String) (j : Json) : Except String Names := do
  let items ← arr k j
  let mut out := #[]
  for i in [0:items.size] do
    out := out.push (← (str inner items[i]!).mapError (s!".{k}[{i}]" ++ ·))
  return Names.of out.toList

end Field

def openPullFields (owner : String) (number : Pr) (who : Option String) (c : Json) :
    Except String OpenPull := do
  let head ← (Field.get "head" c >>= Field.sha "sha").mapError (".head" ++ ·)
  return ⟨number, who, Author.of owner who, ← Field.names "labels" "name" c,
    ← Field.names "assignees" "login" c, head⟩

def openPull (owner : String) (path : String) (c : Json) : Item OpenPull :=
  match Field.login c with
  | .error e => .refusesAnswer (path ++ e)
  | .ok who =>
    match Field.nat "number" c with
    | .error e => .refusesAnswer (path ++ e)
    | .ok number =>
      match openPullFields owner number who c with
      | .ok p => .read p
      | .error e =>
        if who = some owner then .refusesAnswer (path ++ e)
        else .refused ⟨.openPull, number, some number, Excerpt.of (path ++ e)⟩

def openPulls (owner : String) (j : Json) : Except String (Reading OpenPull) :=
  collect (openPull owner) j

def pullNow (owner : String) (j : Json) : Except String PullNow := do
  let who ← Field.login j
  let number ← Field.nat "number" j
  match ← Field.str "state" j with
  | "open" => .open <$> openPullFields owner number who j
  | "closed" =>
    return .closed ⟨number, Author.of owner who, ← Field.merged j, ← Field.time "closed_at" j⟩
  | _ => throw ".state: expected open or closed"

def ciRuns (j : Json) : Except String (List CiRun) := do
  let runs ← Field.arr "workflow_runs" j
  let mut out := #[]
  for i in [0:runs.size] do
    let r := runs[i]!
    let run : Except String CiRun := do
      return ⟨← Field.nat "id" r, ← Field.str "head_sha" r, ← Field.str "status" r,
        ← Field.time "created_at" r⟩
    out := out.push (← run.mapError (s!".workflow_runs[{i}]" ++ ·))
  return out.toList

def mainSha (j : Json) : Except String String :=
  (Field.get "commit" j >>= Field.sha "sha").mapError (".commit" ++ ·)

def checkRun (r : Json) : Except String CheckRun := do
  let run ← match ← Field.get "conclusion" r with
    | .null => pure Run.pending
    | .str c => pure (Run.done c)
    | _ => throw ".conclusion: expected a string or null"
  return ⟨← Field.nat "id" r, Listed.ofName? (← Field.str "name" r), run⟩

def checkRuns (j : Json) : Except String (List CheckRun) := do
  let pages ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "expected a list of pages"
  if pages.isEmpty then throw "expected at least one page"
  let total ← (Field.nat "total_count" pages[0]!).mapError ("[0]" ++ ·)
  let mut out := #[]
  for p in [0:pages.size] do
    let count ← (Field.nat "total_count" pages[p]!).mapError (s!"[{p}]" ++ ·)
    unless count == total do
      throw s!"[{p}].total_count: expected {total}, as on the first page"
    let runs ← (Field.arr "check_runs" pages[p]!).mapError (s!"[{p}]" ++ ·)
    for i in [0:runs.size] do
      out := out.push (← (checkRun runs[i]!).mapError (s!"[{p}].check_runs[{i}]" ++ ·))
  unless out.size == total do
    throw s!"total_count is {total}, but the pages hold {out.size} check runs"
  return out.toList

end MitosGate.Watch
