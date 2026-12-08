module

public import MitosGate.Land
public import MitosGate.Speech.Syntax
public import MitosGate.Watch.Time
import all Init.Data.Repr
import all Init.Data.List.SplitOn.Basic

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

def segChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.'

abbrev SafeSegment (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ s.toList.all segChar = true

structure Repo where
  owner : String
  name : String
  ok : SafeSegment owner ∧ SafeSegment name

def Repo.parse? (s : String) : Option Repo :=
  match Base.Text.splitStr '/' s with
  | [o, n] => if h : SafeSegment o ∧ SafeSegment n then some ⟨o, n, h⟩ else none
  | _ => none

structure Sha40 where
  text : String
  ok : Speech.isSha text.toList = true

instance : DecidableEq Sha40 := fun a b =>
  if h : a.text = b.text then isTrue (by cases a; cases b; simp_all) else isFalse (by
    intro e; cases e; exact h rfl)

def Sha40.of? (s : String) : Option Sha40 :=
  if h : Speech.isSha s.toList = true then some ⟨s, h⟩ else none

def Sha40.short (s : Sha40) : String := String.ofList (s.text.toList.take 7)

structure OwnedHead (owner : String) where
  pr : Pr
  sha : Sha40
  deriving DecidableEq

def OwnedHead.of? (owner : String) (pr : Pr) (login : Option String) (sha : String) :
    Option (OwnedHead owner) :=
  if login = some owner then (Sha40.of? sha).map (⟨pr, ·⟩) else none

theorem OwnedHead.of?_eq_some {owner : String} {pr : Pr} {login : Option String} {sha : String}
    {h : OwnedHead owner} (e : OwnedHead.of? owner pr login sha = some h) :
    login = some owner ∧ h.pr = pr ∧ h.sha.text = sha := by
  unfold OwnedHead.of? at e
  split at e
  · next hl =>
    unfold Sha40.of? at e
    split at e
    · simp only [Option.map_some, Option.some.injEq] at e
      subst e
      exact ⟨hl, rfl, rfl⟩
    · simp at e
  · simp at e

inductive Route (owner : String)
  | main
  | runs
  | openPulls
  | closedIssuesSince (t : Epoch)
  | issueCommentsSince (t : Epoch)
  | reviewCommentsSince (t : Epoch)
  | checks (h : OwnedHead owner)
  | reviews (h : OwnedHead owner)
  | runsAt (h : OwnedHead owner)
  | pull (n : Pr)

def Repo.api (repo : Repo) (rest : String) : String :=
  s!"repos/{repo.owner}/{repo.name}/{rest}"

def Route.path {owner : String} (repo : Repo) : Route owner → String
  | .main => repo.api "branches/main"
  | .runs => repo.api "actions/workflows/ci.yml/runs?per_page=100"
  | .openPulls => repo.api "pulls?state=open&per_page=100"
  | .closedIssuesSince t =>
    repo.api s!"issues?state=closed&sort=updated&direction=desc&since={iso t}&per_page=100"
  | .issueCommentsSince t => repo.api s!"issues/comments?since={iso t}&per_page=100"
  | .reviewCommentsSince t => repo.api s!"pulls/comments?since={iso t}&per_page=100"
  | .checks h => repo.api s!"commits/{h.sha.text}/check-runs?per_page=100"
  | .reviews h => repo.api s!"pulls/{h.pr}/reviews?per_page=100"
  | .runsAt h => repo.api s!"actions/workflows/ci.yml/runs?head_sha={h.sha.text}&per_page=5"
  | .pull n => repo.api s!"pulls/{n}"

def Route.paged {owner : String} : Route owner → Bool
  | .main | .runs | .runsAt _ | .pull _ => false
  | .openPulls | .closedIssuesSince _ | .issueCommentsSince _ | .reviewCommentsSince _
  | .checks _ | .reviews _ => true

def Route.headers {owner : String} : Route owner → Bool
  | .main => true
  | _ => false

def Route.argv {owner : String} (repo : Repo) (r : Route owner) : List String :=
  ["api"] ++ (if r.paged then ["--paginate", "--slurp"] else []) ++
    (if r.headers then ["--include"] else []) ++ [r.path repo]

def Route.about {owner : String} : Route owner → Option Pr
  | .checks h | .reviews h | .runsAt h => some h.pr
  | .pull n => some n
  | _ => none

def Route.turn {owner : String} : Route owner → Nat
  | .main => 0
  | .runs => 1
  | .openPulls => 2
  | .closedIssuesSince _ | .issueCommentsSince _ | .reviewCommentsSince _ => 3
  | .checks _ | .reviews _ | .runsAt _ => 4
  | .pull _ => 5

def Plan.clock (owner : String) : Route owner := .main

def Plan.fixed (owner : String) (since : Epoch) : List (Route owner) :=
  [.runs, .openPulls, .closedIssuesSince since, .issueCommentsSince since,
    .reviewCommentsSince since]

def Plan.perHead {owner : String} (heads : List (OwnedHead owner)) (due : OwnedHead owner → Bool) :
    List (Route owner) :=
  heads.flatMap fun h => [.checks h, .reviews h] ++ (if due h then [.runsAt h] else [])

private theorem turn_of_perHead {owner : String} (heads : List (OwnedHead owner))
    (due : OwnedHead owner → Bool) : ∀ r ∈ Plan.perHead heads due, r.turn = 4 := by
  intro r hr
  simp only [Plan.perHead, List.mem_flatMap] at hr
  obtain ⟨h, _, hr⟩ := hr
  split at hr <;> simp at hr <;> rcases hr with rfl | rfl | rfl <;> rfl

theorem Plan.runsInTurnOrder (owner : String) (since : Epoch) (heads : List (OwnedHead owner))
    (due : OwnedHead owner → Bool) :
    ((Plan.clock owner :: Plan.fixed owner since ++ Plan.perHead heads due).map Route.turn).Pairwise
      (· ≤ ·) := by
  have h4 := turn_of_perHead heads due
  have hp : ((Plan.perHead heads due).map Route.turn).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list fun a ha b hb => by
      rw [h4 a ha, h4 b hb]
      exact Nat.le_refl _
  have hle : ∀ t ∈ (Plan.perHead heads due).map Route.turn, 3 ≤ t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    rw [h4 r hr]
    decide
  simp only [Plan.clock, Plan.fixed, List.cons_append, List.nil_append, List.map_cons, Route.turn,
    List.pairwise_cons, List.mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hp⟩ <;> intro t ht <;>
    (repeat (rcases ht with rfl | ht <;> try omega)) <;> have := hle t ht <;> omega

def pathChar (c : Char) : Bool :=
  segChar c || c == '/' || c == '?' || c == '=' || c == '&' || c == ':'

def OnlyRestReads : Prop :=
  ∀ (owner : String) (repo : Repo) (r : Route owner),
    (r.argv repo).head? = some "api" ∧ (r.path repo).startsWith "repos/" = true ∧
    ∀ a ∈ r.argv repo, a = "api" ∨ a = "--paginate" ∨ a = "--slurp" ∨ a = "--include" ∨
      a = r.path repo

private theorem Repo.toList_api (repo : Repo) (rest : String) :
    (repo.api rest).toList = "repos/".toList ++
      (repo.owner.toList ++ '/' :: (repo.name.toList ++ '/' :: rest.toList)) := by
  simp [Repo.api, toString, String.toList_append]

private theorem Route.path_eq_api {owner : String} (repo : Repo) (r : Route owner) :
    ∃ rest, r.path repo = repo.api rest := by
  cases r <;> exact ⟨_, rfl⟩

theorem onlyRestReads : OnlyRestReads := by
  intro owner repo r
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨rest, h⟩ := Route.path_eq_api repo r
    rw [h]
    exact String.startsWith_string_iff.mpr (by rw [Repo.toList_api]; exact List.prefix_append _ _)
  · intro a ha
    simp only [Route.argv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | ha) | ha) | rfl
    · exact .inl rfl
    · split at ha <;> simp at ha
      rcases ha with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · split at ha <;> simp at ha
      exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr rfl)))

def SegmentsAreSafe : Prop :=
  ∀ (owner : String) (repo : Repo) (r : Route owner), (r.path repo).all pathChar = true

private theorem pathChar_of_isDigit {c : Char} (h : c.isDigit = true) : pathChar c = true := by
  simp [pathChar, segChar, Char.isAlphanum, h]

private theorem all_pathChar_of_segment {s : String} (h : SafeSegment s) :
    s.toList.all pathChar = true :=
  List.all_eq_true.mpr fun c hc => by
    simp [pathChar, List.all_eq_true.mp h.2.2.2 c hc]

private theorem all_pathChar_toDigits (n : Nat) : (Nat.toDigits 10 n).all pathChar = true :=
  List.all_eq_true.mpr fun _ hc =>
    pathChar_of_isDigit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem all_pathChar_padChars (width n : Nat) : (padChars width n).all pathChar = true := by
  simp only [padChars, List.all_append, Bool.and_eq_true, all_pathChar_toDigits, and_true]
  exact List.all_eq_true.mpr fun c hc => by rw [List.eq_of_mem_replicate hc]; decide

private theorem all_pathChar_iso (t : Epoch) : (iso t).toList.all pathChar = true := by
  have dash : pathChar '-' = true := by decide +kernel
  have colon : pathChar ':' = true := by decide +kernel
  have tee : pathChar 'T' = true := by decide +kernel
  have zed : pathChar 'Z' = true := by decide +kernel
  rw [iso, String.toList_ofList, isoChars]
  generalize civilFromDays (t.seconds / 86400) = c
  obtain ⟨y, m, d⟩ := c
  simp only [List.all_append, List.all_cons, List.all_nil, all_pathChar_padChars, dash, colon, tee,
    zed, Bool.and_self]

private theorem all_pathChar_repr (n : Nat) : (Nat.repr n).toList.all pathChar = true := by
  rw [Nat.toList_repr]
  exact all_pathChar_toDigits n

private theorem all_pathChar_sha (s : Sha40) : s.text.toList.all pathChar = true := by
  have hex : "0123456789abcdef".toList.all pathChar = true := by decide
  have ok := s.ok
  simp only [Speech.isSha, Bool.and_eq_true] at ok
  exact List.all_eq_true.mpr fun c hc =>
    List.all_eq_true.mp hex c (List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 c hc))

theorem segmentsAreSafe : SegmentsAreSafe := by
  intro owner repo r
  rw [String.all_bool_eq]
  have api : ∀ rest : String, rest.toList.all pathChar = true →
      (repo.api rest).toList.all pathChar = true := by
    intro rest h
    rw [Repo.toList_api]
    simp only [List.all_append, List.all_cons, Bool.and_eq_true]
    exact ⟨by decide, all_pathChar_of_segment repo.ok.1, by decide,
      all_pathChar_of_segment repo.ok.2, by decide, h⟩
  cases r <;> refine api _ ?_ <;>
    first
    | decide +kernel
    | (simp only [toString, String.toList_append, List.all_append, Bool.and_eq_true,
        all_pathChar_iso, all_pathChar_repr, all_pathChar_sha, and_true]
       decide +kernel)

def PollCallsBounded : Prop :=
  ∀ (owner : String) (since : Epoch) (heads : List (OwnedHead owner)) due,
    (Plan.clock owner :: Plan.fixed owner since ++ Plan.perHead heads due).length ≤
      6 + 3 * heads.length

theorem pollCallsBounded : PollCallsBounded := by
  intro owner since heads due
  have h : (Plan.perHead heads due).length ≤ 3 * heads.length := by
    induction heads with
    | nil => simp [Plan.perHead]
    | cons h hs ih =>
      simp only [Plan.perHead, List.flatMap_cons, List.length_append] at ih ⊢
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  simp only [Plan.clock, Plan.fixed, List.length_cons, List.length_append, List.length_nil]
  omega

namespace Fixture

def repo : Repo := ⟨"kitimark", "mitos", by decide⟩

def head : OwnedHead "kitimark" :=
  ⟨636, ⟨"5378d57cc72409e59eeb17198047dcbb12c6dd1f", by decide⟩⟩

theorem mainAsksForTheHeaders :
    (Route.main : Route "kitimark").argv repo =
      ["api", "--include", "repos/kitimark/mitos/branches/main"] := by decide +kernel

theorem closesAreReadFromTheIssuesRoute :
    (Route.closedIssuesSince ⟨1795428728⟩ : Route "kitimark").argv repo =
      ["api", "--paginate", "--slurp",
        "repos/kitimark/mitos/issues?state=closed&sort=updated&direction=desc&since=2026-11-23T10:12:08Z&per_page=100"] := by
  decide +kernel

theorem aHeadsChecksNameItsSha :
    (Route.checks head).argv repo =
      ["api", "--paginate", "--slurp",
        "repos/kitimark/mitos/commits/5378d57cc72409e59eeb17198047dcbb12c6dd1f/check-runs?per_page=100"] := by
  decide +kernel

theorem aHeadsReviewsNameItsPull :
    (Route.reviews head).argv repo =
      ["api", "--paginate", "--slurp", "repos/kitimark/mitos/pulls/636/reviews?per_page=100"] := by
  decide +kernel

theorem aRepoNameWithASlashIsRefused : (Repo.parse? "kitimark/mitos/x").isNone = true := by
  decide +kernel

theorem aDotDotOwnerIsRefused : (Repo.parse? "../mitos").isNone = true := by decide +kernel

theorem aSlashIsNoSegmentChar : segChar '/' = false := by decide +kernel

end Fixture

end MitosGate.Watch
