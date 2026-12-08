module

public import MitosGate.Watch.View.Health
public import MitosGate.Watch.Feed
import all Init.Data.Repr

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

structure Shared where
  repo : String
  owner : String
  gen : String
  polls : Nat
  view : View
  feed : Feed
  main : String
  ages : KeyMap (Pr × String) HeadAge
  lastTry : PollerTime
  lastOk : PollerTime
  failStreak : Nat
  lastError : Excerpt
  deriving DecidableEq

def Shared.start (repo owner gen : String) : Shared :=
  { repo, owner, gen, polls := 0, view := {}, feed := Feed.start, main := "", ages := [],
    lastTry := ⟨0⟩, lastOk := ⟨0⟩, failStreak := 0, lastError := Excerpt.of "" }

def Shared.Inv (s : Shared) : Prop := s.feed.PollsBelow s.polls ∧ s.feed.WF ∧ s.view.WF

instance Shared.decideInv (s : Shared) : Decidable s.Inv := by unfold Shared.Inv; infer_instance

def Shared.checked? (s : Shared) : Option {s : Shared // s.Inv} :=
  if h : s.Inv then some ⟨s, h⟩ else none

inductive Poll (owner : String)
  | ok (now : PollerTime) (fixed : Fixed) (reads : List (HeadRead owner))
  | failed (now : PollerTime) (why : Excerpt)

def Shared.gone (s : Shared) (fixed : Fixed) : List Pr :=
  (s.view.pulls.filter fun (n, p) => p.author == .own && fixed.pulls.all (·.number != n) &&
    fixed.closed.all (·.number != n)).map (·.1)

def Shared.plan (r : Rules) (owner : String) (s : Shared) (now : PollerTime) (serverNow : Epoch)
    (fixed : Fixed) : List (Route owner) :=
  Plan.clock owner :: Plan.fixed owner (s.feed.sinceAt serverNow) ++
    Plan.perHead (Plan.heads owner fixed) (Plan.due r now s.ages fixed.runs) ++
    (s.gone fixed).map .pull

def Fixed.withPulls (fixed : Fixed) (answers : List PullNow) : Fixed :=
  { fixed with
    pulls := fixed.pulls ++ answers.filterMap fun | .open p => some p | .closed _ => none
    closed := fixed.closed ++ answers.filterMap fun | .closed c => some c | .open _ => none }

def Shared.reviewsOf {owner : String} (reads : List (HeadRead owner)) : List (Reading Said) :=
  reads.map fun h => match h.reviews with
    | .ok rs => rs
    | .error _ => ⟨[], []⟩

def Shared.facts (owner : String) (fixed : Fixed) (reads : List (HeadRead owner)) : List Fact :=
  let reviews := Shared.reviewsOf reads
  ((fixed.posts ++ reviews.flatMap (·.items)).filter fun p => p.login == owner && counts p).map
      (Fact.post ∘ Post.of) ++
    fixed.closed.map .closed ++
    (fixed.refused ++ reviews.flatMap (·.refused)).map fun x => .refused x fixed.serverNow

def Shared.headKeys (owner : String) (fixed : Fixed) : List (Pr × String) :=
  ((Plan.heads owner fixed).filter fun h => fixed.closed.all (·.number != h.pr)).map
    fun h => (h.pr, h.sha.text)

def Shared.readAt {owner : String} (reads : List (HeadRead owner)) (k : Pr × String) :
    Option (HeadRead owner) :=
  reads.find? fun x => x.head.pr == k.1 && x.head.sha.text == k.2

def HeadAge.next {owner : String} (now : PollerTime) (fixed : Fixed) (prev : Option HeadAge)
    (read : Option (HeadRead owner)) (sha : String) : HeadAge :=
  let base := prev.getD { firstSeen := now }
  { firstSeen := base.firstSeen
    look :=
      if fixed.runs.any (·.sha == sha) then .runFound
      else match read.bind (·.look) with
        | some (.ok runs) => if runs.any (·.sha == sha) then .runFound else .noRunFound
        | _ => base.look
    misses := HeadRoute.all.map fun route => (route,
      match read.bind (·.ok? route) with
      | some true => 0
      | some false => base.missesOf route + 1
      | none => base.missesOf route) }

def Shared.nextAges {owner : String} (now : PollerTime) (prev : KeyMap (Pr × String) HeadAge)
    (fixed : Fixed) (reads : List (HeadRead owner)) : KeyMap (Pr × String) HeadAge :=
  KeyMap.ofList ((Shared.headKeys owner fixed).map fun k =>
    (k, HeadAge.next now fixed (prev.get? k) (Shared.readAt reads k) k.2))

def Shared.step (r : Rules) (owner : String) (s : Shared) : Poll owner → Shared
  | .failed now why =>
    { s with lastTry := now, failStreak := s.failStreak + 1, lastError := why }
  | .ok now fixed reads =>
    let ages := Shared.nextAges now s.ages fixed reads
    { s with
      polls := s.polls + 1
      view := View.of r now s.view fixed reads ages
      feed := s.feed.add (s.polls + 1) fixed.serverNow (Shared.facts owner fixed reads)
      main := fixed.main
      ages, lastTry := now, lastOk := now, failStreak := 0 }

theorem Shared.plan_length (r : Rules) (owner : String) (s : Shared) (now : PollerTime)
    (serverNow : Epoch) (fixed : Fixed) :
    (s.plan r owner now serverNow fixed).length ≤
      6 + 3 * (Plan.heads owner fixed).length + s.view.pulls.length := by
  have h := pollCallsBounded owner (s.feed.sinceAt serverNow) (Plan.heads owner fixed)
    (Plan.due r now s.ages fixed.runs)
  have hg : (s.gone fixed).length ≤ s.view.pulls.length := by
    simp only [Shared.gone, List.length_map]
    exact List.length_filter_le _ _
  simp only [Shared.plan, List.length_append, List.length_map, List.length_cons] at h ⊢
  omega

theorem Shared.plan_inTurnOrder (r : Rules) (owner : String) (s : Shared) (now : PollerTime)
    (serverNow : Epoch) (fixed : Fixed) :
    ((s.plan r owner now serverNow fixed).map Route.turn).Pairwise (· ≤ ·) := by
  have h5 : ∀ b ∈ ((s.gone fixed).map (Route.pull (owner := owner))).map Route.turn, b = 5 := by
    intro b hb
    simp only [List.map_map, List.mem_map, Function.comp] at hb
    obtain ⟨_, _, rfl⟩ := hb
    rfl
  have hle : ∀ x : Route owner, x.turn ≤ 5 := by intro x; cases x <;> simp [Route.turn]
  rw [Shared.plan, List.map_append, List.pairwise_append]
  refine ⟨Plan.runsInTurnOrder owner _ _ _, ?_, fun a ha b hb => ?_⟩
  · exact (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial).imp_of_mem
      fun ha hb _ => by rw [h5 _ ha, h5 _ hb]; exact Nat.le_refl _
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    rw [h5 b hb]
    exact hle x

theorem Shared.nextAges_get? {owner : String} (now : PollerTime)
    (prev : KeyMap (Pr × String) HeadAge) (fixed : Fixed) (reads : List (HeadRead owner))
    (k : Pr × String) :
    (Shared.nextAges now prev fixed reads).get? k =
      if k ∈ Shared.headKeys owner fixed then
        some (HeadAge.next now fixed (prev.get? k) (Shared.readAt reads k) k.2)
      else none := by
  rw [Shared.nextAges, KeyMap.get?_ofList, KeyMap.get?_map_self]

attribute [ext] Sha40

theorem find?_of_filter_eq {α : Type} {l : List α} {p q : α → Bool} {a : α}
    (hf : l.filter q = [a]) (hpq : ∀ x, p x = true → q x = true) (ha : p a = true) :
    l.find? p = some a := by
  have e : (fun x => decide (q x = true ∧ p x = true)) = p := by
    funext x; cases h : p x <;> simp [h, hpq x]
  rw [← e, ← List.find?_filter, hf]
  simp [ha]

theorem Shared.alone_key {owner : String} {fixed : Fixed} {reads : List (HeadRead owner)}
    {h : HeadRead owner} (ha : HeadRead.alone fixed reads h) :
    (h.head.pr, h.head.sha.text) ∈ Shared.headKeys owner fixed ∧
      Shared.readAt reads (h.head.pr, h.head.sha.text) = some h := by
  obtain ⟨⟨p, hp, hn, hl, hs⟩, hc, hf⟩ := ha
  refine ⟨?_, ?_⟩
  · have hof : OwnedHead.of? owner p.number p.login p.head = some h.head := by
      have hsha : Sha40.of? p.head = some h.head.sha := by
        unfold Sha40.of?
        rw [dite_eq_left_of_eq_true (eq_true (hs ▸ h.head.sha.ok))]
        exact congrArg some (Sha40.ext hs)
      simp only [OwnedHead.of?, hl, ↓reduceIte, hsha, Option.map_some, hn]
    refine List.mem_map.mpr ⟨h.head, List.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
    exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨p, hp, hof⟩)
  · refine find?_of_filter_eq hf (fun x hx => ?_) (by simp)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]

theorem HeadAge.missesOf_next {owner : String} (now : PollerTime) (fixed : Fixed)
    (prev : Option HeadAge) (read : Option (HeadRead owner)) (sha : String) (route : HeadRoute) :
    (HeadAge.next now fixed prev read sha).missesOf route =
      match read.bind (·.ok? route) with
      | some true => 0
      | some false => (prev.map (·.missesOf route)).getD 0 + 1
      | none => (prev.map (·.missesOf route)).getD 0 := by
  simp only [HeadAge.missesOf, HeadAge.next, KeyMap.get?_map_self, HeadRoute.mem_all,
    ↓reduceIte, Option.getD_some]
  cases prev <;> rfl

theorem Shared.nextAges_firstSeen {owner : String} {now : PollerTime}
    {prev : KeyMap (Pr × String) HeadAge} {fixed : Fixed} {reads : List (HeadRead owner)}
    {k : Pr × String} {a : HeadAge} (h : (Shared.nextAges now prev fixed reads).get? k = some a) :
    a.firstSeen = ((prev.get? k).map (·.firstSeen)).getD now := by
  rw [Shared.nextAges_get?] at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    cases prev.get? k <;> rfl
  · simp at h

theorem Shared.nextAges_key {owner : String} {now : PollerTime}
    {prev : KeyMap (Pr × String) HeadAge} {fixed : Fixed} {reads : List (HeadRead owner)}
    {k : Pr × String} {a : HeadAge} (h : (Shared.nextAges now prev fixed reads).get? k = some a) :
    ∃ x ∈ Plan.heads owner fixed, (x.pr, x.sha.text) = k ∧ fixed.closed.all (·.number != x.pr) :=
  by
  rw [Shared.nextAges_get?] at h
  split at h
  · next hk =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hx, hc⟩ := List.mem_filter.mp hx
    exact ⟨x, hx, rfl, hc⟩
  · simp at h

theorem Shared.mem_facts {owner : String} {fixed : Fixed} {reads : List (HeadRead owner)}
    {x : Fact} :
    x ∈ Shared.facts owner fixed reads ↔
      (∃ q, (q ∈ fixed.posts ∨ ∃ rs ∈ Shared.reviewsOf reads, q ∈ rs.items) ∧ q.login = owner ∧
        counts q = true ∧ x = .post (Post.of q)) ∨
      (∃ c ∈ fixed.closed, x = .closed c) ∨
      ∃ y, (y ∈ fixed.refused ∨ ∃ rs ∈ Shared.reviewsOf reads, y ∈ rs.refused) ∧
        x = .refused y fixed.serverNow := by
  simp only [Shared.facts, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    Bool.and_eq_true, beq_iff_eq, Function.comp]
  constructor
  · rintro ((⟨q, ⟨hq, hl, hc⟩, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact .inl ⟨q, hq, hl, hc, rfl⟩
    · exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr ⟨y, hy, rfl⟩)
  · rintro (⟨q, hq, hl, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact .inl (.inl ⟨q, ⟨hq, hl, hc⟩, rfl⟩)
    · exact .inl (.inr ⟨c, hc, rfl⟩)
    · exact .inr ⟨y, hy, rfl⟩

def StartHasInv : Prop := ∀ repo owner gen, (Shared.start repo owner gen).Inv

theorem startHasInv : StartHasInv := by
  intro repo owner gen
  exact ⟨⟨fun e he => by simp [Shared.start, Feed.start] at he, Nat.le_refl _⟩, List.nodup_nil,
    List.nodup_nil, List.nodup_nil, List.nodup_nil⟩

def FailedPollKeepsTheView : Prop :=
  ∀ (r : Rules) owner (s : Shared) now why,
    let t := s.step r owner (.failed now why)
    t.view = s.view ∧ t.feed = s.feed ∧ t.polls = s.polls ∧ t.gen = s.gen

theorem failedPollKeepsTheView : FailedPollKeepsTheView := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

def FailuresCount : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner),
    (s.step r owner p).failStreak = match p with
      | .failed .. => s.failStreak + 1
      | .ok .. => 0

theorem failuresCount : FailuresCount := by
  intro r owner s p
  cases p <;> rfl

def PollsCountSuccesses : Prop :=
  ∀ (r : Rules) owner (s : Shared) now fixed reads,
    (s.step r owner (.ok now fixed reads)).polls = s.polls + 1

theorem pollsCountSuccesses : PollsCountSuccesses := fun _ _ _ _ _ _ => rfl

def StepKeepsTheGeneration : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner), (s.step r owner p).gen = s.gen

theorem stepKeepsTheGeneration : StepKeepsTheGeneration := by
  intro r owner s p
  cases p <;> rfl

def StepKeepsInv : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner), s.Inv → (s.step r owner p).Inv

theorem stepKeepsInv : StepKeepsInv := by
  intro r owner s p ⟨hp, hf, _⟩
  cases p with
  | failed now why => exact ⟨hp, hf, by assumption⟩
  | ok now fixed reads =>
    exact ⟨addKeepsPollsBelow _ _ _ _ _ hp (Nat.le_succ _), addKeepsEachKeyOnce _ _ _ _ hf,
      ofIsWF r now s.view fixed reads _⟩

def TheFeedIgnoresTheLocalClock : Prop :=
  ∀ (r : Rules) owner (s : Shared) now now' fixed reads,
    (s.step r owner (.ok now fixed reads)).feed = (s.step r owner (.ok now' fixed reads)).feed

theorem theFeedIgnoresTheLocalClock : TheFeedIgnoresTheLocalClock :=
  fun _ _ _ _ _ _ _ => rfl

def OnlyTheOwnersPostsAreKept : Prop :=
  ∀ (r : Rules) owner (s : Shared) now fixed (reads : List (HeadRead owner)) (e : Entry) p,
    e ∈ (s.step r owner (.ok now fixed reads)).feed.entries → e ∉ s.feed.entries →
    e.fact = .post p →
    ∃ q, (q ∈ fixed.posts ∨ ∃ h ∈ reads, ∃ rs, h.reviews = .ok rs ∧ q ∈ rs.items) ∧
      q.login = owner ∧ counts q = true ∧ Post.of q = p

theorem onlyTheOwnersPostsAreKept : OnlyTheOwnersPostsAreKept := by
  intro r owner s now fixed reads e p he hn hp
  rcases Feed.mem_add.mp he with ⟨he, _⟩ | hf
  · exact absurd he hn
  · have hx := (List.mem_filter.mp (fresh_mem hf).1).1
    rw [hp] at hx
    rcases Shared.mem_facts.mp hx with ⟨q, hq, hl, hc, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
    · refine ⟨q, ?_, hl, hc, (Fact.post.inj e).symm⟩
      rcases hq with hq | ⟨rs, hrs, hq⟩
      · exact .inl hq
      · obtain ⟨h, hh, e⟩ := List.mem_map.mp hrs
        refine .inr ⟨h, hh, ?_⟩
        cases hr : h.reviews with
        | ok rs' =>
          simp only [hr] at e
          exact ⟨rs', rfl, e ▸ hq⟩
        | error _ =>
          simp only [hr] at e
          subst e
          simp at hq
    · cases e
    · cases e

def MissesCountFailedReads : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (h : HeadRead owner) (route : HeadRoute),
    h ∈ reads → HeadRead.alone fixed reads h →
    let key := (h.head.pr, h.head.sha.text)
    let before := ((prev.get? key).map (·.missesOf route)).getD 0
    ∃ a, (Shared.nextAges now prev fixed reads).get? key = some a ∧
      a.missesOf route = match h.ok? route with
        | some true => 0
        | some false => before + 1
        | none => before

theorem missesCountFailedReads : MissesCountFailedReads := by
  intro owner now prev fixed reads h route _ ha
  obtain ⟨hk, hr⟩ := Shared.alone_key ha
  refine ⟨_, by rw [Shared.nextAges_get?, ite_eq_left_of_eq_true _ _ (eq_true hk)], ?_⟩
  rw [HeadAge.missesOf_next, hr]
  rfl

def NoRunFoundNeedsASuccessfulLook : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (pr : Pr) (sha : String) a,
    (Shared.nextAges now prev fixed reads).get? (pr, sha) = some a → a.look = .noRunFound →
    (prev.get? (pr, sha)).map (·.look) = some .noRunFound ∨
      ∃ h ∈ reads, h.head.pr = pr ∧ h.head.sha.text = sha ∧
        ∃ runs, h.look = some (.ok runs) ∧ runs.any (·.sha == sha) = false

theorem noRunFoundNeedsASuccessfulLook : NoRunFoundNeedsASuccessfulLook := by
  intro owner now prev fixed reads pr sha a ha hl
  rw [Shared.nextAges_get?] at ha
  split at ha
  · obtain rfl := (Option.some.inj ha).symm
    simp only [HeadAge.next] at hl
    split at hl
    · cases hl
    · split at hl
      · next runs e =>
        split at hl
        · cases hl
        · next hn =>
          right
          obtain ⟨x, hx, hxl⟩ := Option.bind_eq_some_iff.mp e
          have hm := List.mem_of_find?_eq_some hx
          have hp := List.find?_some hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact ⟨x, hm, hp.1, hp.2, runs, hxl, by simpa using hn⟩
      · left
        cases hp : prev.get? (pr, sha) with
        | none => simp [hp] at hl
        | some b => simp [hp] at hl ⊢; exact hl
  · simp at ha

def AFailedLookMovesNothing : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (h : HeadRead owner) a,
    h ∈ reads → HeadRead.alone fixed reads h → h.ok? .look ≠ some true →
    fixed.runs.any (·.sha == h.head.sha.text) = false →
    prev.get? (h.head.pr, h.head.sha.text) = some a →
    ((Shared.nextAges now prev fixed reads).get? (h.head.pr, h.head.sha.text)).map (·.look) =
      some a.look

theorem aFailedLookMovesNothing : AFailedLookMovesNothing := by
  intro owner now prev fixed reads h a _ ha hl hr hp
  obtain ⟨hk, hra⟩ := Shared.alone_key ha
  rw [Shared.nextAges_get?, ite_eq_left_of_eq_true _ _ (eq_true hk), Option.map_some, hra, hp]
  simp only [HeadAge.next, hr, Bool.false_eq_true, ↓reduceIte, Option.getD_some, Option.some.injEq]
  cases e : h.look with
  | none => simp [e]
  | some x =>
    cases x with
    | ok runs => simp [HeadRead.ok?, e, Except.isOk, Except.toBool] at hl
    | error _ => simp [e]

def ARunOnThePageIsFound : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (pr : Pr) (sha : String) a,
    (Shared.nextAges now prev fixed reads).get? (pr, sha) = some a →
    fixed.runs.any (·.sha == sha) = true → a.look = .runFound

theorem aRunOnThePageIsFound : ARunOnThePageIsFound := by
  intro owner now prev fixed reads pr sha a ha hr
  rw [Shared.nextAges_get?] at ha
  split at ha
  · obtain rfl := (Option.some.inj ha).symm
    simp [HeadAge.next, hr]
  · simp at ha

theorem Shared.facts_again {owner : String} {fixed : Fixed} {reads : List (HeadRead owner)}
    {t : Epoch} {x : Fact} (hx : x ∈ Shared.facts owner { fixed with serverNow := t } reads) :
    x.isRefused = true ∨ x ∈ Shared.facts owner fixed reads := by
  rcases Shared.mem_facts.mp hx with ⟨q, hq, hl, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨y, _, rfl⟩
  · exact .inr (Shared.mem_facts.mpr (.inl ⟨q, hq, hl, hc, rfl⟩))
  · exact .inr (Shared.mem_facts.mpr (.inr (.inl ⟨c, hc, rfl⟩)))
  · exact .inl rfl

def AReReadAddsNoPostOrClose : Prop :=
  ∀ (r : Rules) owner (s : Shared) now now' (fixed : Fixed) (reads : List (HeadRead owner))
    (t' : Epoch),
    s.Inv → fixed.serverNow ≤ t' →
    let t := s.step r owner (.ok now fixed reads)
    ∀ e ∈ (t.step r owner (.ok now' { fixed with serverNow := t' } reads)).feed.newFor
        (.after t.polls),
      ∃ x seen, e.fact = .refused x seen

theorem aReReadAddsNoPostOrClose : AReReadAddsNoPostOrClose := by
  intro r owner s now now' fixed reads t' ⟨hp, _, _⟩ ht t e he
  have hpb : s.feed.PollsBelow (s.polls + 1) :=
    ⟨fun e he => Nat.le_succ_of_le (hp.1 e he), Nat.le_succ_of_le hp.2⟩
  have := Feed.reread_adds_only_refused (m := s.polls + 1 + 1) hpb ht
    (fun x hx => Shared.facts_again hx) e he
  cases h : e.fact with
  | refused x seen => exact ⟨x, seen, rfl⟩
  | post _ => rw [h] at this; cases this
  | closed _ => rw [h] at this; cases this

namespace Fixture

def s0 : Shared := Shared.start "kitimark/mitos" "o" "g1"

def planArgv (s : Shared) (now : PollerTime) (serverNow : Nat) (fixed : Fixed) :
    List (List String) :=
  (s.plan {} "o" now ⟨serverNow⟩ fixed).map (·.argv repo)

def okStep (now : Nat) (fixed : Fixed) (reads : List (HeadRead "o")) (s : Shared) : Shared :=
  s.step {} "o" (.ok ⟨now⟩ fixed reads)

def paged (path : String) : List String := ["api", "--paginate", "--slurp", path]

theorem theFirstPollAsksADayBackOnGitHubsClock :
    planArgv s0 ⟨tNow - 7200⟩ tNow (fixed7 [] [] tNow) =
      [["api", "--include", "repos/kitimark/mitos/branches/main"],
        ["api", "repos/kitimark/mitos/actions/workflows/ci.yml/runs?per_page=100"],
        paged "repos/kitimark/mitos/pulls?state=open&per_page=100",
        paged ("repos/kitimark/mitos/issues?state=closed&sort=updated&direction=desc" ++
          "&since=2026-11-22T10:12:08Z&per_page=100"),
        paged "repos/kitimark/mitos/issues/comments?since=2026-11-22T10:12:08Z&per_page=100",
        paged "repos/kitimark/mitos/pulls/comments?since=2026-11-22T10:12:08Z&per_page=100",
        paged ("repos/kitimark/mitos/commits/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ++
          "/check-runs?per_page=100"),
        paged "repos/kitimark/mitos/pulls/7/reviews?per_page=100"] ∧
      ((planArgv (okStep (tNow - 7200) (fixed7 [] [] tNow) [read7 (.ok [])] s0) ⟨tNow - 7140⟩
        (tNow + 60) (fixed7 [] [] (tNow + 60))).drop 3).take 1 =
        [paged ("repos/kitimark/mitos/issues?state=closed&sort=updated&direction=desc" ++
          "&since=2026-11-23T09:12:08Z&per_page=100")] := by
  decide +kernel

def pull8 : OpenPull := ⟨8, some "o", .own, ⟨[]⟩, ⟨[]⟩, shaB.text⟩

theorem thePlanReadsEachHeadOnceAndLooksOnlyWhereDue :
    (planArgv
        { s0 with ages := [((7, shaA.text), { firstSeen := ⟨100⟩ }),
          ((8, shaA.text), { firstSeen := ⟨100⟩ })] } ⟨700⟩ 5
        { fixed7 [] [] 5 with pulls := [pull7 [], pull8, outsidePull 9] }).drop 6 =
      [paged ("repos/kitimark/mitos/commits/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ++
          "/check-runs?per_page=100"),
        paged "repos/kitimark/mitos/pulls/7/reviews?per_page=100",
        ["api", "repos/kitimark/mitos/actions/workflows/ci.yml/runs?head_sha=" ++
          "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa&per_page=5"],
        paged ("repos/kitimark/mitos/commits/bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" ++
          "/check-runs?per_page=100"),
        paged "repos/kitimark/mitos/pulls/8/reviews?per_page=100"] := by
  decide +kernel

def leftOpen : Fixed := { fixed7 [] [] (tNow + 60) with pulls := [] }

theorem aPullThatLeftWithNoCloseIsReadOnce :
    let s1 := okStep 1000 { fixed7 [] [] tNow with pulls := [pull7 [], outsidePull 8] }
      [read7 (.ok [])] s0
    let s2 := okStep 1060 (leftOpen.withPulls [.closed ⟨7, .own, true, ⟨tNow + 30⟩⟩]) [] s1
    let stillOpen := okStep 1060 (leftOpen.withPulls [.open (pull7 [])]) [] s1
    stillOpen.view.pulls.map (·.1) = [7] ∧ stillOpen.gone leftOpen = [7] ∧
      s1.gone leftOpen = [7] ∧
      (planArgv s1 ⟨1060⟩ (tNow + 60) leftOpen).getLast? =
        some ["api", "repos/kitimark/mitos/pulls/7"] ∧
      s1.gone { leftOpen with closed := [⟨7, .own, true, ⟨tNow + 30⟩⟩] } = [] ∧
      s1.gone (fixed7 [] [] (tNow + 60)) = [] ∧
      (keysAndPolls s2.feed).filter (·.2 == 2) = [(.close 7 ⟨tNow + 30⟩, 2)] ∧
      s2.view.pulls = [] ∧ s2.gone leftOpen = [] := by
  decide +kernel

def recent (p : Said) : Said := { p with created := ⟨tNow - 60⟩, updated := ⟨tNow - 60⟩ }

def reviewsRead (items : List Said) (refused : List Refused) : HeadRead "o" :=
  ⟨⟨7, shaA⟩, .ok [], .ok ⟨items, refused⟩, none⟩

theorem anEmptyCommentedReviewIsNotAPost :
    keysAndPolls (okStep 0 { fixed7 [] [] tNow with posts := [recent (ownerSaid 20 0)] }
        [reviewsRead [recent emptyReview, recent { emptyReview with id := 17, body := "split it" },
          recent { emptyReview with id := 18, state := some "APPROVED" },
          recent { emptyReview with id := 19, login := "x", body := "x" }] []] s0).feed =
      [(.post .issueComment 20 ⟨tNow - 60⟩, 1), (.post .review 17 ⟨tNow - 60⟩, 1),
        (.post .review 18 ⟨tNow - 60⟩, 1)] := by
  decide +kernel

def openPullRefused : Refused :=
  { kind := .openPull, id := 9, thread := some 9, why := Excerpt.of "head: missing" }

def reviewRefused : Refused :=
  { kind := .post .review, id := 21, thread := some 7, why := Excerpt.of "user: missing" }

def everyKind (serverNow : Nat) : Fixed :=
  { fixed7 [] [] serverNow with
    posts := [recent (ownerSaid 30 0), recent { ownerSaid 31 0 with login := "x" }],
    closed := [⟨8, .own, true, ⟨tNow - 30⟩⟩, ⟨10, .outside, false, ⟨tNow - 20⟩⟩],
    refused := [openPullRefused] }

theorem theFeedTakesTheOwnersPostsClosesAndRefusedItems :
    keysAndPolls (okStep 0 (everyKind tNow) [reviewsRead [] [reviewRefused]] s0).feed =
      [(.post .issueComment 30 ⟨tNow - 60⟩, 1), (.close 8 ⟨tNow - 30⟩, 1),
        (.close 10 ⟨tNow - 20⟩, 1), (.refused .openPull 9, 1),
        (.refused (.post .review) 21, 1)] := by
  decide +kernel

theorem aRefusedItemListedAgainIsNotToldAgain :
    let s1 := okStep 0 (everyKind tNow) [reviewsRead [] [reviewRefused]] s0
    (okStep 60 (everyKind (tNow + 60)) [reviewsRead [] [reviewRefused]] s1).feed.newFor
      (.after 1) = [] := by
  decide +kernel

def lookRead (look : Option (Except Excerpt (List CiRun))) : HeadRead "o" :=
  ⟨⟨7, shaA⟩, .ok [], .ok ⟨[], []⟩, look⟩

def lookAfter (prev : SecondLook) (runs : List CiRun)
    (look : Option (Except Excerpt (List CiRun))) : Option SecondLook :=
  ((Shared.nextAges ⟨700⟩ (age7 { firstSeen := ⟨100⟩, look := prev }) (fixed7 [] runs 5)
    [lookRead look]).get? (7, shaA.text)).map (·.look)

def noAnswer : Except Excerpt (List CiRun) := .error (Excerpt.of "runsAt: no answer")

theorem aFailedLookLeavesTheSecondLook :
    lookAfter .notAsked [] (some noAnswer) = some .notAsked ∧
      lookAfter .noRunFound [] (some noAnswer) = some .noRunFound ∧
      lookAfter .notAsked [] none = some .notAsked ∧
      lookAfter .notAsked [] (some (.ok [])) = some .noRunFound ∧
      lookAfter .notAsked [] (some (.ok [⟨2, shaB.text, "completed", ⟨0⟩⟩])) = some .noRunFound ∧
      lookAfter .notAsked [] (some (.ok [⟨2, shaA.text, "completed", ⟨0⟩⟩])) = some .runFound ∧
      lookAfter .noRunFound [⟨2, shaA.text, "queued", ⟨0⟩⟩] none = some .runFound ∧
      lookAfter .runFound [] none = some .runFound := by
  decide +kernel

def firstSeenOf (s : Shared) (pr : Land.Pr) (sha : Sha40) : Option PollerTime :=
  (s.ages.get? (pr, sha.text)).map (·.firstSeen)

theorem aHeadKeepsTheTimeItWasFirstSeen :
    let s1 := okStep 1000 (fixed7 [] [] tNow) [read7 (.ok [])] s0
    firstSeenOf s1 7 shaA = some ⟨1000⟩ ∧
      firstSeenOf (okStep 1600 (fixed7 [] [] (tNow + 600)) [read7 (.ok [])] s1) 7 shaA =
        some ⟨1000⟩ ∧
      firstSeenOf (okStep 1600 (fixed7 [] [] (tNow + 600)) [unread7] s1) 7 shaA = some ⟨1000⟩ ∧
      firstSeenOf (s1.step {} "o" (.failed ⟨1600⟩ (Excerpt.of "main: no answer"))) 7 shaA =
        some ⟨1000⟩ := by
  decide +kernel

theorem aHeadThatLeftIsForgotten :
    let s1 := okStep 1000 (fixed7 [] [] tNow) [read7 (.ok [])] s0
    (okStep 1600 { fixed7 [] [] (tNow + 600) with pulls := [] } [] s1).ages = [] ∧
      (okStep 1600 { fixed7 [] [] (tNow + 600) with closed := [⟨7, .own, true, ⟨tNow⟩⟩] }
        [read7 (.ok [])] s1).ages = [] ∧
      (okStep 1600 { fixed7 [] [] (tNow + 600) with pulls := [outsidePull 7] } [] s1).ages =
        [] := by
  decide +kernel

def shaA7 : Sha40 := ⟨"aaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", by decide⟩

theorem aShaSharingSevenCharactersIsANewHead :
    let s1 := okStep 1000 (fixed7 [] [] tNow) [read7 (.ok [⟨1, some .gate, .done "success"⟩])] s0
    let s2 := okStep 1600
      { fixed7 [] [] (tNow + 600) with pulls := [⟨7, some "o", .own, ⟨[]⟩, ⟨[]⟩, shaA7.text⟩] }
      [⟨⟨7, shaA7⟩, .error (Excerpt.of "checks: no answer"), .ok ⟨[], []⟩, none⟩] s1
    s1.view.heads = [(7, ⟨shaA.text, greenGate⟩)] ∧ s2.view.heads = [(7, ⟨shaA7.text, {}⟩)] ∧
      s2.ages.map (fun kv => (kv.1, kv.2.firstSeen)) = [((7, shaA7.text), ⟨1600⟩)] := by
  decide +kernel

theorem aFailedPollRecordsTheTryAndWhy :
    let s1 := okStep 1000 { fixed7 [] [] tNow with main := shaA.text } [read7 (.ok [])] s0
    let s2 := s1.step {} "o" (.failed ⟨1060⟩ (Excerpt.of "main: no Date header"))
    s2.lastTry = ⟨1060⟩ ∧ s2.lastOk = ⟨1000⟩ ∧ s2.failStreak = 1 ∧
      s2.lastError.text = "main: no Date header" ∧ s2.ages = s1.ages ∧ s1.main = shaA.text ∧
      s2.main = s1.main ∧
      (okStep 1120 (fixed7 [] [] (tNow + 120)) [read7 (.ok [])] s2).failStreak = 0 := by
  decide +kernel

theorem checkedRefusesARepeatedKeyOrAPollAhead :
    s0.checked?.isSome = true ∧
      ({ s0 with feed := { entries := [⟨postAt 21 tNow, 0⟩, ⟨postAt 21 tNow, 0⟩] } } :
        Shared).checked?.isNone = true ∧
      ({ s0 with feed := { entries := [⟨postAt 21 tNow, 1⟩] } } : Shared).checked?.isNone = true ∧
      ({ s0 with feed := { prunedPoll := 1 } } : Shared).checked?.isNone = true := by
  decide +kernel

end Fixture

end MitosGate.Watch
