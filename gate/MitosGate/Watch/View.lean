module

public import MitosGate.Watch.KeyMap
public import MitosGate.Watch.Observe

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

structure PollerTime where
  seconds : Nat
  deriving DecidableEq, Repr

structure PullFacts where
  author : Author
  labels : Names
  assignees : Names
  deriving DecidableEq, Repr

def PullFacts.ofOpen (p : OpenPull) : PullFacts := ⟨p.author, p.labels, p.assignees⟩

structure Checks where
  gate : Option Run := none
  prove : Option Run := none
  scorecard : Option Run := none
  coderabbit : Option Run := none
  deriving DecidableEq, Repr, Inhabited

def Checks.get (c : Checks) : Listed → Option Run
  | .gate => c.gate
  | .prove => c.prove
  | .scorecard => c.scorecard
  | .coderabbit => c.coderabbit

structure HeadFacts where
  sha : String
  checks : Checks
  deriving DecidableEq, Repr

inductive HeadRoute
  | checks
  | reviews
  | look
  deriving DecidableEq, Repr

def HeadRoute.all : List HeadRoute := [.checks, .reviews, .look]

inductive Health
  | noRun (pr : Pr) (sha : String)
  | queued (run : Nat)
  | stale (run : Nat)
  | rabbitSkipped (pr : Pr) (sha : String)
  | unread (pr : Pr) (sha : String) (route : HeadRoute)
  deriving DecidableEq, Repr

structure Began where
  time : Epoch
  deriving DecidableEq, Repr

structure View where
  pulls : KeyMap Pr PullFacts := []
  heads : KeyMap Pr HeadFacts := []
  health : KeyMap Health Began := []
  deriving DecidableEq, Repr, Inhabited

def View.WF (v : View) : Prop := v.pulls.WF ∧ v.heads.WF ∧ v.health.WF

instance (v : View) : Decidable v.WF := by unfold View.WF; infer_instance

def View.Equiv (v w : View) : Prop :=
  v.pulls.Equiv w.pulls ∧ v.heads.Equiv w.heads ∧ v.health.Equiv w.health

inductive Change
  | pull (d : Delta Pr PullFacts)
  | head (d : Delta Pr HeadFacts)
  | health (d : Delta Health Began)
  deriving DecidableEq, Repr

def View.diff (v w : View) : List Change :=
  (KeyMap.diff v.pulls w.pulls).map .pull ++ (KeyMap.diff v.heads w.heads).map .head ++
    (KeyMap.diff v.health w.health).map .health

inductive SecondLook
  | notAsked
  | noRunFound
  | runFound
  deriving DecidableEq, Repr

structure HeadAge where
  firstSeen : PollerTime
  look : SecondLook := .notAsked
  misses : KeyMap HeadRoute Nat := []
  deriving DecidableEq, Repr

def HeadAge.missesOf (a : HeadAge) (r : HeadRoute) : Nat := (a.misses.get? r).getD 0

def HeadRead.ok? {owner : String} (h : HeadRead owner) : HeadRoute → Option Bool
  | .checks => some h.checks.isOk
  | .reviews => some h.reviews.isOk
  | .look => h.look.map (·.isOk)

structure Rules where
  ciMinutes : Nat := 10
  unreadAfter : Nat := 5
  deriving Repr

def suspectsNoRun (r : Rules) (now : PollerTime) (runs : List CiRun) (sha : String)
    (age : HeadAge) : Bool :=
  decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds) && !runs.any (·.sha == sha)

def Checks.newest : List CheckRun → Option CheckRun
  | [] => none
  | c :: cs =>
    match Checks.newest cs with
    | none => some c
    | some d => if d.id < c.id then some c else some d

def CheckRun.skipped (c : CheckRun) : Bool := c.run == .done "skipped"

def Checks.preferNotSkipped (runs : List CheckRun) : List CheckRun :=
  let ran := runs.filter (!·.skipped)
  if ran.isEmpty then runs else ran

def Checks.runOf (runs : List CheckRun) (n : Listed) : Option Run :=
  let named := runs.filter (·.name == some n)
  (Checks.newest (if n == .scorecard then Checks.preferNotSkipped named else named)).map (·.run)

def Checks.of (runs : List CheckRun) : Checks :=
  ⟨Checks.runOf runs .gate, Checks.runOf runs .prove, Checks.runOf runs .scorecard,
    Checks.runOf runs .coderabbit⟩

theorem Checks.get_of (runs : List CheckRun) (n : Listed) :
    (Checks.of runs).get n = Checks.runOf runs n := by
  cases n <;> rfl

def queuedStates : List String := ["queued", "waiting", "pending", "requested"]

def noRunAlarms (r : Rules) (now : PollerTime) (runs : List CiRun)
    (ages : KeyMap (Pr × String) HeadAge) : List Health :=
  ages.keys.filterMap fun k =>
    match ages.get? k with
    | some age =>
      if age.look == .noRunFound && suspectsNoRun r now runs k.2 age then some (.noRun k.1 k.2)
      else none
    | none => none

def queuedAlarms (r : Rules) (fixed : Fixed) : List Health :=
  fixed.runs.filterMap fun x =>
    if queuedStates.contains x.status &&
        decide (x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds) then
      some (.queued x.id)
    else none

def staleAlarms (fixed : Fixed) : List Health :=
  fixed.runs.filterMap fun x =>
    if x.status != "completed" && x.sha != fixed.main && fixed.pulls.all (·.head != x.sha) then
      some (.stale x.id)
    else none

def ciHealth (r : Rules) (now : PollerTime) (fixed : Fixed) (ages : KeyMap (Pr × String) HeadAge) :
    List Health :=
  noRunAlarms r now fixed.runs ages ++ queuedAlarms r fixed ++ staleAlarms fixed

def rabbitAlarm (owner : String) (pr : Pr) (sha : String) (assignees : Names) (c : Checks) :
    Option Health :=
  if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then
    some (.rabbitSkipped pr sha)
  else none

def unreadAlarms (r : Rules) (age : HeadAge) (pr : Pr) (sha : String) : List Health :=
  HeadRoute.all.filterMap fun route =>
    if r.unreadAfter ≤ age.missesOf route then some (.unread pr sha route) else none

def headAlarms (owner : String) (r : Rules) (ages : KeyMap (Pr × String) HeadAge)
    (pulls : KeyMap Pr PullFacts) (pr : Pr) (f : HeadFacts) : List Health :=
  (match pulls.get? pr with
    | some p => (rabbitAlarm owner pr f.sha p.assignees f.checks).toList
    | none => []) ++
  match ages.get? (pr, f.sha) with
  | some age => unreadAlarms r age pr f.sha
  | none => []

def View.showsAlarm (heads : KeyMap Pr HeadFacts) : Health → Bool
  | .noRun pr sha => (heads.get? pr).any (·.sha == sha)
  | _ => true

def View.alarmsOf (owner : String) (r : Rules) (now : PollerTime) (fixed : Fixed)
    (ages : KeyMap (Pr × String) HeadAge) (pulls : KeyMap Pr PullFacts)
    (heads : KeyMap Pr HeadFacts) : List Health :=
  (ciHealth r now fixed ages).filter (View.showsAlarm heads) ++
    heads.flatMap fun e => headAlarms owner r ages pulls e.1 e.2

def View.pullsOf (fixed : Fixed) : KeyMap Pr PullFacts :=
  KeyMap.ofList ((fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map
    fun p => (p.number, PullFacts.ofOpen p))

def HeadRead.shown {owner : String} (fixed : Fixed) (h : HeadRead owner) : Bool :=
  fixed.pulls.any (fun p =>
      p.number == h.head.pr && p.login == some owner && p.head == h.head.sha.text) &&
    fixed.closed.all (·.number != h.head.pr)

def HeadFacts.kept (prev : KeyMap Pr HeadFacts) (pr : Pr) (sha : String) : HeadFacts :=
  match prev.get? pr with
  | some f => if f.sha = sha then f else ⟨sha, {}⟩
  | none => ⟨sha, {}⟩

def HeadRead.facts {owner : String} (prev : KeyMap Pr HeadFacts) (h : HeadRead owner) :
    HeadFacts :=
  match h.checks with
  | .ok cs => ⟨h.head.sha.text, Checks.of cs⟩
  | .error _ => HeadFacts.kept prev h.head.pr h.head.sha.text

def View.headsOf {owner : String} (prev : KeyMap Pr HeadFacts) (fixed : Fixed)
    (reads : List (HeadRead owner)) : KeyMap Pr HeadFacts :=
  KeyMap.ofList ((reads.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev))

def View.of {owner : String} (r : Rules) (now : PollerTime) (prev : View) (fixed : Fixed)
    (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge) : View :=
  let pulls := View.pullsOf fixed
  let heads := View.headsOf prev.heads fixed reads
  { pulls, heads,
    health := KeyMap.ofList ((View.alarmsOf owner r now fixed ages pulls heads).map fun k =>
      (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) }

theorem View.pullsOf_get? (fixed : Fixed) (n : Pr) :
    (View.pullsOf fixed).get? n =
      if fixed.closed.any (·.number == n) then none
      else (fixed.pulls.find? (·.number == n)).map PullFacts.ofOpen := by
  rw [View.pullsOf, KeyMap.get?_ofList]
  induction fixed.pulls with
  | nil => simp [KeyMap.get?]
  | cons p ps ih =>
    by_cases hp : fixed.closed.any (·.number == p.number) = true
    · rw [List.filter_cons_of_neg (by simp [hp]), ih]
      by_cases hn : p.number = n
      · subst hn
        simp [hp]
      · simp [hn]
    · rw [List.filter_cons_of_pos (by simp [hp]), List.map_cons, KeyMap.get?_cons, ih]
      by_cases hn : p.number = n
      · subst hn
        simp [hp]
      · simp [hn]

def View.readOf {owner : String} (fixed : Fixed) (reads : List (HeadRead owner)) (n : Pr) :
    Option (HeadRead owner) :=
  (reads.filter fun x => x.head.pr == n).find? (·.shown fixed)

theorem View.headsOf_get? {owner : String} (prev : KeyMap Pr HeadFacts) (fixed : Fixed)
    (reads : List (HeadRead owner)) (n : Pr) :
    (View.headsOf prev fixed reads).get? n = (View.readOf fixed reads n).map (·.facts prev) := by
  rw [View.headsOf, KeyMap.get?_ofList, View.readOf]
  induction reads with
  | nil => simp [KeyMap.get?]
  | cons h hs ih =>
    by_cases hn : h.head.pr = n <;> by_cases hsh : h.shown fixed = true <;>
      simp [KeyMap.get?_cons, hn, hsh, ih]

theorem View.readOf_some {owner : String} {fixed : Fixed} {reads : List (HeadRead owner)} {n : Pr}
    {h : HeadRead owner} (e : View.readOf fixed reads n = some h) :
    h ∈ reads ∧ h.head.pr = n ∧ h.shown fixed = true := by
  have hm := List.mem_filter.mp (List.mem_of_find?_eq_some e)
  exact ⟨hm.1, by simpa using hm.2, List.find?_some e⟩

def HeadRead.alone {owner : String} (fixed : Fixed) (reads : List (HeadRead owner))
    (h : HeadRead owner) : Prop :=
  (∃ p ∈ fixed.pulls, p.number = h.head.pr ∧ p.login = some owner ∧ p.head = h.head.sha.text) ∧
    fixed.closed.all (·.number != h.head.pr) = true ∧
    reads.filter (fun x => x.head.pr == h.head.pr) = [h]

theorem View.readOf_alone {owner : String} {fixed : Fixed} {reads : List (HeadRead owner)}
    {h : HeadRead owner} (ha : HeadRead.alone fixed reads h) :
    View.readOf fixed reads h.head.pr = some h := by
  obtain ⟨⟨p, hp, hn, hl, hs⟩, hc, hf⟩ := ha
  have hsh : h.shown fixed = true := by
    rw [HeadRead.shown, hc, Bool.and_true, List.any_eq_true]
    exact ⟨p, hp, by simp [hn, hl, hs]⟩
  rw [View.readOf, hf, List.find?_singleton]
  simp [hsh]

theorem HeadFacts.kept_sha (prev : KeyMap Pr HeadFacts) (pr : Pr) (sha : String) :
    (HeadFacts.kept prev pr sha).sha = sha := by
  unfold HeadFacts.kept
  split
  · split
    · assumption
    · rfl
  · rfl

theorem HeadFacts.kept_of_get? {prev : KeyMap Pr HeadFacts} {pr : Pr} {sha : String}
    {f : HeadFacts} (h : prev.get? pr = some f) (hs : f.sha = sha) :
    HeadFacts.kept prev pr sha = f := by
  simp [HeadFacts.kept, h, hs]

theorem HeadFacts.kept_of_ne {prev : KeyMap Pr HeadFacts} {pr : Pr} {sha : String}
    (h : ∀ f, prev.get? pr = some f → f.sha ≠ sha) : HeadFacts.kept prev pr sha = ⟨sha, {}⟩ := by
  unfold HeadFacts.kept
  split
  · next f e => simp [h f e]
  · rfl

theorem HeadRead.facts_sha {owner : String} (prev : KeyMap Pr HeadFacts) (h : HeadRead owner) :
    (h.facts prev).sha = h.head.sha.text := by
  unfold HeadRead.facts
  split
  · rfl
  · exact HeadFacts.kept_sha _ _ _

def OfIsWF : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages,
    (View.of r now prev fixed reads ages).WF

theorem ofIsWF : OfIsWF := by
  intro owner r now prev fixed reads ages
  exact ⟨KeyMap.ofList_WF _, KeyMap.ofList_WF _, KeyMap.ofList_WF _⟩

def HeadsAreOpenOwnedPulls : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (n : Pr),
    ((View.of r now prev fixed reads ages).heads.get? n).isSome →
    (∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner) ∧
      fixed.closed.all (·.number != n) = true

theorem headsAreOpenOwnedPulls : HeadsAreOpenOwnedPulls := by
  intro owner r now prev fixed reads ages n hs
  change ((View.headsOf prev.heads fixed reads).get? n).isSome at hs
  rw [View.headsOf_get?, Option.isSome_map] at hs
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨_, hn, hsh⟩ := View.readOf_some e
  subst hn
  rw [HeadRead.shown, Bool.and_eq_true, List.any_eq_true] at hsh
  obtain ⟨⟨p, hp, hq⟩, hc⟩ := hsh
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact ⟨⟨p, hp, hq.1.1, hq.1.2⟩, hc⟩

theorem View.of_head_is_listed {owner : String} (r : Rules) (now : PollerTime) (prev : View)
    (fixed : Fixed) (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge) (n : Pr)
    (f : HeadFacts) (h : (View.of r now prev fixed reads ages).heads.get? n = some f) :
    ∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner ∧ p.head = f.sha := by
  change (View.headsOf prev.heads fixed reads).get? n = some f at h
  rw [View.headsOf_get?] at h
  obtain ⟨x, e, hf⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, hn, hsh⟩ := View.readOf_some e
  subst hn hf
  rw [HeadRead.shown, Bool.and_eq_true, List.any_eq_true] at hsh
  obtain ⟨⟨p, hp, hq⟩, _⟩ := hsh
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact ⟨p, hp, hq.1.1, hq.1.2, by rw [x.facts_sha]; exact hq.2⟩

def PullsAreTheOpenPullsRead : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (n : Pr),
    (View.of r now prev fixed reads ages).pulls.get? n =
      if fixed.closed.any (·.number == n) then none
      else (fixed.pulls.find? (·.number == n)).map PullFacts.ofOpen

theorem pullsAreTheOpenPullsRead : PullsAreTheOpenPullsRead := by
  intro owner r now prev fixed reads ages n
  exact View.pullsOf_get? fixed n

theorem View.of_pulls {owner : String} (r : Rules) (now : PollerTime) (prev : View) (fixed : Fixed)
    (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge) :
    (View.of r now prev fixed reads ages).pulls = View.pullsOf fixed := rfl

theorem View.of_heads {owner : String} (r : Rules) (now : PollerTime) (prev : View) (fixed : Fixed)
    (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge) :
    (View.of r now prev fixed reads ages).heads = View.headsOf prev.heads fixed reads := rfl

theorem View.of_health_get? {owner : String} (r : Rules) (now : PollerTime) (prev : View)
    (fixed : Fixed) (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge)
    (k : Health) :
    (View.of r now prev fixed reads ages).health.get? k =
      if k ∈ View.alarmsOf owner r now fixed ages (View.pullsOf fixed)
          (View.headsOf prev.heads fixed reads) then
        some ((prev.health.get? k).getD ⟨fixed.serverNow⟩)
      else none := by
  simp only [View.of]
  rw [KeyMap.get?_ofList, KeyMap.get?_map_self]

def PrevReachesOnlyUnreadHeadsAndStarts : Prop :=
  ∀ {owner : String} (r : Rules) now prev prev' fixed (reads : List (HeadRead owner)) ages,
    (∀ h ∈ reads, ∃ cs, h.checks = .ok cs) → prev.health.Equiv prev'.health →
    (View.of r now prev fixed reads ages).Equiv (View.of r now prev' fixed reads ages)

theorem prevReachesOnlyUnreadHeadsAndStarts : PrevReachesOnlyUnreadHeadsAndStarts := by
  intro owner r now prev prev' fixed reads ages hok hh
  have heads : View.headsOf prev.heads fixed reads = View.headsOf prev'.heads fixed reads := by
    unfold View.headsOf
    congr 1
    refine List.map_congr_left fun h hm => ?_
    obtain ⟨cs, e⟩ := hok h (List.mem_filter.mp hm).1
    simp [HeadRead.facts, e]
  refine ⟨fun _ => rfl, fun n => ?_, fun k => ?_⟩
  · change (View.headsOf prev.heads fixed reads).get? n = _
    rw [heads]
    rfl
  · rw [View.of_health_get?, View.of_health_get?, heads, hh k]

theorem View.headsOf_again {owner : String} (prev : KeyMap Pr HeadFacts) (fixed : Fixed)
    (reads : List (HeadRead owner)) (n : Pr) :
    (View.headsOf (View.headsOf prev fixed reads) fixed reads).get? n =
      (View.headsOf prev fixed reads).get? n := by
  rw [View.headsOf_get?, View.headsOf_get? prev]
  cases e : View.readOf fixed reads n with
  | none => rfl
  | some h =>
    obtain ⟨_, hn, _⟩ := View.readOf_some e
    have hm : (View.headsOf prev fixed reads).get? h.head.pr = some (h.facts prev) := by
      rw [View.headsOf_get?, hn, e]
      rfl
    simp only [Option.map_some, Option.some.injEq]
    cases hc : h.checks with
    | ok cs => simp [HeadRead.facts, hc]
    | error w =>
      have hk : h.facts (View.headsOf prev fixed reads) =
          HeadFacts.kept (View.headsOf prev fixed reads) h.head.pr h.head.sha.text := by
        simp [HeadRead.facts, hc]
      rw [hk]
      exact HeadFacts.kept_of_get? hm (h.facts_sha prev)

def UnreadHeadKeepsItsFacts : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages
    (h : HeadRead owner) (why : Excerpt) (f : HeadFacts),
    h ∈ reads → HeadRead.alone fixed reads h → h.checks = .error why →
    prev.heads.get? h.head.pr = some f → f.sha = h.head.sha.text →
    (View.of r now prev fixed reads ages).heads.get? h.head.pr = some f

theorem unreadHeadKeepsItsFacts : UnreadHeadKeepsItsFacts := by
  intro owner r now prev fixed reads ages h why f _ ha hc hp hf
  change (View.headsOf prev.heads fixed reads).get? h.head.pr = some f
  rw [View.headsOf_get?, View.readOf_alone ha]
  simp [HeadRead.facts, hc, HeadFacts.kept_of_get? hp hf]

theorem View.of_new_unread_head_has_no_checks {owner : String} (r : Rules) (now : PollerTime)
    (prev : View) (fixed : Fixed) (reads : List (HeadRead owner))
    (ages : KeyMap (Pr × String) HeadAge) (h : HeadRead owner) (why : Excerpt)
    (ha : HeadRead.alone fixed reads h) (hc : h.checks = .error why)
    (hp : ∀ f, prev.heads.get? h.head.pr = some f → f.sha ≠ h.head.sha.text) :
    (View.of r now prev fixed reads ages).heads.get? h.head.pr = some ⟨h.head.sha.text, {}⟩ := by
  change (View.headsOf prev.heads fixed reads).get? h.head.pr = _
  rw [View.headsOf_get?, View.readOf_alone ha]
  simp [HeadRead.facts, hc, HeadFacts.kept_of_ne hp]

def ReadHeadShowsItsChecks : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages
    (h : HeadRead owner) (cs : List CheckRun),
    h ∈ reads → HeadRead.alone fixed reads h → h.checks = .ok cs →
    (View.of r now prev fixed reads ages).heads.get? h.head.pr =
      some ⟨h.head.sha.text, Checks.of cs⟩

theorem readHeadShowsItsChecks : ReadHeadShowsItsChecks := by
  intro owner r now prev fixed reads ages h cs _ ha hc
  change (View.headsOf prev.heads fixed reads).get? h.head.pr = _
  rw [View.headsOf_get?, View.readOf_alone ha]
  simp [HeadRead.facts, hc]

theorem View.of_shows_each_read_head {owner : String} (r : Rules) (now : PollerTime) (prev : View)
    (fixed : Fixed) (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge)
    (h : HeadRead owner) (ha : HeadRead.alone fixed reads h) :
    ∃ f, (View.of r now prev fixed reads ages).heads.get? h.head.pr = some f ∧
      f.sha = h.head.sha.text := by
  refine ⟨h.facts prev.heads, ?_, h.facts_sha _⟩
  change (View.headsOf prev.heads fixed reads).get? h.head.pr = _
  rw [View.headsOf_get?, View.readOf_alone ha]
  rfl

def AReReadMovesOnlyHealth : Prop :=
  ∀ {owner : String} (r : Rules) now now' prev fixed (t : Epoch) (reads : List (HeadRead owner))
    ages ages',
    let v := View.of r now prev fixed reads ages
    let v' := View.of r now' v { fixed with serverNow := t } reads ages'
    v.pulls.Equiv v'.pulls ∧ v.heads.Equiv v'.heads ∧
      ∀ k b, v.health.get? k = some b → (v'.health.get? k).isSome → v'.health.get? k = some b

theorem aReReadMovesOnlyHealth : AReReadMovesOnlyHealth := by
  intro owner r now now' prev fixed t reads ages ages'
  refine ⟨fun _ => rfl, fun n => ?_, fun k b hb hs => ?_⟩
  · exact (View.headsOf_again prev.heads fixed reads n).symm
  · rw [View.of_health_get?] at hs ⊢
    split at hs
    · simp [*]
    · simp at hs

namespace Fixture

def shaA : Sha40 := ⟨"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", by decide⟩

def shaB : Sha40 := ⟨"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", by decide⟩

def pull7 (assignees : List String) : OpenPull := ⟨7, some "o", .own, ⟨[]⟩, ⟨assignees⟩, shaA.text⟩

def outsidePull (n : Pr) : OpenPull :=
  ⟨n, some "x", .outside, ⟨["needs-rebase"]⟩, ⟨["o"]⟩, shaB.text⟩

def fixed7 (assignees : List String) (runs : List CiRun) (serverNow : Nat) : Fixed :=
  ⟨⟨serverNow⟩, runs, [pull7 assignees], [], "", [], []⟩

def read7 (checks : Except Excerpt (List CheckRun)) : HeadRead "o" :=
  ⟨⟨7, shaA⟩, checks, .ok ⟨[], []⟩, none⟩

def unread7 : HeadRead "o" := read7 (.error (Excerpt.of "checks: no answer"))

def greenGate : Checks := { gate := some (.done "success") }

def age7 (age : HeadAge) : KeyMap (Pr × String) HeadAge := [((7, shaA.text), age)]

def twoRuns (n : Listed) (older : String) : List CheckRun :=
  [⟨1, some n, .done older⟩, ⟨2, some n, .done "skipped"⟩]

theorem scorecardPrefersARunThatDidNotSkip :
    (Checks.of (twoRuns .scorecard "success")).scorecard = some (.done "success") ∧
      (Checks.of (twoRuns .scorecard "skipped")).scorecard = some (.done "skipped") ∧
      (Checks.of (twoRuns .scorecard "failure")).scorecard = some (.done "failure") ∧
      (Checks.of
        [⟨1, some .scorecard, .pending⟩, ⟨2, some .scorecard, .done "skipped"⟩]).scorecard =
          some .pending ∧
      (Checks.of (twoRuns .gate "success")).gate = some (.done "skipped") ∧
      (Checks.of (twoRuns .prove "success")).prove = some (.done "skipped") ∧
      (Checks.of (twoRuns .coderabbit "success")).coderabbit = some (.done "skipped") := by
  decide +kernel

theorem newestRunDecidesTheCheck :
    Checks.of [⟨5, some .gate, .done "failure"⟩, ⟨9, some .gate, .done "success"⟩,
        ⟨7, some .gate, .pending⟩, ⟨11, none, .done "failure"⟩, ⟨3, some .prove, .pending⟩] =
      { gate := some (.done "success"), prove := some .pending } := by
  decide +kernel

theorem aCheckIsReadByItsName :
    [Listed.gate, .prove, .scorecard, .coderabbit].map
        (Checks.get ⟨some (.done "g"), some (.done "p"), some (.done "s"), some (.done "c")⟩) =
      [some (.done "g"), some (.done "p"), some (.done "s"), some (.done "c")] := by
  decide +kernel

theorem aPullClosedBetweenTwoReadsLeavesTheView :
    View.of {} ⟨0⟩ {} { fixed7 [] [] 0 with closed := [⟨7, .own, true, ⟨0⟩⟩] } [read7 (.ok [])] [] =
        {} ∧
      View.of {} ⟨0⟩ {} { fixed7 [] [] 0 with closed := [⟨7, .own, false, ⟨0⟩⟩] } [read7 (.ok [])]
        [] = {} := by
  decide +kernel

theorem aPullIsShownWithItsFirstListing :
    (View.of {} ⟨0⟩ {} { fixed7 [] [] 0 with pulls := [pull7 ["o"], pull7 []] } [read7 (.ok [])]
        []).pulls = [(7, ⟨.own, ⟨[]⟩, ⟨["o"]⟩⟩)] := by
  decide +kernel

theorem aPullIsShownWithItsAuthorLabelsAndAssignees :
    (View.of {} ⟨0⟩ {} { fixed7 [] [] 0 with pulls := [outsidePull 8] } ([] : List (HeadRead "o"))
        []).pulls = [(8, ⟨.outside, ⟨["needs-rebase"]⟩, ⟨["o"]⟩⟩)] := by
  decide +kernel

theorem aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead :
    View.of {} ⟨0⟩ {} { fixed7 [] [] 0 with pulls := [outsidePull 7, pull7 []] } [read7 (.ok [])]
        [] =
      { pulls := [(7, ⟨.outside, ⟨["needs-rebase"]⟩, ⟨["o"]⟩⟩)],
        heads := [(7, ⟨shaA.text, {}⟩)] } := by
  decide +kernel

theorem aHeadShowsTheChecksOfItsFirstRead :
    (View.of {} ⟨0⟩ {} (fixed7 [] [] 0)
        [read7 (.ok [⟨1, some .gate, .done "success"⟩]), read7 (.ok [])] []).heads =
      [(7, ⟨shaA.text, greenGate⟩)] := by
  decide +kernel

def green (sha : Sha40) : View := { heads := [(7, ⟨sha.text, greenGate⟩)] }

theorem anUnreadHeadKeepsItsChecksAtTheSameSha :
    (View.of {} ⟨0⟩ (green shaA) (fixed7 [] [] 0) [unread7] []).heads =
        [(7, ⟨shaA.text, greenGate⟩)] ∧
      (View.of {} ⟨0⟩ (green shaB) (fixed7 [] [] 0) [unread7] []).heads = [(7, ⟨shaA.text, {}⟩)] ∧
      (View.of {} ⟨0⟩ {} (fixed7 [] [] 0) [unread7] []).heads = [(7, ⟨shaA.text, {}⟩)] := by
  decide +kernel

theorem aHeadsChecksComeOnlyFromItsOwnReads :
    (View.of {} ⟨0⟩ { heads := [(8, ⟨shaB.text, greenGate⟩)] } (fixed7 [] [] 0) [unread7]
        []).heads = [(7, ⟨shaA.text, {}⟩)] ∧
      (View.of {} ⟨0⟩ { heads := [(7, ⟨shaB.text, {}⟩), (8, ⟨shaA.text, greenGate⟩)] }
        (fixed7 [] [] 0) [unread7] []).heads = [(7, ⟨shaA.text, {}⟩)] ∧
      (View.of {} ⟨0⟩ (green shaA) (fixed7 [] [] 0) [read7 (.ok [])] []).heads =
        [(7, ⟨shaA.text, {}⟩)] := by
  decide +kernel

theorem aReadOfAnotherShaOrLoginIsNoHead :
    (View.of {} ⟨0⟩ {} (fixed7 [] [] 0) [(⟨⟨7, shaB⟩, .ok [], .ok ⟨[], []⟩, none⟩ : HeadRead "o")]
        []).heads = [] ∧
      (View.of {} ⟨0⟩ {} (fixed7 [] [] 0) [(⟨⟨7, shaA⟩, .ok [], .ok ⟨[], []⟩, none⟩ : HeadRead "p")]
        []).heads = [] := by
  decide +kernel

theorem aReadSaysWhichRoutesAnswered :
    (read7 (.ok [])).ok? .checks = some true ∧ unread7.ok? .checks = some false ∧
      unread7.ok? .reviews = some true ∧ unread7.ok? .look = none ∧
      ({ unread7 with look := some (.ok []) }).ok? .look = some true ∧
      ({ unread7 with look := some (.error (Excerpt.of "runs: no answer")) }).ok? .look =
        some false := by
  decide +kernel

theorem theDiffNamesAPullAHeadAndAHealthChange :
    View.diff { pulls := [(7, ⟨.own, ⟨[]⟩, ⟨[]⟩⟩)], heads := [(7, ⟨shaA.text, greenGate⟩)] }
        { heads := [(7, ⟨shaB.text, {}⟩)], health := [(.stale 41, ⟨⟨5⟩⟩)] } =
      [.pull ⟨7, some ⟨.own, ⟨[]⟩, ⟨[]⟩⟩, none⟩,
        .head ⟨7, some ⟨shaA.text, greenGate⟩, some ⟨shaB.text, {}⟩⟩,
        .health ⟨.stale 41, none, some ⟨⟨5⟩⟩⟩] := by
  decide +kernel

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : PollerTime) : Epoch := t

/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
example (r : Rules) (fixed : Fixed) (age : HeadAge) :=
  suspectsNoRun r fixed.serverNow fixed.runs "" age

end Fixture

end MitosGate.Watch
