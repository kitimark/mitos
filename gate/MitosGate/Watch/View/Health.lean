module

public import MitosGate.Watch.View

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

def Plan.due {owner : String} (r : Rules) (now : PollerTime) (ages : KeyMap (Pr × String) HeadAge)
    (runs : List CiRun) (h : OwnedHead owner) : Bool :=
  match ages.get? (h.pr, h.sha.text) with
  | some a => a.look == .notAsked && suspectsNoRun r now runs h.sha.text a
  | none => false

theorem Plan.due_iff {owner : String} (r : Rules) (now : PollerTime)
    (ages : KeyMap (Pr × String) HeadAge) (runs : List CiRun) (h : OwnedHead owner) :
    Plan.due r now ages runs h = true ↔
      ∃ a, ages.get? (h.pr, h.sha.text) = some a ∧ a.look = .notAsked ∧
        suspectsNoRun r now runs h.sha.text a = true := by
  unfold Plan.due
  split
  · next a e => simp [e]
  · next e => simp [e]

def ASuspectedHeadGetsTheSecondLook : Prop :=
  ∀ {owner : String} (r : Rules) now ages runs (heads : List (OwnedHead owner)) h, h ∈ heads →
    Plan.due r now ages runs h = true → .runsAt h ∈ Plan.perHead heads (Plan.due r now ages runs)

theorem aSuspectedHeadGetsTheSecondLook : ASuspectedHeadGetsTheSecondLook := by
  intro owner r now ages runs heads h hh hd
  simp only [Plan.perHead, List.mem_flatMap]
  exact ⟨h, hh, by simp [hd]⟩

theorem mem_noRunAlarms {r : Rules} {now : PollerTime} {runs : List CiRun}
    {ages : KeyMap (Pr × String) HeadAge} {k : Health} :
    k ∈ noRunAlarms r now runs ages ↔
      ∃ pr sha age, ages.get? (pr, sha) = some age ∧ age.look = .noRunFound ∧
        suspectsNoRun r now runs sha age = true ∧ k = .noRun pr sha := by
  simp only [noRunAlarms, List.mem_filterMap]
  constructor
  · rintro ⟨⟨pr, sha⟩, _, e⟩
    split at e
    · next age ha =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
        Option.some.injEq] at e
      exact ⟨pr, sha, age, ha, e.1.1, e.1.2, e.2.symm⟩
    · simp at e
  · rintro ⟨pr, sha, age, ha, hl, hs, rfl⟩
    exact ⟨(pr, sha), KeyMap.get?_isSome_iff.mp (by simp [ha]), by simp [ha, hl, hs]⟩

theorem mem_queuedAlarms {r : Rules} {fixed : Fixed} {k : Health} :
    k ∈ queuedAlarms r fixed ↔
      ∃ x ∈ fixed.runs, x.status ∈ queuedStates ∧
        x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds ∧ k = .queued x.id := by
  simp only [queuedAlarms, List.mem_filterMap, Option.ite_none_right_eq_some, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, Option.some.injEq]
  constructor
  · rintro ⟨x, hx, ⟨hq, ht⟩, rfl⟩
    exact ⟨x, hx, hq, ht, rfl⟩
  · rintro ⟨x, hx, hq, ht, rfl⟩
    exact ⟨x, hx, ⟨hq, ht⟩, rfl⟩

theorem mem_staleAlarms {fixed : Fixed} {k : Health} :
    k ∈ staleAlarms fixed ↔
      ∃ x ∈ fixed.runs, x.status ≠ "completed" ∧ x.sha ≠ fixed.main ∧
        (∀ p ∈ fixed.pulls, p.head ≠ x.sha) ∧ k = .stale x.id := by
  simp only [staleAlarms, List.mem_filterMap, Option.ite_none_right_eq_some, Bool.and_eq_true,
    bne_iff_ne, List.all_eq_true, Option.some.injEq]
  constructor
  · rintro ⟨x, hx, ⟨⟨hs, hm⟩, hp⟩, rfl⟩
    exact ⟨x, hx, hs, hm, hp, rfl⟩
  · rintro ⟨x, hx, hs, hm, hp, rfl⟩
    exact ⟨x, hx, ⟨⟨hs, hm⟩, hp⟩, rfl⟩

theorem mem_ciHealth {r : Rules} {now : PollerTime} {fixed : Fixed}
    {ages : KeyMap (Pr × String) HeadAge} {k : Health} :
    k ∈ ciHealth r now fixed ages ↔
      k ∈ noRunAlarms r now fixed.runs ages ∨ k ∈ queuedAlarms r fixed ∨ k ∈ staleAlarms fixed := by
  simp only [ciHealth, List.mem_append, or_assoc]

theorem HeadRoute.mem_all (route : HeadRoute) : route ∈ HeadRoute.all := by
  cases route <;> decide

theorem mem_headAlarms {owner : String} {r : Rules} {ages : KeyMap (Pr × String) HeadAge}
    {pulls : KeyMap Pr PullFacts} {pr : Pr} {f : HeadFacts} {k : Health} :
    k ∈ headAlarms owner r ages pulls pr f ↔
      (∃ p, pulls.get? pr = some p ∧ owner ∈ p.assignees.items ∧
        f.checks.coderabbit = some (.done "skipped") ∧ k = .rabbitSkipped pr f.sha) ∨
      ∃ age route, ages.get? (pr, f.sha) = some age ∧ r.unreadAfter ≤ age.missesOf route ∧
        k = .unread pr f.sha route := by
  have rabbit : ∀ p : PullFacts, k ∈ (rabbitAlarm owner pr f.sha p.assignees f.checks).toList ↔
      owner ∈ p.assignees.items ∧ f.checks.coderabbit = some (.done "skipped") ∧
        k = .rabbitSkipped pr f.sha := by
    intro p
    simp only [rabbitAlarm, Option.mem_toList, Option.ite_none_right_eq_some, Bool.and_eq_true,
      List.contains_iff_mem, beq_iff_eq, Option.some.injEq]
    exact ⟨fun ⟨⟨ho, hc⟩, e⟩ => ⟨ho, hc, e.symm⟩, fun ⟨ho, hc, e⟩ => ⟨⟨ho, hc⟩, e.symm⟩⟩
  have unread : ∀ age : HeadAge, k ∈ unreadAlarms r age pr f.sha ↔
      ∃ route, r.unreadAfter ≤ age.missesOf route ∧ k = .unread pr f.sha route := by
    intro age
    simp only [unreadAlarms, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨fun ⟨route, _, hm, e⟩ => ⟨route, hm, e.symm⟩,
      fun ⟨route, hm, e⟩ => ⟨route, HeadRoute.mem_all route, hm, e.symm⟩⟩
  unfold headAlarms
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · cases hp : pulls.get? pr with
    | none => simp
    | some p => simp [rabbit]
  · cases ha : ages.get? (pr, f.sha) with
    | none => simp
    | some age => simp [unread]

theorem View.mem_alarmsOf {owner : String} {r : Rules} {now : PollerTime} {fixed : Fixed}
    {ages : KeyMap (Pr × String) HeadAge} {pulls : KeyMap Pr PullFacts}
    {heads : KeyMap Pr HeadFacts} {k : Health} :
    k ∈ View.alarmsOf owner r now fixed ages pulls heads ↔
      (k ∈ ciHealth r now fixed ages ∧ View.showsAlarm heads k = true) ∨
        ∃ pr f, (pr, f) ∈ heads ∧ k ∈ headAlarms owner r ages pulls pr f := by
  simp only [View.alarmsOf, List.mem_append, List.mem_filter, List.mem_flatMap, Prod.exists]

theorem View.of_health_isSome {owner : String} (r : Rules) (now : PollerTime) (prev : View)
    (fixed : Fixed) (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge)
    (k : Health) :
    ((View.of r now prev fixed reads ages).health.get? k).isSome ↔
      k ∈ View.alarmsOf owner r now fixed ages (View.pullsOf fixed)
        (View.headsOf prev.heads fixed reads) := by
  rw [View.of_health_get?]
  split <;> simp [*]

theorem View.of_health_start {owner : String} (r : Rules) (now : PollerTime) (prev : View)
    (fixed : Fixed) (reads : List (HeadRead owner)) (ages : KeyMap (Pr × String) HeadAge)
    (k : Health) (b : Began) (h : (View.of r now prev fixed reads ages).health.get? k = some b) :
    b = (prev.health.get? k).getD ⟨fixed.serverNow⟩ := by
  rw [View.of_health_get?] at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

def NoRunNeedsTheSecondLook : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.noRun pr sha)).isSome ↔
      ∃ h, v.heads.get? pr = some h ∧ h.sha = sha ∧
        ∃ age, ages.get? (pr, sha) = some age ∧ age.look = .noRunFound ∧
          suspectsNoRun r now fixed.runs sha age = true

theorem noRunNeedsTheSecondLook : NoRunNeedsTheSecondLook := by
  intro owner r now prev fixed reads ages pr sha
  dsimp only
  rw [View.of_health_isSome, View.of_heads, View.mem_alarmsOf]
  constructor
  · rintro (⟨hc, hs⟩ | ⟨pr', f, _, hk⟩)
    · simp only [View.showsAlarm, Option.any_eq_true, beq_iff_eq] at hs
      obtain ⟨h, hh, hsha⟩ := hs
      refine ⟨h, hh, hsha, ?_⟩
      rcases mem_ciHealth.mp hc with hc | hc | hc
      · obtain ⟨pr', sha', age, ha, hl, hsus, e⟩ := mem_noRunAlarms.mp hc
        cases e
        exact ⟨age, ha, hl, hsus⟩
      · obtain ⟨x, _, _, _, e⟩ := mem_queuedAlarms.mp hc
        cases e
      · obtain ⟨x, _, _, _, _, e⟩ := mem_staleAlarms.mp hc
        cases e
    · rcases mem_headAlarms.mp hk with ⟨p, _, _, _, e⟩ | ⟨age, route, _, _, e⟩ <;> cases e
  · rintro ⟨h, hh, hsha, age, ha, hl, hsus⟩
    refine .inl ⟨mem_ciHealth.mpr (.inl (mem_noRunAlarms.mpr ⟨pr, sha, age, ha, hl, hsus, rfl⟩)),
      ?_⟩
    simp [View.showsAlarm, hh, hsha]

def RabbitAlarmNeedsTheOwnerAssigned : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.rabbitSkipped pr sha)).isSome ↔
      ∃ f h, v.pulls.get? pr = some f ∧ owner ∈ f.assignees.items ∧ v.heads.get? pr = some h ∧
        h.sha = sha ∧ h.checks.coderabbit = some (.done "skipped")

private theorem not_ciHealth_of_head {r : Rules} {now : PollerTime} {fixed : Fixed}
    {ages : KeyMap (Pr × String) HeadAge} {k : Health} (hc : k ∈ ciHealth r now fixed ages)
    (hk : (∃ pr sha, k = .rabbitSkipped pr sha) ∨ ∃ pr sha route, k = .unread pr sha route) :
    False := by
  rcases mem_ciHealth.mp hc with hc | hc | hc
  · obtain ⟨_, _, _, _, _, _, e⟩ := mem_noRunAlarms.mp hc
    rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e
  · obtain ⟨_, _, _, _, e⟩ := mem_queuedAlarms.mp hc
    rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e
  · obtain ⟨_, _, _, _, _, e⟩ := mem_staleAlarms.mp hc
    rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e

theorem rabbitAlarmNeedsTheOwnerAssigned : RabbitAlarmNeedsTheOwnerAssigned := by
  intro owner r now prev fixed reads ages pr sha
  dsimp only
  rw [View.of_health_isSome, View.of_heads, View.of_pulls, View.mem_alarmsOf]
  have wf : (View.headsOf prev.heads fixed reads).WF := KeyMap.ofList_WF _
  constructor
  · rintro (⟨hc, _⟩ | ⟨pr', f, hm, hk⟩)
    · exact (not_ciHealth_of_head hc (.inl ⟨pr, sha, rfl⟩)).elim
    · rcases mem_headAlarms.mp hk with ⟨p, hp, ho, hcr, e⟩ | ⟨age, route, _, _, e⟩
      · cases e
        exact ⟨p, f, hp, ho, KeyMap.get?_of_mem wf hm, rfl, hcr⟩
      · cases e
  · rintro ⟨p, h, hp, ho, hh, hsha, hcr⟩
    subst hsha
    exact .inr ⟨pr, h, KeyMap.mem_of_get? hh, mem_headAlarms.mpr (.inl ⟨p, hp, ho, hcr, rfl⟩)⟩

def StaleNeedsAnUnfinishedRunOffEveryHead : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (id : Nat),
    ((View.of r now prev fixed reads ages).health.get? (.stale id)).isSome ↔
      ∃ x ∈ fixed.runs, x.id = id ∧ x.status ≠ "completed" ∧ x.sha ≠ fixed.main ∧
        ∀ p ∈ fixed.pulls, p.head ≠ x.sha

theorem staleNeedsAnUnfinishedRunOffEveryHead : StaleNeedsAnUnfinishedRunOffEveryHead := by
  intro owner r now prev fixed reads ages id
  rw [View.of_health_isSome, View.mem_alarmsOf]
  constructor
  · rintro (⟨hc, _⟩ | ⟨pr', f, _, hk⟩)
    · rcases mem_ciHealth.mp hc with hc | hc | hc
      · obtain ⟨_, _, _, _, _, _, e⟩ := mem_noRunAlarms.mp hc
        cases e
      · obtain ⟨_, _, _, _, e⟩ := mem_queuedAlarms.mp hc
        cases e
      · obtain ⟨x, hx, hs, hm, hp, e⟩ := mem_staleAlarms.mp hc
        cases e
        exact ⟨x, hx, rfl, hs, hm, hp⟩
    · rcases mem_headAlarms.mp hk with ⟨p, _, _, _, e⟩ | ⟨age, route, _, _, e⟩ <;> cases e
  · rintro ⟨x, hx, rfl, hs, hm, hp⟩
    exact .inl ⟨mem_ciHealth.mpr (.inr (.inr (mem_staleAlarms.mpr ⟨x, hx, hs, hm, hp, rfl⟩))), rfl⟩

def QueuedIsMeasuredOnGitHubsClock : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (id : Nat),
    ((View.of r now prev fixed reads ages).health.get? (.queued id)).isSome ↔
      ∃ x ∈ fixed.runs, x.id = id ∧ x.status ∈ queuedStates ∧
        x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds

theorem queuedIsMeasuredOnGitHubsClock : QueuedIsMeasuredOnGitHubsClock := by
  intro owner r now prev fixed reads ages id
  rw [View.of_health_isSome, View.mem_alarmsOf]
  constructor
  · rintro (⟨hc, _⟩ | ⟨pr', f, _, hk⟩)
    · rcases mem_ciHealth.mp hc with hc | hc | hc
      · obtain ⟨_, _, _, _, _, _, e⟩ := mem_noRunAlarms.mp hc
        cases e
      · obtain ⟨x, hx, hq, ht, e⟩ := mem_queuedAlarms.mp hc
        cases e
        exact ⟨x, hx, rfl, hq, ht⟩
      · obtain ⟨_, _, _, _, _, e⟩ := mem_staleAlarms.mp hc
        cases e
    · rcases mem_headAlarms.mp hk with ⟨p, _, _, _, e⟩ | ⟨age, route, _, _, e⟩ <;> cases e
  · rintro ⟨x, hx, rfl, hq, ht⟩
    exact .inl ⟨mem_ciHealth.mpr (.inr (.inl (mem_queuedAlarms.mpr ⟨x, hx, hq, ht, rfl⟩))), rfl⟩

def AFailingHeadReadIsTold : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String) (route : HeadRoute),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.unread pr sha route)).isSome ↔
      ∃ h, v.heads.get? pr = some h ∧ h.sha = sha ∧
        ∃ age, ages.get? (pr, sha) = some age ∧ r.unreadAfter ≤ age.missesOf route

theorem aFailingHeadReadIsTold : AFailingHeadReadIsTold := by
  intro owner r now prev fixed reads ages pr sha route
  dsimp only
  rw [View.of_health_isSome, View.of_heads, View.mem_alarmsOf]
  have wf : (View.headsOf prev.heads fixed reads).WF := KeyMap.ofList_WF _
  constructor
  · rintro (⟨hc, _⟩ | ⟨pr', f, hm, hk⟩)
    · exact (not_ciHealth_of_head hc (.inr ⟨pr, sha, route, rfl⟩)).elim
    · rcases mem_headAlarms.mp hk with ⟨p, _, _, _, e⟩ | ⟨age, route', ha, hmiss, e⟩
      · cases e
      · cases e
        exact ⟨f, KeyMap.get?_of_mem wf hm, rfl, age, ha, hmiss⟩
  · rintro ⟨h, hh, hsha, age, ha, hmiss⟩
    subst hsha
    exact .inr ⟨pr, h, KeyMap.mem_of_get? hh,
      mem_headAlarms.mpr (.inr ⟨age, route, ha, hmiss, rfl⟩)⟩

namespace Fixture

def skippedRabbit : List CheckRun := [⟨1, some .coderabbit, .done "skipped"⟩]

def queuedRun : CiRun := ⟨31, shaA.text, "queued", ⟨1000⟩⟩

def looked (look : SecondLook) : KeyMap (Pr × String) HeadAge :=
  age7 { firstSeen := ⟨100⟩, look }

theorem aSuspectedHeadIsDueOnce :
    Plan.due {} ⟨700⟩ (age7 { firstSeen := ⟨100⟩ }) [] (⟨7, shaA⟩ : OwnedHead "o") = true ∧
      Plan.due {} ⟨699⟩ (age7 { firstSeen := ⟨100⟩ }) [] (⟨7, shaA⟩ : OwnedHead "o") = false ∧
      Plan.due {} ⟨700⟩ (age7 { firstSeen := ⟨100⟩, look := .noRunFound }) []
        (⟨7, shaA⟩ : OwnedHead "o") = false ∧
      Plan.due {} ⟨700⟩ (age7 { firstSeen := ⟨100⟩, look := .runFound }) []
        (⟨7, shaA⟩ : OwnedHead "o") = false ∧
      Plan.due {} ⟨700⟩ (age7 { firstSeen := ⟨100⟩ }) [⟨1, shaA.text, "queued", ⟨0⟩⟩]
        (⟨7, shaA⟩ : OwnedHead "o") = false ∧
      Plan.due {} ⟨700⟩ [] [] (⟨7, shaA⟩ : OwnedHead "o") = false := by
  decide +kernel

theorem rabbitSkippedOnlyWhileAssigned :
    (View.of {} ⟨0⟩ {} (fixed7 ["o"] [] 5) [read7 (.ok skippedRabbit)] []).health =
        [(.rabbitSkipped 7 shaA.text, ⟨⟨5⟩⟩)] ∧
      (View.of {} ⟨0⟩ {} (fixed7 ["someone"] [] 5) [read7 (.ok skippedRabbit)] []).health = [] ∧
      (View.of {} ⟨0⟩ {} (fixed7 ["o"] [] 5)
        [read7 (.ok [⟨1, some .coderabbit, .done "success"⟩])] []).health = [] ∧
      (View.of {} ⟨0⟩ {} (fixed7 ["o"] [] 5) [read7 (.ok [⟨1, some .coderabbit, .pending⟩])]
        []).health = [] := by
  decide +kernel

theorem aReviewsReadFailingFivePollsIsUnread :
    (View.of {} ⟨0⟩ {} (fixed7 [] [] 5) [read7 (.ok [])]
        (age7 { firstSeen := ⟨0⟩, misses := [(.reviews, 5)] })).health =
        [(.unread 7 shaA.text .reviews, ⟨⟨5⟩⟩)] ∧
      (View.of {} ⟨0⟩ {} (fixed7 [] [] 5) [read7 (.ok [])]
        (age7 { firstSeen := ⟨0⟩, misses := [(.reviews, 4)] })).health = [] ∧
      (View.of {} ⟨0⟩ {} (fixed7 [] [] 5) [read7 (.ok [])]
        [((7, shaB.text), { firstSeen := ⟨0⟩, misses := [(.reviews, 5)] })]).health = [] := by
  decide +kernel

theorem theFourWaitingStatesQueue :
    ["queued", "waiting", "pending", "requested"].all queuedStates.contains = true ∧
      ["in_progress", "completed"].any queuedStates.contains = false := by
  decide +kernel

theorem aFastLocalClockQueuesNothing :
    (View.of {} ⟨999999⟩ {} (fixed7 [] [queuedRun] 1599) [read7 (.ok [])] []).health = [] ∧
      (View.of {} ⟨0⟩ {} (fixed7 [] [queuedRun] 1600) [read7 (.ok [])] []).health =
        [(.queued 31, ⟨⟨1600⟩⟩)] := by
  decide +kernel

theorem aNoRunAlarmNeedsTheSecondLookToFindNothing :
    (View.of {} ⟨700⟩ {} (fixed7 [] [] 5) [read7 (.ok [])] (looked .noRunFound)).health =
        [(.noRun 7 shaA.text, ⟨⟨5⟩⟩)] ∧
      (View.of {} ⟨700⟩ {} (fixed7 [] [] 5) [read7 (.ok [])] (looked .notAsked)).health = [] ∧
      (View.of {} ⟨700⟩ {} (fixed7 [] [] 5) [read7 (.ok [])] (looked .runFound)).health = [] ∧
      (View.of {} ⟨699⟩ {} (fixed7 [] [] 5) [read7 (.ok [])] (looked .noRunFound)).health = [] ∧
      (View.of {} ⟨700⟩ {} (fixed7 [] [⟨1, shaA.text, "completed", ⟨0⟩⟩] 5) [read7 (.ok [])]
        (looked .noRunFound)).health = [] ∧
      (View.of {} ⟨700⟩ {} (fixed7 [] [⟨1, shaB.text, "completed", ⟨0⟩⟩] 5) [read7 (.ok [])]
        (looked .noRunFound)).health = [(.noRun 7 shaA.text, ⟨⟨5⟩⟩)] := by
  decide +kernel

theorem aNoRunAlarmNeedsItsHeadInTheView :
    (View.of {} ⟨700⟩ {} (fixed7 [] [] 5) ([] : List (HeadRead "o")) (looked .noRunFound)).health =
        [] ∧
      (View.of {} ⟨700⟩ {} (fixed7 [] [] 5) [read7 (.ok [])]
        [((7, shaB.text), { firstSeen := ⟨100⟩, look := .noRunFound })]).health = [] := by
  decide +kernel

def healthOfARun (sha : Sha40) (status main : String) : KeyMap Health Began :=
  (View.of {} ⟨0⟩ {} { fixed7 [] [⟨41, sha.text, status, ⟨0⟩⟩] 5 with main } [read7 (.ok [])]
    []).health

theorem aRunOffEveryHeadIsStale :
    healthOfARun shaB "in_progress" "m" = [(.stale 41, ⟨⟨5⟩⟩)] ∧
      healthOfARun shaB "completed" "m" = [] ∧
      healthOfARun shaB "in_progress" shaB.text = [] ∧
      healthOfARun shaA "in_progress" "m" = [] ∧
      (View.of {} ⟨0⟩ {}
        { fixed7 [] [⟨41, shaB.text, "in_progress", ⟨0⟩⟩] 5 with
          pulls := [pull7 [], outsidePull 8], main := "m" } [read7 (.ok [])] []).health = [] := by
  decide +kernel

theorem aHealthKeyKeepsItsStartAndAClearedOneGoes :
    (View.of {} ⟨0⟩ { health := [(.queued 31, ⟨⟨1600⟩⟩), (.stale 5, ⟨⟨1600⟩⟩)] }
        (fixed7 [] [queuedRun] 9999) [read7 (.ok [])] []).health = [(.queued 31, ⟨⟨1600⟩⟩)] := by
  decide +kernel

theorem aNewHealthKeyBesideAHeldOneBeginsNow :
    (View.of {} ⟨0⟩ { health := [(.unread 7 shaA.text .checks, ⟨⟨1000⟩⟩)] } (fixed7 [] [] 5)
        [read7 (.ok [])]
        (age7 { firstSeen := ⟨0⟩, misses := [(.look, 5), (.reviews, 5), (.checks, 5)] })).health =
      [(.unread 7 shaA.text .checks, ⟨⟨1000⟩⟩), (.unread 7 shaA.text .reviews, ⟨⟨5⟩⟩),
        (.unread 7 shaA.text .look, ⟨⟨5⟩⟩)] := by
  decide +kernel

def firstRead : View := View.of {} ⟨0⟩ {} (fixed7 ["o"] [queuedRun] 1300) [unread7] []

theorem aReReadAnHourLaterChangesNoPullOrHead :
    View.diff firstRead (View.of {} ⟨3600⟩ firstRead (fixed7 ["o"] [queuedRun] 4900) [unread7] []) =
      [.health ⟨.queued 31, none, some ⟨⟨4900⟩⟩⟩] := by
  decide +kernel

end Fixture

end MitosGate.Watch
