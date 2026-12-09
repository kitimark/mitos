module

public import MitosGate.Watch.Deliver.Report
import all MitosGate.Watch.Wake

public section

namespace MitosGate.Watch

open Land (Pr)

def Told.isWords (t : Told) : Bool := t.tier == .words

def Told.isHead (t : Told) : Bool :=
  match t.item with
  | .change (.head _) => true
  | _ => false

def Told.isEnd (t : Told) : Bool :=
  match t.item with
  | .closed _ | .gone _ _ => true
  | _ => false

inductive Rank
  | kept
  | head
  | owned
  | outside
  deriving DecidableEq, Repr

def Told.rank (t : Told) : Rank :=
  if t.isWords || t.isNote || (t.isEnd && t.tier == .owned) then .kept
  else if t.isHead then .head
  else if t.tier == .owned then .owned
  else .outside

structure Batch where
  shown : List Told
  more : Nat
  deriving DecidableEq

def batchCap : Nat := 30

def cuttable (ts : List Told) : List Told :=
  [Rank.head, .owned, .outside].flatMap fun r => ts.filter (·.rank == r)

@[expose]
def cut (cap : Nat) (ts : List Told) : Batch :=
  ⟨ts.filter (·.rank == .kept) ++ (cuttable ts).take cap, (cuttable ts).length - cap⟩

@[expose]
def finish (c : Consumer) (sub : Subscription) (rec : Records) (cap : Nat) (cs : ConsumerState)
    (s : Shared) : Batch × ConsumerState :=
  (cut cap (report c sub rec cs.under.topic cs.acked cs.pending s), cs.offer s sub)

def interval : Nat := 60
def window : Nat := 60
def pollBudget : Nat := 90
def stepSeconds : Nat := 2
@[expose]
def stepMs : Nat := 1000 * stepSeconds
@[expose]
def freshSlack : Nat := (pollBudget - interval) + stepSeconds

def firstWakeAfter : Option PollerTime → PollerTime → Bool → Option PollerTime
  | some t, _, _ => some t
  | none, now, waking => if waking then some now else none

structure Moment where
  private mk ::
  now : Nat
  started : Nat
  deadline : Nat
  lastTry : Nat
  lastOk : Nat
  failStreak : Nat
  waking : Bool
  words : Bool
  told : Bool
  firstWake : Nat
  leaseBusy : Bool
  deriving DecidableEq, Repr

def Moment.of (now started deadline : PollerTime) (s : Shared) (ts : List Told) (waking : Bool)
    (firstWake : Option PollerTime) (leaseBusy : Bool) : Moment :=
  { now := now.seconds, started := started.seconds, deadline := deadline.seconds,
    lastTry := s.lastTry.seconds, lastOk := s.lastOk.seconds, failStreak := s.failStreak,
    waking, words := ts.any Told.skipsWindow, told := !ts.isEmpty,
    firstWake := (firstWake.getD now).seconds, leaseBusy }

@[expose]
def Moment.minutes (m : Moment) : Nat := (m.now - m.started) / 60

inductive Move
  | deliver
  | poll
  | sleep
  | quiet
  | blind
  deriving DecidableEq, Repr

def pollDue (m : Moment) : Bool :=
  decide (m.now < m.lastTry) || decide (m.lastTry + interval ≤ m.now)

def Moment.mustDeliver (m : Moment) : Bool :=
  m.waking && (m.words || decide (m.firstWake + window ≤ m.now) || decide (m.deadline ≤ m.now))

def Moment.wantsPoll (m : Moment) : Bool :=
  pollDue m && (decide (m.now + pollBudget ≤ m.deadline) || decide (m.lastTry < m.started))

def Moment.atEnd (m : Moment) : Bool :=
  decide (m.deadline + pollBudget ≤ m.now) || (!m.wantsPoll && decide (m.deadline ≤ m.now))

def Moment.fresh (m : Moment) : Bool :=
  decide (min m.now m.deadline ≤ m.lastOk + interval + pollBudget + freshSlack) &&
    decide (m.failStreak < downAfter)

def Moment.ending (m : Moment) : Move :=
  if m.told then .deliver else if m.fresh then .quiet else .blind

def nextMove (m : Moment) : Move :=
  if m.mustDeliver then .deliver
  else if m.atEnd then m.ending
  else if m.wantsPoll then (if m.leaseBusy then .sleep else .poll)
  else .sleep

/-! The cut -/

def WordsAreNeverCut : Prop :=
  ∀ cap ts, ∀ t ∈ ts, t.tier = .words → t ∈ (cut cap ts).shown

def NotesAreNeverCut : Prop :=
  ∀ cap ts, ∀ t ∈ ts, t.isNote = true → t ∈ (cut cap ts).shown

def AnOwnedEndIsNeverCut : Prop :=
  ∀ cap ts, ∀ t ∈ ts, t.tier = .owned →
    ((∃ cl, t.item = .closed cl) ∨ ∃ p a, t.item = .gone p a) → t ∈ (cut cap ts).shown

def OutsideIsCutFirst : Prop :=
  ∀ cap ts,
    (∃ t ∈ (cut cap ts).shown, t.tier = .outside ∧ t.isNote = false ∧ t.isHead = false) →
    ∀ t ∈ ts, t.tier = .owned → t ∈ (cut cap ts).shown

def ChecksAreCutLast : Prop :=
  ∀ cap ts, (∃ t ∈ ts, t.isHead = true ∧ t ∉ (cut cap ts).shown) →
    ∀ u ∈ (cut cap ts).shown,
      (u.isWords || u.isNote || u.isHead || (u.isEnd && u.tier == .owned)) = true

def TheCutCountsEveryLine : Prop :=
  ∀ cap ts, (cut cap ts).shown.length + (cut cap ts).more = ts.length

/-! The offer -/

def OfferMarksTheReportedState : Prop :=
  ∀ c sub rec cap (cs : ConsumerState) (s : Shared),
    (finish c sub rec cap cs s).1 =
      cut cap (report c sub rec cs.under.topic cs.acked cs.pending s) ∧
    ∃ r, (finish c sub rec cap cs s).2 =
      { cs with pending := .offered (cs.offers + 1) s.mark r sub, offers := cs.offers + 1 }

def TheOfferIgnoresTheSubscription : Prop :=
  ∀ c (sub sub' : Subscription) rec cap (cs : ConsumerState) (s : Shared) seen,
    ((finish c sub rec cap cs s).2.ack seen).acked =
        ((finish c sub' rec cap cs s).2.ack seen).acked ∧
      (finish c sub rec cap cs s).2.offers = (finish c sub' rec cap cs s).2.offers

def CopiedTrailerNeverSpins : Prop :=
  ∀ c (sub : Subscription) rec (cs : ConsumerState) (s : Shared) n m r t (mo : Moment),
    cs.pending = .offered n m r t → t.topic = sub.topic → s.noNewsSince m →
    mo.waking = waking c sub rec (cs.ack (some n)).under.topic (cs.ack (some n)).acked
      (cs.ack (some n)).pending s →
    mo.now < mo.deadline → nextMove mo ≠ .deliver ∧ nextMove mo ≠ .quiet ∧ nextMove mo ≠ .blind

/-! The window -/

def SkipsWindowIsTheWordsKind : Prop :=
  ∀ (app : String) (t : Told),
    t.skipsWindow = (t.wakes && decide (t.item.subject app = .kinds [.words]))

def OnlyPossibleOwnerWordsSkipTheWindow : Prop :=
  ∀ now started deadline (s : Shared) ts waking firstWake busy,
    (Moment.of now started deadline s ts waking firstWake busy).words = true →
    ∃ t ∈ ts, t.wakes = true ∧
      ((∃ p, t.item = .post p ∧ ∀ a, p.speaker ≠ .app a) ∨
        ∃ x pl, t.item = .refused x ∧ x.kind = .post pl)

def OwnerWordsAreNotHeld : Prop :=
  ∀ m : Moment, m.waking = true → m.words = true → nextMove m = .deliver

def WakeIsDelivered : Prop :=
  ∀ m : Moment, m.waking = true → m.deadline ≤ m.now → nextMove m = .deliver

def CoalescingNeverPassesOneWindow : Prop :=
  ∀ m : Moment, m.waking = true → m.firstWake + window ≤ m.now → nextMove m = .deliver

/-! The end -/

def NeverEarlyEmpty : Prop :=
  ∀ m : Moment, (nextMove m = .quiet ∨ nextMove m = .blind) →
    m.deadline ≤ m.now ∧ m.waking = false ∧ m.told = false

def QuietEndAcksNothingUnshown : Prop :=
  ∀ now started deadline (s : Shared) ts waking firstWake busy,
    let m := Moment.of now started deadline s ts waking firstWake busy
    (nextMove m = .quiet ∨ nextMove m = .blind) → ts = []

def QuietCatchAllHidOnlyPeers : Prop :=
  ∀ now started deadline (s : Shared) (c : Consumer) (sub : Subscription) rec was acked pending
    waking firstWake busy, sub.topic.catchAll = true →
    let m := Moment.of now started deadline s (report c sub rec was acked pending s) waking
      firstWake busy
    (nextMove m = .quiet ∨ nextMove m = .blind) →
    notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked pending s = [] ∧
      ∀ t ∈ facts rec acked s, t.item.subject c.app = .kinds [.peers]

def EndsWithinOneBudget : Prop :=
  ∀ m : Moment, m.deadline + pollBudget ≤ m.now →
    nextMove m = .deliver ∨ nextMove m = .quiet ∨ nextMove m = .blind

def QuietOnlyAfterAFreshRead : Prop :=
  ∀ m : Moment, nextMove m = .quiet →
    min m.now m.deadline ≤ m.lastOk + interval + pollBudget + freshSlack ∧
      m.failStreak < downAfter

def BlindOnlyWithoutAFreshRead : Prop :=
  ∀ m : Moment, nextMove m = .blind →
    m.lastOk + interval + pollBudget + freshSlack < min m.now m.deadline ∨
      downAfter ≤ m.failStreak

def AHealthyWaitNeverEndsBlind : Prop :=
  ∀ m : Moment, m.failStreak < downAfter →
    m.deadline ≤ m.lastOk + interval + pollBudget + freshSlack → nextMove m ≠ .blind

/-! The poll -/

def TheFirstPollIsAlwaysTried : Prop :=
  ∀ m : Moment, m.waking = false → m.lastTry < m.started → pollDue m = true →
    m.leaseBusy = false → m.now < m.deadline + pollBudget → nextMove m = .poll

def ABusyLeaseNeverPolls : Prop :=
  ∀ m : Moment, m.leaseBusy = true → nextMove m ≠ .poll

def NoPollPastTheBudget : Prop :=
  ∀ m : Moment, nextMove m = .poll →
    (m.now + pollBudget ≤ m.deadline ∨ m.lastTry < m.started) ∧ m.now < m.deadline + pollBudget

/-! Proofs of the statements about `nextMove` -/

theorem Moment.mustDeliver_iff (m : Moment) : m.mustDeliver = true ↔
    m.waking = true ∧ (m.words = true ∨ m.firstWake + window ≤ m.now ∨ m.deadline ≤ m.now) := by
  simp [Moment.mustDeliver, or_assoc]

theorem Moment.wantsPoll_iff (m : Moment) : m.wantsPoll = true ↔
    (m.now < m.lastTry ∨ m.lastTry + interval ≤ m.now) ∧
      (m.now + pollBudget ≤ m.deadline ∨ m.lastTry < m.started) := by
  simp [Moment.wantsPoll, pollDue]

theorem Moment.atEnd_iff (m : Moment) : m.atEnd = true ↔
    m.deadline + pollBudget ≤ m.now ∨ (m.wantsPoll = false ∧ m.deadline ≤ m.now) := by
  simp [Moment.atEnd]

theorem Moment.fresh_iff (m : Moment) : m.fresh = true ↔
    min m.now m.deadline ≤ m.lastOk + interval + pollBudget + freshSlack ∧
      m.failStreak < downAfter := by
  simp [Moment.fresh]

theorem nextMove_deliver_iff (m : Moment) : nextMove m = .deliver ↔
    m.mustDeliver = true ∨ (m.atEnd = true ∧ m.told = true) := by
  cases h1 : m.mustDeliver <;> cases h2 : m.atEnd <;> cases h3 : m.wantsPoll <;>
    cases h4 : m.leaseBusy <;> cases h5 : m.told <;> cases h6 : m.fresh <;>
    simp [nextMove, Moment.ending, h1, h2, h3, h4, h5, h6]

theorem nextMove_quiet_iff (m : Moment) : nextMove m = .quiet ↔
    m.mustDeliver = false ∧ m.atEnd = true ∧ m.told = false ∧ m.fresh = true := by
  cases h1 : m.mustDeliver <;> cases h2 : m.atEnd <;> cases h3 : m.wantsPoll <;>
    cases h4 : m.leaseBusy <;> cases h5 : m.told <;> cases h6 : m.fresh <;>
    simp [nextMove, Moment.ending, h1, h2, h3, h4, h5, h6]

theorem nextMove_blind_iff (m : Moment) : nextMove m = .blind ↔
    m.mustDeliver = false ∧ m.atEnd = true ∧ m.told = false ∧ m.fresh = false := by
  cases h1 : m.mustDeliver <;> cases h2 : m.atEnd <;> cases h3 : m.wantsPoll <;>
    cases h4 : m.leaseBusy <;> cases h5 : m.told <;> cases h6 : m.fresh <;>
    simp [nextMove, Moment.ending, h1, h2, h3, h4, h5, h6]

theorem nextMove_poll_iff (m : Moment) : nextMove m = .poll ↔
    m.mustDeliver = false ∧ m.atEnd = false ∧ m.wantsPoll = true ∧ m.leaseBusy = false := by
  cases h1 : m.mustDeliver <;> cases h2 : m.atEnd <;> cases h3 : m.wantsPoll <;>
    cases h4 : m.leaseBusy <;> cases h5 : m.told <;> cases h6 : m.fresh <;>
    simp [nextMove, Moment.ending, h1, h2, h3, h4, h5, h6]

theorem nextMove_sleep_iff (m : Moment) : nextMove m = .sleep ↔
    m.mustDeliver = false ∧ m.atEnd = false ∧ (m.wantsPoll = false ∨ m.leaseBusy = true) := by
  cases h1 : m.mustDeliver <;> cases h2 : m.atEnd <;> cases h3 : m.wantsPoll <;>
    cases h4 : m.leaseBusy <;> cases h5 : m.told <;> cases h6 : m.fresh <;>
    simp [nextMove, Moment.ending, h1, h2, h3, h4, h5, h6]

theorem ownerWordsAreNotHeld : OwnerWordsAreNotHeld := by
  intro m hw hx
  rw [nextMove_deliver_iff, Moment.mustDeliver_iff]
  exact .inl ⟨hw, .inl hx⟩

theorem wakeIsDelivered : WakeIsDelivered := by
  intro m hw hd
  rw [nextMove_deliver_iff, Moment.mustDeliver_iff]
  exact .inl ⟨hw, .inr (.inr hd)⟩

theorem coalescingNeverPassesOneWindow : CoalescingNeverPassesOneWindow := by
  intro m hw hf
  rw [nextMove_deliver_iff, Moment.mustDeliver_iff]
  exact .inl ⟨hw, .inr (.inl hf)⟩

theorem neverEarlyEmpty : NeverEarlyEmpty := by
  intro m h
  have key : m.mustDeliver = false ∧ m.atEnd = true ∧ m.told = false := by
    rcases h with h | h
    · have := (nextMove_quiet_iff m).mp h; exact ⟨this.1, this.2.1, this.2.2.1⟩
    · have := (nextMove_blind_iff m).mp h; exact ⟨this.1, this.2.1, this.2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := key
  have h2' := (Moment.atEnd_iff m).mp h2
  have hd : m.deadline ≤ m.now := by unfold pollBudget at h2'; omega
  refine ⟨hd, ?_, h3⟩
  by_cases hw : m.waking = true
  · exfalso
    have := (Moment.mustDeliver_iff m).mpr ⟨hw, .inr (.inr hd)⟩
    simp_all
  · simpa using hw

theorem endsWithinOneBudget : EndsWithinOneBudget := by
  intro m h
  by_cases h1 : m.mustDeliver = true
  · exact .inl ((nextMove_deliver_iff m).mpr (.inl h1))
  · have h2 : m.atEnd = true := (Moment.atEnd_iff m).mpr (.inl h)
    cases ht : m.told
    · cases hf : m.fresh
      · exact .inr (.inr ((nextMove_blind_iff m).mpr ⟨by simpa using h1, h2, ht, hf⟩))
      · exact .inr (.inl ((nextMove_quiet_iff m).mpr ⟨by simpa using h1, h2, ht, hf⟩))
    · exact .inl ((nextMove_deliver_iff m).mpr (.inr ⟨h2, ht⟩))

theorem quietOnlyAfterAFreshRead : QuietOnlyAfterAFreshRead := by
  intro m h
  exact (Moment.fresh_iff m).mp ((nextMove_quiet_iff m).mp h).2.2.2

theorem blindOnlyWithoutAFreshRead : BlindOnlyWithoutAFreshRead := by
  intro m h
  have := ((nextMove_blind_iff m).mp h).2.2.2
  have : ¬(m.fresh = true) := by simp [this]
  rw [Moment.fresh_iff] at this
  omega

theorem aHealthyWaitNeverEndsBlind : AHealthyWaitNeverEndsBlind := by
  intro m hf hd hb
  have := ((nextMove_blind_iff m).mp hb).2.2.2
  have : ¬(m.fresh = true) := by simp [this]
  rw [Moment.fresh_iff] at this
  omega

theorem theFirstPollIsAlwaysTried : TheFirstPollIsAlwaysTried := by
  intro m hw hs hd hl hn
  rw [nextMove_poll_iff]
  have hnm : m.mustDeliver = false := by
    cases h : m.mustDeliver
    · rfl
    · have := (Moment.mustDeliver_iff m).mp h; simp_all
  have hdue : m.wantsPoll = true := by
    rw [Moment.wantsPoll_iff]
    simp [pollDue] at hd
    exact ⟨hd, .inr hs⟩
  have hne : m.atEnd = false := by
    cases h : m.atEnd
    · rfl
    · have := (Moment.atEnd_iff m).mp h
      unfold pollBudget at *
      simp [hdue] at this
      omega
  exact ⟨hnm, hne, hdue, hl⟩

theorem aBusyLeaseNeverPolls : ABusyLeaseNeverPolls := by
  intro m hb hp
  have := ((nextMove_poll_iff m).mp hp).2.2.2
  simp_all

theorem noPollPastTheBudget : NoPollPastTheBudget := by
  intro m hp
  obtain ⟨h1, h2, h3, h4⟩ := (nextMove_poll_iff m).mp hp
  have := (Moment.wantsPoll_iff m).mp h3
  refine ⟨this.2, ?_⟩
  by_cases hc : m.now < m.deadline + pollBudget
  · exact hc
  · have : m.atEnd = true := (Moment.atEnd_iff m).mpr (.inl (by omega))
    simp_all

theorem Change.words_not_mem_kinds (ch : Change) : .words ∉ ch.kinds := by
  rcases ch with ⟨p, b, a⟩ | ⟨p, b, _ | a⟩ | d
  · rcases b with _ | ⟨au, _, _⟩ <;> rcases a with _ | ⟨au', _, _⟩ <;>
      (try cases au) <;> (try cases au') <;> simp [Change.kinds, Change.lineKinds?, Author.kind,
        LineKinds.items]
  · simp [Change.kinds, Change.lineKinds?]
  · rw [Change.kinds_head]
    split <;> split <;> simp
  · simp [Change.kinds, Change.lineKinds?, LineKinds.items]

theorem skipsWindowIsTheWordsKind : SkipsWindowIsTheWordsKind := by
  intro app t
  obtain ⟨i, tier, w⟩ := t
  cases w
  · simp [Told.skipsWindow]
  · cases i with
    | post p =>
      cases hs : p.speaker <;> simp [Told.skipsWindow, ToldItem.subject, Post.kind, hs]
      split <;> simp
    | refused x =>
      obtain ⟨k, _, _, _⟩ := x
      cases k <;> simp [Told.skipsWindow, ToldItem.subject, Refused.lineKind]
    | change ch =>
      have h : ch.kinds ≠ [.words] := fun e => Change.words_not_mem_kinds ch (e ▸ List.mem_singleton_self _)
      simp [Told.skipsWindow, ToldItem.subject, h]
    | closed cl => cases hc : cl.author <;> simp [Told.skipsWindow, ToldItem.subject, Author.kind, hc]
    | gone p a => cases a <;> simp [Told.skipsWindow, ToldItem.subject, Author.kind]
    | note n => simp [Told.skipsWindow, ToldItem.subject]

theorem onlyPossibleOwnerWordsSkipTheWindow : OnlyPossibleOwnerWordsSkipTheWindow := by
  intro now started deadline s ts waking firstWake busy h
  simp only [Moment.of, List.any_eq_true] at h
  obtain ⟨t, ht, hs⟩ := h
  exact ⟨t, ht, (Told.skipsWindow_iff t).mp hs⟩

theorem quietEndAcksNothingUnshown : QuietEndAcksNothingUnshown := by
  intro now started deadline s ts waking firstWake busy m h
  have := (neverEarlyEmpty m h).2.2
  simpa [m, Moment.of] using this

theorem quietCatchAllHidOnlyPeers : QuietCatchAllHidOnlyPeers := by
  intro now started deadline s c sub rec was acked pending waking firstWake busy hc m h
  have hts : report c sub rec was acked pending s = [] :=
    quietEndAcksNothingUnshown now started deadline s _ waking firstWake busy h
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_, fun t ht => ?_⟩
  · have := everyNoteIsReported c sub rec was acked pending s t ht
    rw [hts] at this
    simp at this
  · by_cases hne : t.item.subject c.app = .kinds [.peers]
    · exact hne
    · obtain ⟨u, hu, -⟩ := theCatchAllHearsEverything c sub rec was acked pending s hc t ht hne
      rw [hts] at hu
      simp at hu

theorem copiedTrailerNeverSpins : CopiedTrailerNeverSpins := by
  intro c sub rec cs s n m r t mo hp ht hn hw hlt
  have hack : cs.ack (some n) = { cs with acked := m, under := t, pending := .nothing } := by
    simp [ConsumerState.ack, hp]
  rw [hack] at hw
  have hrep : report c sub rec t.topic m .nothing s = [] := by
    rw [ht]; exact noNewsStaysQuiet c sub rec s m hn
  have hw' : mo.waking = false := by
    rw [hw]; simp [waking, Pending.wakeFrom, hrep]
  have hnm : mo.mustDeliver = false := by simp [Moment.mustDeliver, hw']
  have hae : mo.atEnd = false := by
    cases h : mo.atEnd
    · rfl
    · have := (Moment.atEnd_iff mo).mp h
      unfold pollBudget at this
      omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (nextMove_deliver_iff mo).mp h
    simp_all
  · have := ((nextMove_quiet_iff mo).mp h).2.1
    simp_all
  · have := ((nextMove_blind_iff mo).mp h).2.1
    simp_all

theorem offerMarksTheReportedState : OfferMarksTheReportedState := by
  intro c sub rec cap cs s
  exact ⟨rfl, cs.pending.repeats, rfl⟩

theorem theOfferIgnoresTheSubscription : TheOfferIgnoresTheSubscription := by
  intro c sub sub' rec cap cs s seen
  cases seen with
  | none => simp [finish, ConsumerState.offer, ConsumerState.ack]
  | some k =>
    by_cases h : cs.offers + 1 = k <;> simp [finish, ConsumerState.offer, ConsumerState.ack, h]

/-! Proofs of the statements about the cut -/

theorem Told.isWords_iff (t : Told) : t.isWords = true ↔ t.tier = .words := by
  cases h : t.tier <;> simp [Told.isWords, h]

theorem Told.isHead_iff (t : Told) : t.isHead = true ↔ ∃ d, t.item = .change (.head d) := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> try (simp [Told.isHead]; done)
  rename_i ch
  cases ch <;> simp [Told.isHead]

theorem Told.isEnd_iff (t : Told) :
    t.isEnd = true ↔ (∃ cl, t.item = .closed cl) ∨ ∃ p a, t.item = .gone p a := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> simp [Told.isEnd]

theorem Told.rank_eq_kept_iff (t : Told) : t.rank = .kept ↔
    t.tier = .words ∨ t.isNote = true ∨ (t.isEnd = true ∧ t.tier = .owned) := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> (rename_i ch; cases ch) <;> cases tier <;>
    simp [Told.rank, Told.isWords, Told.isNote, Told.isEnd, Told.isHead]

theorem Told.rank_eq_head_iff (t : Told) : t.rank = .head ↔ t.isHead = true ∧ t.tier ≠ .words := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> (rename_i ch; cases ch) <;> cases tier <;>
    simp [Told.rank, Told.isWords, Told.isNote, Told.isEnd, Told.isHead]

theorem Told.rank_eq_owned_iff (t : Told) : t.rank = .owned ↔
    t.tier = .owned ∧ t.isHead = false ∧ t.isNote = false ∧ t.isEnd = false := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> (rename_i ch; cases ch) <;> cases tier <;>
    simp [Told.rank, Told.isWords, Told.isNote, Told.isEnd, Told.isHead]

theorem Told.rank_eq_outside_iff (t : Told) : t.rank = .outside ↔
    t.tier = .outside ∧ t.isHead = false ∧ t.isNote = false := by
  obtain ⟨i, tier, w⟩ := t
  cases i <;> (rename_i ch; cases ch) <;> cases tier <;>
    simp [Told.rank, Told.isWords, Told.isNote, Told.isEnd, Told.isHead]

theorem cuttable_eq (ts : List Told) : cuttable ts =
    ts.filter (·.rank == .head) ++ ts.filter (·.rank == .owned) ++ ts.filter (·.rank == .outside) := by
  simp [cuttable, List.append_assoc]

theorem mem_cuttable {ts : List Told} {t : Told} : t ∈ cuttable ts ↔ t ∈ ts ∧ t.rank ≠ .kept := by
  simp only [cuttable, List.mem_flatMap, List.mem_cons, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r, hr, ht, hr'⟩; subst hr'; rcases hr with h | h | h | h <;> simp_all
  · rintro ⟨ht, hk⟩
    refine ⟨t.rank, ?_, ht, rfl⟩
    cases h : t.rank <;> simp_all

theorem length_cuttable (ts : List Told) :
    (ts.filter (·.rank == .kept)).length + (cuttable ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [cuttable, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
      List.length_append] at ih ⊢
    cases t.rank <;> simp <;> omega

theorem cut_shown (cap : Nat) (ts : List Told) :
    (cut cap ts).shown = ts.filter (·.rank == .kept) ++ (cuttable ts).take cap := rfl

theorem cut_more (cap : Nat) (ts : List Told) : (cut cap ts).more = (cuttable ts).length - cap := rfl

theorem mem_cut {cap : Nat} {ts : List Told} {t : Told} :
    t ∈ (cut cap ts).shown ↔ (t ∈ ts ∧ t.rank = .kept) ∨ t ∈ (cuttable ts).take cap := by
  simp [cut]

theorem wordsAreNeverCut : WordsAreNeverCut := by
  intro cap ts t ht hw
  exact mem_cut.mpr (.inl ⟨ht, (Told.rank_eq_kept_iff t).mpr (.inl hw)⟩)

theorem notesAreNeverCut : NotesAreNeverCut := by
  intro cap ts t ht hn
  exact mem_cut.mpr (.inl ⟨ht, (Told.rank_eq_kept_iff t).mpr (.inr (.inl hn))⟩)

theorem anOwnedEndIsNeverCut : AnOwnedEndIsNeverCut := by
  intro cap ts t ht hto hend
  exact mem_cut.mpr (.inl ⟨ht, (Told.rank_eq_kept_iff t).mpr
    (.inr (.inr ⟨(Told.isEnd_iff t).mpr hend, hto⟩))⟩)

theorem theCutCountsEveryLine : TheCutCountsEveryLine := by
  intro cap ts
  have := length_cuttable ts
  simp only [cut, List.length_append, List.length_take]
  omega

theorem outsideIsCutFirst : OutsideIsCutFirst := by
  intro cap ts ⟨t, hts, ho, hn, hh⟩ u hu hown
  have hrt : t.rank = .outside := (Told.rank_eq_outside_iff t).mpr ⟨ho, hh, hn⟩
  have htake : t ∈ (cuttable ts).take cap := by
    rcases mem_cut.mp hts with ⟨_, h⟩ | h
    · rw [hrt] at h; cases h
    · exact h
  rw [cuttable_eq] at htake
  have hle : (ts.filter (·.rank == .head) ++ ts.filter (·.rank == .owned)).length ≤ cap := by
    apply Nat.le_of_not_lt; intro hlt
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at htake
    have := List.mem_of_mem_take htake
    simp only [List.mem_append, List.mem_filter, beq_iff_eq, hrt] at this
    rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  apply mem_cut.mpr
  cases hr : u.rank
  · exact .inl ⟨hu, rfl⟩
  · right
    rw [cuttable_eq, List.take_append, List.take_of_length_le hle]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, by simp [hr]⟩))
  · right
    rw [cuttable_eq, List.take_append, List.take_of_length_le hle]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hr]⟩))
  · have := ((Told.rank_eq_outside_iff u).mp hr).1; simp_all

theorem checksAreCutLast : ChecksAreCutLast := by
  intro cap ts ⟨t, ht, hh, hn⟩ u hu
  have hk : t.rank ≠ .kept := fun h => hn (mem_cut.mpr (.inl ⟨ht, h⟩))
  have htw : t.tier ≠ .words := fun h => hk ((Told.rank_eq_kept_iff t).mpr (.inl h))
  have hrt : t.rank = .head := (Told.rank_eq_head_iff t).mpr ⟨hh, htw⟩
  have hlt : cap < (ts.filter (·.rank == .head)).length := by
    apply Nat.lt_of_not_le; intro hle
    apply hn; apply mem_cut.mpr; right
    rw [cuttable_eq, List.append_assoc, List.take_append, List.take_of_length_le hle]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨ht, by simp [hrt]⟩)
  rcases mem_cut.mp hu with ⟨_, hk'⟩ | hu'
  · rcases (Told.rank_eq_kept_iff u).mp hk' with h | h | ⟨h1, h2⟩
    · simp [Told.isWords, h]
    · simp [h]
    · simp [h1, h2]
  · rw [cuttable_eq, List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt)] at hu'
    have := (List.mem_filter.mp (List.mem_of_mem_take hu')).2
    have hh' := ((Told.rank_eq_head_iff u).mp (by simpa using this)).1
    simp [hh']

/-! The other functions, each characterized on every input -/

theorem finish_eq (c : Consumer) (sub : Subscription) (rec : Records) (cap : Nat)
    (cs : ConsumerState) (s : Shared) : finish c sub rec cap cs s =
      (cut cap (report c sub rec cs.under.topic cs.acked cs.pending s), cs.offer s sub) := rfl

theorem Moment.of_fields (now started deadline : PollerTime) (s : Shared) (ts : List Told)
    (waking : Bool) (firstWake : Option PollerTime) (busy : Bool) :
    let m := Moment.of now started deadline s ts waking firstWake busy
    m.now = now.seconds ∧ m.started = started.seconds ∧ m.deadline = deadline.seconds ∧
      m.lastTry = s.lastTry.seconds ∧ m.lastOk = s.lastOk.seconds ∧ m.failStreak = s.failStreak ∧
      m.waking = waking ∧ m.words = ts.any Told.skipsWindow ∧ m.told = !ts.isEmpty ∧
      m.firstWake = (firstWake.getD now).seconds ∧ m.leaseBusy = busy := by
  simp [Moment.of]

theorem pollDue_iff (m : Moment) : pollDue m = true ↔
    m.now < m.lastTry ∨ m.lastTry + interval ≤ m.now := by
  simp [pollDue]

theorem Moment.ending_iff (m : Moment) :
    (m.ending = .deliver ↔ m.told = true) ∧
    (m.ending = .quiet ↔ m.told = false ∧ m.fresh = true) ∧
    (m.ending = .blind ↔ m.told = false ∧ m.fresh = false) := by
  cases h1 : m.told <;> cases h2 : m.fresh <;> simp [Moment.ending, h1, h2]

theorem freshSlack_eq : freshSlack = (pollBudget - interval) + stepSeconds := rfl

theorem stepMs_eq : stepMs = 1000 * stepSeconds := rfl

theorem interval_le_pollBudget : interval ≤ pollBudget := by decide

theorem freshBound_eq : interval + pollBudget + freshSlack = 2 * pollBudget + stepSeconds := by
  decide

theorem firstWakeAfter_eq (now : PollerTime) :
    (∀ t waking, firstWakeAfter (some t) now waking = some t) ∧
      firstWakeAfter none now true = some now ∧ firstWakeAfter none now false = none :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Moment.minutes_eq (m : Moment) : m.minutes = (m.now - m.started) / 60 := rfl

namespace Fixture

def waitAt (c : Consumer) (sub : Subscription) (cs : ConsumerState) (s : Shared) (now deadline : Nat)
    (firstWake : Option Nat) : Moment :=
  Moment.of ⟨now⟩ ⟨0⟩ ⟨deadline⟩ { s with lastTry := ⟨now - 5⟩, lastOk := ⟨now - 5⟩ }
    (report c sub noRecords cs.under.topic cs.acked cs.pending s)
    (waking c sub noRecords cs.under.topic cs.acked cs.pending s) (firstWake.map fun n => ⟨n⟩) false

def fresh0 : ConsumerState := ConsumerState.fresh (sAt 1 {} []).mark {} 500000

def fresh1 : ConsumerState := ConsumerState.fresh (sAt 1 (view7 pendingGate) []).mark {} 500000

def sRed : Shared := sAt 2 (view7 redGate) []

def lit (now deadline lastTry lastOk failStreak : Nat) (waking words told : Bool) : Moment :=
  { now, started := 0, deadline, lastTry, lastOk, failStreak, waking, words, told,
    firstWake := now, leaseBusy := false }

theorem theStepAndItsSlackAreNamed :
    stepSeconds = 2 ∧ stepMs = 2000 ∧ freshSlack = 32 ∧ interval + pollBudget + freshSlack = 182 ∧
      downAfter = 5 := by
  decide +kernel

private theorem aMomentReadsEachFieldFromItsOwnSource :
    let s : Shared := { s0 with lastTry := ⟨90⟩, lastOk := ⟨40⟩, failStreak := 2 }
    Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s [aRedCheck] true (some ⟨50⟩) true =
        { now := 100, started := 10, deadline := 1740, lastTry := 90, lastOk := 40, failStreak := 2,
          waking := true, words := false, told := true, firstWake := 50, leaseBusy := true } ∧
      (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s [anOwnerComment] false none false).firstWake = 100 ∧
      (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s [anOwnerComment] false none false).words = true ∧
      (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s [] false none false).told = false := by
  decide +kernel

theorem aMomentSaysWordsOnlyWhenSomeLineSkipsTheWindow :
    (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s0 [] false none false).words = false ∧
      (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s0 [aRedCheck, anOwnerComment] false none false).words = true ∧
      (Moment.of ⟨100⟩ ⟨10⟩ ⟨1740⟩ s0 [aRedCheck, aRedCheck] false none false).words = false := by
  decide +kernel

theorem ownerWordsSkipTheWindow :
    let s := sAt 2 {} [⟨.post (ownerSays 42 512), 2⟩]
    let m := waitAt root {} fresh0 s 100 1740 (some 100)
    m.waking = true ∧ m.words = true ∧ nextMove m = .deliver := by
  decide +kernel

theorem untoldWordsSkipTheWindow :
    let s := sAt 2 {} [⟨.post anUntoldPost, 2⟩]
    let m := waitAt root {} fresh0 s 100 1740 (some 100)
    m.waking = true ∧ m.words = true ∧ nextMove m = .deliver := by
  decide +kernel

theorem anAgentAppPostWaitsForTheWindow :
    let s := sAt 2 {} [⟨.post aClaudeAppPost, 2⟩]
    let at' (now : Nat) := waitAt codex {} fresh0 s now 1740 (some 100)
    (at' 100).waking = true ∧ (at' 100).words = false ∧ nextMove (at' 100) = .sleep ∧
      nextMove (at' 159) = .sleep ∧ nextMove (at' 160) = .deliver := by
  decide +kernel

theorem aWindowThatEndsAtTheDeadlineDelivers :
    let s := sAt 2 {} [⟨.post aClaudeAppPost, 2⟩]
    nextMove (waitAt codex {} fresh0 s 1740 1740 (some 1735)) = .deliver := by
  decide +kernel

theorem copiedTrailerBlocks :
    let cs := offered1.ack (some 500001)
    report root {} noRecords {} cs.acked cs.pending sRed = [] ∧
      (waitAt root {} cs sRed 100 1740 none).waking = false ∧
      nextMove (waitAt root {} cs sRed 100 1740 none) = .sleep ∧
      nextMove (waitAt root {} cs sRed 1739 1740 none) = .sleep ∧
      nextMove (waitAt root {} cs sRed 1740 1740 none) = .quiet ∧
      nextMove (waitAt root {} offered1 sRed 160 1740 (some 100)) = .deliver := by
  decide +kernel

def sA : Shared := okStep 1000 (fixed7 [] [] tNow) [read7 (.ok [])] s0

def sB : Shared := okStep 1060 (fixed7 [] [] (tNow + 60)) [read7 (.ok [])] sA

theorem copiedTrailerBlocksAcrossARereadPoll :
    let cs := ((ConsumerState.fresh sA.mark {} 500000).offer sA {}).ack (some 500001)
    sB.polls = sA.polls + 1 ∧ sB.lastTry = ⟨1060⟩ ∧ report root {} noRecords {} cs.acked cs.pending sB = [] ∧
      waking root {} noRecords {} cs.acked cs.pending sB = false ∧
      nextMove (waitAt root {} cs sB 1100 1740 none) = .sleep ∧
      nextMove (waitAt root {} cs sB 1740 1740 none) = .quiet := by
  decide +kernel

theorem anOutsidePullRidesToTheDeadline :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 := sAt 2 { view7 pendingGate with pulls := [(7, ownPull [] []), (9, outsidePullFacts [])] } []
    let cs := ConsumerState.fresh s1.mark {} 500000
    let m := waitAt root {} cs s2 100 1740 none
    m.told = true ∧ m.waking = false ∧ nextMove m = .sleep ∧
      nextMove (waitAt root {} cs s2 1739 1740 none) = .sleep ∧
      nextMove (waitAt root {} cs s2 1740 1740 none) = .deliver := by
  decide +kernel

theorem aClaudeAppPostEndsQuietForTheRootAndWakesCodex :
    let s := sAt 2 {} [⟨.post aClaudeAppPost, 2⟩]
    nextMove (waitAt root {} fresh0 s 1740 1740 none) = .quiet ∧
      nextMove (waitAt codex {} fresh0 s 1740 1740 (some 100)) = .deliver := by
  decide +kernel

theorem nothingToldEndsQuiet :
    nextMove (lit 1800 1740 1790 1790 0 false false false) = .quiet := by decide +kernel

theorem aToldItemAtTheEndIsDelivered :
    nextMove (lit 1800 1740 1790 1790 0 false false true) = .deliver := by decide +kernel

theorem aHealthyWaitAtTheDeadlineEndsQuiet :
    nextMove (lit 1741 1740 1590 1590 0 false false false) = .quiet := by decide +kernel

theorem theFreshnessEdgeIs182SecondsAfterTheLastRead :
    nextMove (lit 1740 1740 1700 1558 0 false false false) = .quiet ∧
      nextMove (lit 1740 1740 1700 1557 0 false false false) = .blind ∧
      nextMove (lit 5000 1740 1700 1558 0 false false false) = .quiet ∧
      nextMove (lit 5000 1740 4990 1558 0 false false false) = .quiet := by
  decide +kernel

theorem aFailingGitHubEndsBlindNotQuiet :
    nextMove (lit 1740 1740 1735 1700 4 false false false) = .quiet ∧
      nextMove (lit 1740 1740 1735 1700 5 false false false) = .blind := by
  decide +kernel

private theorem aWaitPastItsBudgetEndsEvenWithTheFirstPollUntried :
    let m (now : Nat) : Moment :=
      { lit now 10000 0 0 0 false false false with started := 10000 }
    nextMove (m 10089) = .poll ∧ nextMove (m 10090) = .blind ∧
      nextMove { m 10090 with told := true } = .deliver := by
  decide +kernel

private theorem theFirstPollIsTriedEvenOnAZeroLengthWait :
    nextMove { lit 100 100 0 0 0 false false false with started := 100 } = .poll ∧
      nextMove { lit 100 100 0 0 0 false false false with started := 100, leaseBusy := true } =
        .sleep := by
  decide +kernel

private theorem aBusyLeaseSleepsAndAWokenWaitDeliversAnyway :
    nextMove { lit 100 1740 30 30 0 false false false with leaseBusy := true } = .sleep ∧
      nextMove { lit 100 1740 30 30 0 true false true with leaseBusy := true, firstWake := 40 } =
        .deliver := by
  decide +kernel

private theorem aWakeAtTheDeadlineIsDeliveredBeforeTheFirstPoll :
    let m : Moment := { lit 100 100 0 0 0 true false true with started := 100, firstWake := 99 }
    nextMove m = .deliver ∧ nextMove { m with waking := false } = .poll := by
  decide +kernel

theorem aPollIsDueAfterOneIntervalAndAfterTheClockGoesBack :
    nextMove (lit 159 1740 100 100 0 false false false) = .sleep ∧
      nextMove (lit 160 1740 100 100 0 false false false) = .poll ∧
      nextMove (lit 100 1740 500 500 0 false false false) = .poll ∧
      nextMove (lit 100 1740 95 95 0 false false false) = .sleep ∧
      nextMove (lit 100 1740 100 100 0 false false false) = .sleep ∧
      nextMove (lit 1010 1740 1000 900 1 false false false) = .sleep := by
  decide +kernel

private theorem aFirstPollThatFailedIsNotTriedAgainPastTheFit :
    nextMove { lit 161 100 0 0 0 false false false with started := 100 } = .poll ∧
      nextMove { lit 161 100 101 0 1 false false false with started := 100 } = .quiet := by
  decide +kernel

private theorem aPollJustTriedAtTheStartIsTheFirstPoll :
    nextMove { lit 161 100 100 0 1 false false false with started := 100 } = .quiet ∧
      nextMove { lit 161 100 99 0 1 false false false with started := 100 } = .poll := by
  decide +kernel

theorem aWakeWinsOverTheEnd :
    nextMove (lit 1830 1740 1700 1700 0 true false false) = .deliver ∧
      nextMove (lit 1830 1740 1700 1700 0 false false false) = .quiet := by
  decide +kernel

theorem aDuePollThatDoesNotFitIsNotStarted :
    nextMove (lit 1650 1740 1590 1590 0 false false false) = .poll ∧
      nextMove (lit 1651 1740 1591 1591 0 false false false) = .sleep := by
  decide +kernel

theorem aSlowHealthyWaitPollsOnceMoreOrEndsQuiet :
    nextMove (lit 1093 1183 1000 1000 0 false false false) = .poll ∧
      nextMove (lit 1093 1182 1000 1000 0 false false false) = .sleep ∧
      nextMove (lit 1182 1182 1000 1000 0 false false false) = .quiet ∧
      nextMove (lit 1183 1183 1000 1000 0 false false false) = .blind := by
  decide +kernel

theorem aRidingBatchIsDeliveredWhileGitHubFails :
    let s : Shared := { s0 with failStreak := 5, lastTry := ⟨2600⟩, lastOk := ⟨900⟩ }
    let ts : List Told := [{ aRedCheck with wakes := false }]
    nextMove (Moment.of ⟨2610⟩ ⟨1000⟩ ⟨2620⟩ s ts false none false) = .sleep ∧
      nextMove (Moment.of ⟨2620⟩ ⟨1000⟩ ⟨2620⟩ s ts false none false) = .deliver ∧
      nextMove (Moment.of ⟨2620⟩ ⟨1000⟩ ⟨2620⟩ s [] false none false) = .blind := by
  decide +kernel

theorem aWindowStartsAtTheFirstWakeAndALaterWakeKeepsIt :
    let s : Shared := { s0 with lastTry := ⟨1000⟩, lastOk := ⟨1000⟩ }
    let ts : List Told := [⟨.post aClaudeAppPost, .words, true⟩]
    let fw0 := firstWakeAfter none ⟨1005⟩ false
    let fw1 := firstWakeAfter fw0 ⟨1010⟩ true
    let fw2 := firstWakeAfter fw1 ⟨1069⟩ true
    fw0 = none ∧ fw1 = some ⟨1010⟩ ∧ fw2 = some ⟨1010⟩ ∧ firstWakeAfter fw1 ⟨1030⟩ false = fw1 ∧
      nextMove (Moment.of ⟨1010⟩ ⟨1000⟩ ⟨2620⟩ s ts true fw1 false) = .sleep ∧
      nextMove (Moment.of ⟨1069⟩ ⟨1000⟩ ⟨2620⟩ s ts true fw2 false) = .poll ∧
      nextMove (Moment.of ⟨1070⟩ ⟨1000⟩ ⟨2620⟩ s ts true (firstWakeAfter fw2 ⟨1070⟩ true) false) =
        .deliver := by
  decide +kernel

theorem aWaitCountsTheWholeMinutesSinceItStarted :
    (Moment.of ⟨1720⟩ ⟨100⟩ ⟨1720⟩ s0 [] false none false).minutes = 27 ∧
      (Moment.of ⟨1719⟩ ⟨100⟩ ⟨1720⟩ s0 [] false none false).minutes = 26 ∧
      (Moment.of ⟨1809⟩ ⟨100⟩ ⟨1720⟩ s0 [] false none false).minutes = 28 ∧
      (Moment.of ⟨50⟩ ⟨100⟩ ⟨1720⟩ s0 [] false none false).minutes = 0 := by
  decide +kernel

/-! The cut and the offer -/

def anOutsideCheck : Told :=
  ⟨.change (.head ⟨514, none, some ⟨"abc1234", { gate := some (.done "failure") }⟩⟩), .outside, true⟩

def anOutsideOpen : Told :=
  ⟨.change (.pull ⟨9, none, some (outsidePullFacts [])⟩), .outside, true⟩

def anOwnedOpen : Told :=
  ⟨.change (.pull ⟨7, none, some (ownPull [] [])⟩), .owned, true⟩

def anOwnMerge : Told := ⟨.closed merged7, .owned, true⟩

def anOwnGone : Told := ⟨.gone 7 .own, .owned, true⟩

def anOutsideClose : Told := ⟨.closed outsideClose, .outside, true⟩

def anOwnedOpen2 : Told := ⟨.change (.pull ⟨8, none, some (ownPull [] [])⟩), .owned, true⟩

def anOutsideOpen2 : Told := ⟨.change (.pull ⟨10, none, some (outsidePullFacts [])⟩), .outside, true⟩

def anUnmergedOwnClose : Told := ⟨.closed ⟨7, .own, false, ⟨tNow⟩⟩, .owned, true⟩

def aRidingOutsideCheck : Told := { anOutsideCheck with wakes := false }

def aQuietOwnerComment : Told := { anOwnerComment with wakes := false }

def aGap : Told := Note.told .gap true

theorem theCutFillsHeadsThenOwnedThenOutside :
    let ts := [anOutsideOpen, anOwnedOpen, aRedCheck, anOutsideCheck]
    (cut 0 ts).shown = [] ∧ (cut 0 ts).more = 4 ∧
      cut 2 ts = ⟨[aRedCheck, anOutsideCheck], 2⟩ ∧
      cut 3 ts = ⟨[aRedCheck, anOutsideCheck, anOwnedOpen], 1⟩ ∧
      cut 4 ts = ⟨[aRedCheck, anOutsideCheck, anOwnedOpen, anOutsideOpen], 0⟩ := by
  decide +kernel

theorem neverCutLinesComeFirstInReportOrderThenTheRanked :
    let ts := [anOutsideOpen, anOwnerComment, aRedCheck, aGap, anOwnMerge]
    cut 5 ts = ⟨[anOwnerComment, aGap, anOwnMerge, aRedCheck, anOutsideOpen], 0⟩ ∧
      cut 1 ts = ⟨[anOwnerComment, aGap, anOwnMerge, aRedCheck], 1⟩ := by
  decide +kernel

def anAlarm : Told := ⟨.change (.health ⟨.queued 41, none, some ⟨⟨tNow⟩⟩⟩), .owned, true⟩

def anUnreadableClose : Told := ⟨.refused stillRefused, .owned, true⟩

theorem anAlarmRanksWithItsTierNotWithTheChecks :
    cut 1 [anAlarm, aRedCheck] = ⟨[aRedCheck], 1⟩ ∧
      cut 1 [anOutsideOpen, anAlarm] = ⟨[anAlarm], 1⟩ := by
  decide +kernel

theorem anUnreadableCloseIsCutLikeAnyOwnedLine :
    cut 0 [anUnreadableClose, anOwnMerge] = ⟨[anOwnMerge], 1⟩ := by
  decide +kernel

theorem aCheckOnOwnedOrOutsideRanksFirstByKindNotByTier :
    cut 1 [anOwnedOpen, anOutsideCheck] = ⟨[anOutsideCheck], 1⟩ := by
  decide +kernel

theorem wordsNotesAndOwnedEndsSurviveACutOfZero :
    let ts := [aRedCheck, anOwnMerge, anOutsideOpen, anOwnerComment, aGap, anOwnGone, anOutsideClose]
    cut 0 ts = ⟨[anOwnMerge, anOwnerComment, aGap, anOwnGone], 3⟩ := by
  decide +kernel

theorem anOutsideCloseIsCutLikeAnyOutsideLine :
    cut 0 [anOutsideClose, anOwnMerge] = ⟨[anOwnMerge], 1⟩ := by decide +kernel

theorem aRankKeepsReportOrderInsideEachRank :
    cut 1 [anOutsideOpen, anOutsideOpen2] = ⟨[anOutsideOpen], 1⟩ ∧
      cut 1 [anOwnedOpen, anOwnedOpen2] = ⟨[anOwnedOpen], 1⟩ ∧
      cut 1 [anOutsideCheck, aRedCheck] = ⟨[anOutsideCheck], 1⟩ ∧
      cut 1 [aRedCheck, anOutsideCheck] = ⟨[aRedCheck], 1⟩ := by
  decide +kernel

theorem aRidingCheckIsStillAHeadAndAQuietWordIsStillWords :
    cut 1 [anOwnedOpen, aRidingOutsideCheck] = ⟨[aRidingOutsideCheck], 1⟩ ∧
      cut 0 [aQuietOwnerComment] = ⟨[aQuietOwnerComment], 0⟩ := by
  decide +kernel

theorem everyOwnedEndSurvivesACutOfZero :
    cut 0 [anUnmergedOwnClose, ⟨.gone 7 .outside, .owned, true⟩, anOutsideOpen] =
      ⟨[anUnmergedOwnClose, ⟨.gone 7 .outside, .owned, true⟩], 1⟩ := by
  decide +kernel

theorem aFullBatchOfOutsideLinesStillShowsTheWords :
    let many := (List.range 40).map fun _ => anOutsideOpen
    let batch := cut batchCap (many ++ [anOwnerComment])
    batch.shown.length = 31 ∧ batch.more = 10 ∧ anOwnerComment ∈ batch.shown := by
  decide +kernel

theorem finishCutsTheReportAndOffersTheState :
    finish root {} noRecords batchCap fresh1 sRed = (⟨[⟨red7, .owned, true⟩], 0⟩, offered1) ∧
      (finish root {} noRecords 0 fresh1 sRed).1 = ⟨[], 1⟩ ∧
      (finish root {} noRecords 0 fresh1 sRed).2 = offered1 := by
  decide +kernel

theorem finishCarriesTheRedeliveryOfAnUntakenOffer :
    let done := finish root {} noRecords batchCap offered1 sRed
    shown done.1.shown = [(.note (.redelivering 500001 0), true), (red7, true)] ∧
      done.1.more = 0 ∧ done.2.offers = 500002 := by
  decide +kernel

theorem finishReadsTheTopicTheStateWasUnder :
    let sub : Subscription := { topic := wordsOnly }
    let done := finish root sub noRecords batchCap fresh1 sRed
    done.1 = ⟨[⟨.note (.newTopic {} wordsOnly 1), .owned, true⟩], 0⟩ ∧
      done.2.pending = .offered 500001 sRed.mark 0 sub ∧ (done.2.ack (some 500001)).under = sub := by
  decide +kernel

theorem theOfferIsTheSameUnderAnyFlags :
    ((finish root { topic := wordsOnly } noRecords batchCap fresh1 sRed).2.ack (some 500001)).acked =
      ((finish root {} noRecords batchCap fresh1 sRed).2.ack (some 500001)).acked := by
  decide +kernel

end Fixture

end MitosGate.Watch
