module

public import MitosGate.Watch.Wake
import all MitosGate.Watch.Wake

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

structure Mark where
  gen : String
  view : View
  feed : FeedMark
  toldDown : Bool
  deriving DecidableEq

def Mark.poll (m : Mark) : Nat :=
  match m.feed with
  | .after p => p
  | .since _ => 0

def Mark.fresh (gen : String) (since : Epoch) : Mark := ⟨gen, {}, .since since, false⟩

def Mark.fits (m : Mark) (s : Shared) : Bool := m.gen == s.gen && decide (m.poll ≤ s.polls)

def Mark.base (m : Mark) (s : Shared) : Mark :=
  if m.fits s then m else Mark.fresh s.gen s.feed.floor

inductive Pending
  | nothing
  | offered (number : Nat) (mark : Mark) (repeats : Nat) (sub : Subscription)
  deriving DecidableEq

structure ConsumerState where
  acked : Mark
  under : Subscription
  pending : Pending
  offers : Nat
  deriving DecidableEq

def ConsumerState.fresh (acked : Mark) (sub : Subscription) (base : Nat) : ConsumerState :=
  ⟨acked, sub, .nothing, base⟩

def ConsumerState.last (c : ConsumerState) : Subscription :=
  match c.pending with
  | .offered _ _ _ t => t
  | .nothing => c.under

def ConsumerState.ack (c : ConsumerState) (seen : Option Nat) : ConsumerState :=
  match c.pending, seen with
  | .offered n m _ t, some k =>
    if n = k then { c with acked := m, under := t, pending := .nothing } else c
  | _, _ => c

def downAfter : Nat := 5

def Shared.mark (s : Shared) : Mark :=
  ⟨s.gen, s.view, .after s.polls, decide (downAfter ≤ s.failStreak)⟩

def Pending.repeats : Pending → Nat
  | .offered _ _ r _ => r + 1
  | .nothing => 0

def ConsumerState.offer (c : ConsumerState) (s : Shared) (sub : Subscription) : ConsumerState :=
  { c with pending := .offered (c.offers + 1) s.mark c.pending.repeats sub, offers := c.offers + 1 }

inductive Note
  | reset
  | gap
  | down (polls : Nat) (since : PollerTime) (why : Excerpt)
  | up
  | redelivering (number : Nat) (repeats : Nat)
  | newTopic (was now : Topic) (hidden : Nat)
  deriving DecidableEq

inductive ToldItem
  | change (c : Change)
  | post (p : Post)
  | closed (c : ClosedPull)
  | gone (pr : Pr) (author : Author)
  | refused (x : Refused)
  | note (n : Note)
  deriving DecidableEq

structure Told where
  item : ToldItem
  tier : Tier
  wakes : Bool
  deriving DecidableEq

def Told.isNote (t : Told) : Bool := match t.item with
  | .note _ => true
  | _ => false

def Note.told (n : Note) (wakes : Bool) : Told := ⟨.note n, .owned, wakes⟩

structure Records where
  posts : List PostRecord
  writes : List WriteRecord
  deriving DecidableEq

def newClose (s : Shared) (acked : Mark) (cl : ClosedPull) : Prop :=
  ∃ e ∈ s.feed.newFor acked.feed, e.fact = .closed cl

inductive Subject
  | caller
  | kinds (ks : List Kind)
  deriving DecidableEq, Repr

def ToldItem.subject (app : String) : ToldItem → Subject
  | .note _ => .caller
  | .post p => .kinds [p.kind app]
  | .change ch => .kinds ch.kinds
  | .closed cl => .kinds [cl.author.kind]
  | .gone _ a => .kinds [a.kind]
  | .refused x => .kinds [x.lineKind]

def Scope.coversItem (sc : Scope) : ToldItem → Bool
  | .note _ => true
  | .post p => sc.covers p.thread
  | .change ch => sc.coversChange ch
  | .closed cl => sc.covers cl.number
  | .gone pr _ => sc.covers pr
  | .refused x => x.thread.all sc.covers

def Subscription.tells (sub : Subscription) (app : String) (i : ToldItem) : Bool :=
  match i.subject app with
  | .caller => true
  | .kinds ks => ks.any sub.topic.hears.has && sub.topic.on.coversItem i

def Subscription.holds (sub : Subscription) (app : String) (i : ToldItem) : Bool :=
  match i.subject app with
  | .caller => false
  | .kinds ks => ks.all fun k => !sub.topic.hears.has k || sub.rides.has k

def Subscription.lens (sub : Subscription) (app : String) (ts : List Told) : List Told :=
  (ts.filter fun t => sub.tells app t.item).map fun t =>
    { t with wakes := t.wakes && !sub.holds app t.item }

def hiddenBy (app : String) (was now : Topic) (fs : List Told) : Nat :=
  (fs.filter fun t => ({ topic := was } : Subscription).tells app t.item &&
    !({ topic := now } : Subscription).tells app t.item).length

def Author.tier : Author → Tier
  | .own => .owned
  | .outside => .outside

def Change.tier : Change → Tier
  | .pull ⟨_, b, a⟩ => ((a.or b).map (·.author.tier)).getD .owned
  | .head _ | .health _ => .owned

def Entry.closed? (e : Entry) : Option ClosedPull :=
  match e.fact with
  | .closed c => some c
  | _ => none

def Entry.told (posts : List PostRecord) (ws : List Write) (e : Entry) : Option Told :=
  match e.fact with
  | .post p => if quiet posts p then none else some ⟨.post p, .words, true⟩
  | .closed c => if explainsClose ws c then none else some ⟨.closed c, c.author.tier, true⟩
  | .refused x _ => some ⟨.refused x, .words, true⟩

def Change.told (ws : List Write) (closes : List ClosedPull) (ch : Change) : Option Told :=
  match ch with
  | .pull ⟨p, some b, none⟩ =>
    if closes.any (·.number == p) then none else some ⟨.gone p b.author, b.author.tier, true⟩
  | .pull ⟨_, _, some _⟩ | .pull ⟨_, none, none⟩ | .head _ | .health _ =>
    if ch.wakes && !explains ws ch then some ⟨.change ch, ch.tier, true⟩ else none

def facts (rec : Records) (acked : Mark) (s : Shared) : List Told :=
  let m := acked.base s
  let ws := liveWrites s.gen m.poll rec.writes
  let fresh := s.feed.newFor m.feed
  (View.diff m.view s.view).filterMap (Change.told ws (fresh.filterMap Entry.closed?)) ++
    fresh.filterMap (Entry.told rec.posts ws)

def notes (was now : Topic) (hidden : Nat) (acked : Mark) (pending : Pending) (s : Shared) :
    List Told :=
  let m := acked.base s
  (if acked.fits s then [] else [Note.told .reset true]) ++
    (if s.feed.gap m.feed then [Note.told .gap true] else []) ++
    (if !m.toldDown && decide (downAfter ≤ s.failStreak) then
      [Note.told (.down s.failStreak s.lastOk s.lastError) true] else []) ++
    (if m.toldDown && decide (s.failStreak < downAfter) then [Note.told .up true] else []) ++
    (match pending with
      | .offered n _ r _ => [Note.told (.redelivering n r) (r == 0)]
      | .nothing => []) ++
    (if was = now then [] else [Note.told (.newTopic was now hidden) true])

def report (c : Consumer) (sub : Subscription) (rec : Records) (was : Topic) (acked : Mark)
    (pending : Pending) (s : Shared) : List Told :=
  let fs := facts rec acked s
  notes was sub.topic (hiddenBy c.app was sub.topic fs) acked pending s ++ sub.lens c.app fs

def Pending.wakeFrom (was : Topic) (acked : Mark) : Pending → Topic × Mark × Pending
  | .offered _ m (_ + 1) t => (t.topic, m, .nothing)
  | p => (was, acked, p)

def waking (c : Consumer) (sub : Subscription) (rec : Records) (was : Topic) (acked : Mark)
    (pending : Pending) (s : Shared) : Bool :=
  match pending.wakeFrom was acked with
  | (w, m, p) => (report c sub rec w m p s).any (·.wakes)

def Told.skipsWindow (t : Told) : Bool :=
  t.wakes && match t.item with
    | .post p => match p.speaker with
      | .app _ => false
      | _ => true
    | .refused x => match x.kind with
      | .post _ => true
      | .close | .openPull => false
    | _ => false

def AckOnlyTakesTheOffer : Prop :=
  ∀ (c : ConsumerState) seen, (c.ack seen).acked = c.acked ∨
    ∃ n m r t, c.pending = .offered n m r t ∧ (c.ack seen).acked = m

def AckNeedsTheNumber : Prop :=
  ∀ (c : ConsumerState) n m r t, c.pending = .offered n m r t →
    (c.ack none) = c ∧ ∀ k, k ≠ n → c.ack (some k) = c

def AnUntakenOfferIsReplayed : Prop :=
  ∀ was now hidden acked n m t (s : Shared),
    ∃ u ∈ notes was now hidden acked (.offered n m 0 t) s, u.item = .note (.redelivering n 0) ∧
      u.wakes = true

def Shared.noNewsSince (m : Mark) (s : Shared) : Prop :=
  m.fits s = true ∧ m.view.Equiv s.view ∧
    (∃ p, m.feed = .after p ∧ ∀ e ∈ s.feed.entries, e.poll ≤ p) ∧
    s.feed.gap m.feed = false ∧ m.toldDown = decide (downAfter ≤ s.failStreak)

def NoNewsStaysQuiet : Prop :=
  ∀ c sub rec (s : Shared) (m : Mark), s.noNewsSince m →
    report c sub rec sub.topic m .nothing s = []

def AnAckedOfferHasNothingNew : Prop :=
  ∀ c sub rec (s : Shared), s.Inv → report c sub rec sub.topic s.mark .nothing s = []

def IgnoredTrailerReplaysOnce : Prop :=
  ∀ c (sub t : Subscription) rec was acked n m r (s : Shared), 1 ≤ r → t.topic = sub.topic →
    s.noNewsSince m → waking c sub rec was acked (.offered n m r t) s = false

def TypedWordsAreTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (p : Post), acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .post p → p.speaker = .typed →
    ∃ t ∈ facts rec acked s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true

def ANonQuietPostIsTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (p : Post), acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .post p → quiet rec.posts p = false →
    ∃ t ∈ facts rec acked s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true

def EveryNotableChangeIsTold : Prop :=
  ∀ rec acked (s : Shared) (ch : Change), acked.fits s = true →
    ch ∈ View.diff acked.view s.view → ch.wakes = true →
    explains (liveWrites s.gen acked.poll rec.writes) ch = false →
    (∀ cl, ch.leaves = some cl.number → newClose s acked cl →
      explainsClose (liveWrites s.gen acked.poll rec.writes) cl = false) →
    ∃ t ∈ facts rec acked s, t.wakes = true ∧
      (t.item = .change ch ∨
        (∃ cl, t.item = .closed cl ∧ ch.leaves = some cl.number ∧ newClose s acked cl) ∨
        (∃ p a, t.item = .gone p a ∧ ch.leaves = some p ∧ [a.kind] = ch.kinds))

def ANewCloseIsToldUnlessItsWriterRecordedIt : Prop :=
  ∀ rec acked (s : Shared) (cl : ClosedPull), acked.fits s = true →
    newClose s acked cl → explainsClose (liveWrites s.gen acked.poll rec.writes) cl = false →
    ∃ t ∈ facts rec acked s, t.item = .closed cl ∧ t.wakes = true

def OneItemPerClose : Prop :=
  ∀ rec acked (s : Shared) (cl : ClosedPull),
    (∃ t ∈ facts rec acked s, t.item = .closed cl) →
    (∀ a, ∀ t ∈ facts rec acked s, t.item ≠ .gone cl.number a) ∧
    ∀ d : Delta Pr PullFacts, d.key = cl.number → d.after = none →
      ∀ t ∈ facts rec acked s, t.item ≠ .change (.pull d)

def ARefusedItemIsTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (x : Refused) seen, acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .refused x seen →
    ∃ t ∈ facts rec acked s, t.item = .refused x ∧ t.tier = .words ∧ t.wakes = true

def AFreshConsumerHearsFinishedChecks : Prop :=
  ∀ rec (s : Shared) since (p : Pr) (h : HeadFacts) n r,
    s.view.heads.get? p = some h → h.checks.get n = some (.done r) →
    ∃ t ∈ facts rec (Mark.fresh s.gen since) s, ∃ d, t.item = .change (.head d) ∧
      d.key = p ∧ t.wakes = true

def EveryFactWakes : Prop :=
  ∀ rec acked (s : Shared), ∀ t ∈ facts rec acked s, t.wakes = true ∧ t.isNote = false

def NotesAreNotes : Prop :=
  ∀ was now hidden acked pending (s : Shared), ∀ t ∈ notes was now hidden acked pending s,
    t.isNote = true

def GapIsNeverSilent : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.fits s = true →
    s.feed.gap acked.feed = true →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note .gap ∧ t.wakes = true

def ResetIsNeverSilent : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.fits s = false →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note .reset ∧ t.wakes = true

def AFailingGitHubIsTold : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.toldDown = false →
    downAfter ≤ s.failStreak →
    ∃ t ∈ notes was now hidden acked pending s, (∃ k e w, t.item = .note (.down k e w)) ∧
      t.wakes = true

def AChangedTopicIsTold : Prop :=
  ∀ (was now : Topic) hidden acked pending (s : Shared), was ≠ now →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note (.newTopic was now hidden) ∧
      t.wakes = true

def EveryNoteIsReported : Prop :=
  ∀ c (sub : Subscription) rec was acked pending (s : Shared),
    ∀ t ∈ notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked pending s,
      t ∈ report c sub rec was acked pending s

def TheLensOnlyDropsOrHolds : Prop :=
  ∀ (sub : Subscription) app ts, ∀ u ∈ sub.lens app ts,
    ∃ t ∈ ts, sub.tells app t.item = true ∧
      u = { t with wakes := t.wakes && !sub.holds app t.item }

def WhatIsToldPassesTheLens : Prop :=
  ∀ (sub : Subscription) app (ts : List Told), ∀ t ∈ ts, sub.tells app t.item = true →
    { t with wakes := t.wakes && !sub.holds app t.item } ∈ sub.lens app ts

def ASubscriberHearsOnlyItsTopics : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared),
    ∀ t ∈ report c sub rec was acked pending s, sub.tells c.app t.item = true

def TheCatchAllHearsEverything : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared),
    sub.topic.catchAll = true →
    ∀ t ∈ facts rec acked s, t.item.subject c.app ≠ .kinds [.peers] →
      ∃ u ∈ report c sub rec was acked pending s, u.item = t.item ∧ u.tier = t.tier ∧
        u.wakes = (t.wakes && !sub.holds c.app t.item)

def OwnerWordsWakeWhoeverHearsWords : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared) (e : Entry) (p : Post),
    acked.fits s = true → e ∈ s.feed.newFor acked.feed → e.fact = .post p →
    p.kind c.app = .words → quiet rec.posts p = false →
    sub.topic.hears.words = true → sub.topic.on.covers p.thread = true →
    ∃ t ∈ report c sub rec was acked pending s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true

theorem Mark.poll_eq (gen : String) (view : View) (toldDown : Bool) (p : Nat) (t : Epoch) :
    Mark.poll ⟨gen, view, .after p, toldDown⟩ = p ∧ Mark.poll ⟨gen, view, .since t, toldDown⟩ = 0 :=
  ⟨rfl, rfl⟩

theorem Mark.fits_iff (m : Mark) (s : Shared) :
    m.fits s = true ↔ m.gen = s.gen ∧ m.poll ≤ s.polls := by
  simp [Mark.fits]

theorem Mark.base_of_fits {m : Mark} {s : Shared} (h : m.fits s = true) : m.base s = m := by
  simp [Mark.base, h]

theorem Mark.base_of_not_fits {m : Mark} {s : Shared} (h : m.fits s = false) :
    m.base s = Mark.fresh s.gen s.feed.floor := by
  simp [Mark.base, h]

theorem Mark.fresh_fits (gen : String) (since : Epoch) (s : Shared) :
    (Mark.fresh gen since).fits s = true ↔ gen = s.gen := by
  simp [Mark.fits, Mark.fresh, Mark.poll]

theorem Entry.closed?_eq_some_iff (e : Entry) (c : ClosedPull) :
    e.closed? = some c ↔ e.fact = .closed c := by
  unfold Entry.closed?
  split <;> simp_all

theorem Entry.told_eq_some_iff (posts : List PostRecord) (ws : List Write) (e : Entry) (t : Told) :
    e.told posts ws = some t ↔
      (∃ p, e.fact = .post p ∧ quiet posts p = false ∧ t = ⟨.post p, .words, true⟩) ∨
      (∃ c, e.fact = .closed c ∧ explainsClose ws c = false ∧
        t = ⟨.closed c, c.author.tier, true⟩) ∨
      (∃ x seen, e.fact = .refused x seen ∧ t = ⟨.refused x, .words, true⟩) := by
  obtain ⟨f, n⟩ := e
  cases f with
  | post p => cases hq : quiet posts p <;> simp [Entry.told, hq, eq_comm (a := t)]
  | closed c => cases hc : explainsClose ws c <;> simp [Entry.told, hc, eq_comm (a := t)]
  | refused x seen => simp [Entry.told, eq_comm (a := t)]

theorem Change.told_of_stays {ws : List Write} {closes : List ClosedPull} {ch : Change}
    (h : ch.leaves = none) :
    ch.told ws closes =
      if ch.wakes && !explains ws ch then some ⟨.change ch, ch.tier, true⟩ else none := by
  rcases ch with ⟨p, _ | b, _ | a⟩ | d | d <;> simp_all [Change.told, Change.leaves]

theorem Change.told_eq_some_iff (ws : List Write) (closes : List ClosedPull) (ch : Change)
    (t : Told) : ch.told ws closes = some t ↔
      (∃ p b, ch = .pull ⟨p, some b, none⟩ ∧ (∀ c ∈ closes, c.number ≠ p) ∧
        t = ⟨.gone p b.author, b.author.tier, true⟩) ∨
      (ch.leaves = none ∧ ch.wakes = true ∧ explains ws ch = false ∧
        t = ⟨.change ch, ch.tier, true⟩) := by
  by_cases hl : ch.leaves = none
  · rw [Change.told_of_stays hl]
    have hn : ¬∃ p b, ch = .pull ⟨p, some b, none⟩ := by
      rintro ⟨p, b, rfl⟩
      simp [Change.leaves] at hl
    rw [or_iff_right (fun ⟨p, b, h, _⟩ => hn ⟨p, b, h⟩)]
    cases hw : ch.wakes <;> cases he : explains ws ch <;> simp [hl, eq_comm (a := t)]
  · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hl
    obtain ⟨b, rfl⟩ := (Change.leaves_eq_some_iff _ _).mp hp
    cases hc : closes.any (·.number == p) <;>
      simp_all [Change.told, Change.leaves, List.any_eq_true, eq_comm (a := t), and_assoc]
    obtain ⟨c, hc, rfl⟩ := hc
    exact fun h => absurd rfl (h c hc)

theorem mem_facts {rec : Records} {acked : Mark} {s : Shared} {t : Told} :
    t ∈ facts rec acked s ↔
      (∃ ch ∈ View.diff (acked.base s).view s.view,
        ch.told (liveWrites s.gen (acked.base s).poll rec.writes)
          ((s.feed.newFor (acked.base s).feed).filterMap Entry.closed?) = some t) ∨
      ∃ e ∈ s.feed.newFor (acked.base s).feed,
        e.told rec.posts (liveWrites s.gen (acked.base s).poll rec.writes) = some t := by
  simp only [facts, List.mem_append, List.mem_filterMap]

theorem Mark.base_toldDown (m : Mark) (s : Shared) :
    (m.base s).toldDown = (m.fits s && m.toldDown) := by
  unfold Mark.base
  cases h : m.fits s <;> simp [Mark.fresh]

theorem View.diff_eq_nil_of_equiv {v w : View} (h : v.Equiv w) : View.diff v w = [] := by
  have key : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β),
      m.Equiv n → KeyMap.diff m n = [] := by
    intro α β _ _ m n hmn
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨hb, ha, hne⟩ := diffNamesOnlyChanges m n d hd
    exact hne (hb.trans ((hmn d.key).trans ha.symm))
  obtain ⟨h1, h2, h3⟩ := h
  simp [View.diff, key _ _ h1, key _ _ h2, key _ _ h3]

theorem Told.isNote_iff (t : Told) : t.isNote = true ↔ ∃ n, t.item = .note n := by
  unfold Told.isNote
  split <;> simp_all

theorem mem_notes {was now : Topic} {hidden : Nat} {acked : Mark} {pending : Pending}
    {s : Shared} {t : Told} : t ∈ notes was now hidden acked pending s ↔
      (acked.fits s = false ∧ t = ⟨.note .reset, .owned, true⟩) ∨
      (s.feed.gap (acked.base s).feed = true ∧ t = ⟨.note .gap, .owned, true⟩) ∨
      ((acked.base s).toldDown = false ∧ downAfter ≤ s.failStreak ∧
        t = ⟨.note (.down s.failStreak s.lastOk s.lastError), .owned, true⟩) ∨
      ((acked.base s).toldDown = true ∧ s.failStreak < downAfter ∧ t = ⟨.note .up, .owned, true⟩) ∨
      (∃ n m r u, pending = .offered n m r u ∧ t = ⟨.note (.redelivering n r), .owned, r == 0⟩) ∨
      (was ≠ now ∧ t = ⟨.note (.newTopic was now hidden), .owned, true⟩) := by
  cases pending <;>
    simp [notes, Note.told, List.mem_ite_nil_left, List.mem_ite_nil_right, and_assoc]

theorem notes_nodup (was now : Topic) (hidden : Nat) (acked : Mark) (pending : Pending)
    (s : Shared) : (notes was now hidden acked pending s).Nodup := by
  simp only [notes]
  split <;> split <;> split <;> split <;> split <;> split <;> simp_all [Note.told]

theorem mem_lens {sub : Subscription} {app : String} {ts : List Told} {u : Told} :
    u ∈ sub.lens app ts ↔
      ∃ t ∈ ts, sub.tells app t.item = true ∧
        u = { t with wakes := t.wakes && !sub.holds app t.item } := by
  simp [Subscription.lens, and_assoc, eq_comm (a := u)]

theorem mem_report {c : Consumer} {sub : Subscription} {rec : Records} {was : Topic}
    {acked : Mark} {pending : Pending} {s : Shared} {u : Told} :
    u ∈ report c sub rec was acked pending s ↔
      u ∈ notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked pending s ∨
        ∃ t ∈ facts rec acked s, sub.tells c.app t.item = true ∧
          u = { t with wakes := t.wakes && !sub.holds c.app t.item } := by
  simp only [report, List.mem_append, mem_lens]

theorem aFactTheTopicTellsIsReported {c : Consumer} {sub : Subscription} {rec : Records}
    {was : Topic} {acked : Mark} {pending : Pending} {s : Shared} {t : Told}
    (ht : t ∈ facts rec acked s) (h : sub.tells c.app t.item = true) :
    { t with wakes := t.wakes && !sub.holds c.app t.item } ∈ report c sub rec was acked pending s :=
  mem_report.mpr (.inr ⟨t, ht, h, rfl⟩)

theorem ackOnlyTakesTheOffer : AckOnlyTakesTheOffer := by
  intro c seen
  rcases c with ⟨a, u, _ | ⟨n, m, r, t⟩, o⟩ <;> cases seen <;> simp [ConsumerState.ack]
  split <;> simp

theorem ackNeedsTheNumber : AckNeedsTheNumber := by
  intro c n m r t h
  refine ⟨by simp [ConsumerState.ack, h], fun k hk => ?_⟩
  simp [ConsumerState.ack, h, Ne.symm hk]

theorem anUntakenOfferIsReplayed : AnUntakenOfferIsReplayed := by
  intro was now hidden acked n m t s
  exact ⟨⟨.note (.redelivering n 0), .owned, true⟩,
    mem_notes.mpr (.inr (.inr (.inr (.inr (.inl ⟨n, m, 0, t, rfl, rfl⟩))))), rfl, rfl⟩

theorem noNewsStaysQuiet : NoNewsStaysQuiet := by
  rintro c sub rec s m ⟨hfit, heq, ⟨p, hp, hpoll⟩, hgap, hdown⟩
  have hb := Mark.base_of_fits hfit
  have hf : facts rec m s = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    rw [mem_facts, hb, View.diff_eq_nil_of_equiv heq] at ht
    simp only [List.not_mem_nil, false_and, exists_false, false_or] at ht
    obtain ⟨e, he, -⟩ := ht
    simp only [hp, Feed.newFor, List.mem_filter, decide_eq_true_eq] at he
    exact absurd (hpoll e he.1) (by omega)
  have hn : ∀ h, notes sub.topic sub.topic h m .nothing s = [] := by
    intro h
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    rw [mem_notes, hb, hgap, hfit, hdown] at ht
    by_cases hd : downAfter ≤ s.failStreak <;> simp_all
    omega
  simp only [report, hf, hn, Subscription.lens, List.filter_nil, List.map_nil, List.append_nil]

theorem anAckedOfferHasNothingNew : AnAckedOfferHasNothingNew := by
  rintro c sub rec s ⟨⟨hpoll, hpruned⟩, -, -⟩
  refine noNewsStaysQuiet c sub rec s s.mark ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨s.polls, rfl, hpoll⟩, ?_, rfl⟩
  · simp [Mark.fits, Shared.mark, Mark.poll]
  · simp [Shared.mark, Feed.gap]
    omega

theorem ignoredTrailerReplaysOnce : IgnoredTrailerReplaysOnce := by
  intro c sub t rec was acked n m r s hr ht hn
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [waking, Pending.wakeFrom, ht, noNewsStaysQuiet c sub rec s m hn, List.any_nil]

theorem aNonQuietPostIsTold : ANonQuietPostIsTold := by
  intro rec acked s e p hfit he hp hq
  refine ⟨⟨.post p, .words, true⟩, ?_, rfl, rfl, rfl⟩
  rw [mem_facts, Mark.base_of_fits hfit]
  exact .inr ⟨e, he, (Entry.told_eq_some_iff _ _ _ _).mpr (.inl ⟨p, hp, hq, rfl⟩)⟩

theorem typedWordsAreTold : TypedWordsAreTold := by
  intro rec acked s e p hfit he hp ht
  exact aNonQuietPostIsTold rec acked s e p hfit he hp (typedWordsAreNeverQuiet _ p ht)

theorem aRefusedItemIsTold : ARefusedItemIsTold := by
  intro rec acked s e x seen hfit he hx
  refine ⟨⟨.refused x, .words, true⟩, ?_, rfl, rfl, rfl⟩
  rw [mem_facts, Mark.base_of_fits hfit]
  exact .inr ⟨e, he, (Entry.told_eq_some_iff _ _ _ _).mpr (.inr (.inr ⟨x, seen, hx, rfl⟩))⟩

theorem aNewCloseIsToldUnlessItsWriterRecordedIt : ANewCloseIsToldUnlessItsWriterRecordedIt := by
  rintro rec acked s cl hfit ⟨e, he, hc⟩ hx
  refine ⟨⟨.closed cl, cl.author.tier, true⟩, ?_, rfl, rfl⟩
  rw [mem_facts, Mark.base_of_fits hfit]
  exact .inr ⟨e, he, (Entry.told_eq_some_iff _ _ _ _).mpr (.inr (.inl ⟨cl, hc, hx, rfl⟩))⟩

theorem everyNotableChangeIsTold : EveryNotableChangeIsTold := by
  intro rec acked s ch hfit hch hw hex hcl
  have hb := Mark.base_of_fits hfit
  cases hl : ch.leaves with
  | none =>
    refine ⟨⟨.change ch, ch.tier, true⟩, ?_, rfl, .inl rfl⟩
    rw [mem_facts, hb]
    exact .inl ⟨ch, hch, (Change.told_eq_some_iff _ _ _ _).mpr (.inr ⟨hl, hw, hex, rfl⟩)⟩
  | some p =>
    obtain ⟨b, rfl⟩ := (Change.leaves_eq_some_iff _ _).mp hl
    by_cases hc : ∃ e ∈ s.feed.newFor acked.feed, ∃ c, e.fact = .closed c ∧ c.number = p
    · obtain ⟨e, he, c, hec, rfl⟩ := hc
      have hn : newClose s acked c := ⟨e, he, hec⟩
      refine ⟨⟨.closed c, c.author.tier, true⟩, ?_, rfl, .inr (.inl ⟨c, rfl, hl, hn⟩)⟩
      rw [mem_facts, hb]
      exact .inr ⟨e, he, (Entry.told_eq_some_iff _ _ _ _).mpr
        (.inr (.inl ⟨c, hec, hcl c hl hn, rfl⟩))⟩
    · refine ⟨⟨.gone p b.author, b.author.tier, true⟩, ?_, rfl, .inr (.inr ⟨p, b.author, rfl,
        rfl, rfl⟩)⟩
      rw [mem_facts, hb]
      refine .inl ⟨_, hch, (Change.told_eq_some_iff _ _ _ _).mpr (.inl ⟨p, b, rfl, ?_, rfl⟩)⟩
      intro c hc' hcp
      obtain ⟨e, he, hec⟩ := List.mem_filterMap.mp hc'
      exact hc ⟨e, he, c, (Entry.closed?_eq_some_iff _ _).mp hec, hcp⟩

theorem oneItemPerClose : OneItemPerClose := by
  rintro rec acked s cl ⟨t, ht, hti⟩
  have hcl : ∃ e ∈ s.feed.newFor (acked.base s).feed, e.fact = .closed cl := by
    rcases mem_facts.mp ht with ⟨ch, -, hch⟩ | ⟨e, he, hte⟩
    · rcases (Change.told_eq_some_iff _ _ _ _).mp hch with ⟨p, b, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
        simp at hti
    · rcases (Entry.told_eq_some_iff _ _ _ _).mp hte with ⟨p, -, -, rfl⟩ | ⟨c, hc, -, rfl⟩ |
        ⟨x, seen, -, rfl⟩ <;> simp at hti
      exact ⟨e, he, hti ▸ hc⟩
  obtain ⟨e, he, hef⟩ := hcl
  refine ⟨fun a u hu hgone => ?_, fun d hk ha u hu hch => ?_⟩
  · rcases mem_facts.mp hu with ⟨ch, -, hch⟩ | ⟨e', -, hte⟩
    · rcases (Change.told_eq_some_iff _ _ _ _).mp hch with ⟨p, b, rfl, hno, rfl⟩ | ⟨-, -, -, rfl⟩
      · simp only [ToldItem.gone.injEq] at hgone
        obtain ⟨rfl, -⟩ := hgone
        exact hno cl (List.mem_filterMap.mpr ⟨e, he, (Entry.closed?_eq_some_iff _ _).mpr hef⟩) rfl
      · simp at hgone
    · rcases (Entry.told_eq_some_iff _ _ _ _).mp hte with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, rfl⟩ <;> simp at hgone
  · rcases mem_facts.mp hu with ⟨ch, -, hch'⟩ | ⟨e', -, hte⟩
    · rcases (Change.told_eq_some_iff _ _ _ _).mp hch' with ⟨p, b, rfl, -, rfl⟩ | ⟨hl, hw, -, rfl⟩
      · simp at hch
      · simp only [ToldItem.change.injEq] at hch
        subst hch
        obtain ⟨k, _ | b, af⟩ := d <;> simp only at ha <;> subst ha <;>
          simp [Change.leaves, Change.wakes] at hl hw
    · rcases (Entry.told_eq_some_iff _ _ _ _).mp hte with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, rfl⟩ <;> simp at hch

theorem aFreshConsumerHearsFinishedChecks : AFreshConsumerHearsFinishedChecks := by
  intro rec s since p h n r hh hn
  have hfit : (Mark.fresh s.gen since).fits s = true := (Mark.fresh_fits _ _ _).mpr rfl
  have hw : Change.wakes (.head ⟨p, none, some h⟩) = true :=
    finishedCheckWakes p none h n r hn (by simp)
  refine ⟨⟨.change (.head ⟨p, none, some h⟩), .owned, true⟩, ?_, ⟨p, none, some h⟩, rfl, rfl, rfl⟩
  rw [mem_facts, Mark.base_of_fits hfit]
  refine .inl ⟨.head ⟨p, none, some h⟩, ?_, (Change.told_eq_some_iff _ _ _ _).mpr
    (.inr ⟨rfl, hw, rfl, rfl⟩)⟩
  obtain ⟨d, hd, hk, hb, ha⟩ :=
    diffNamesEveryChange ([] : KeyMap Pr HeadFacts) s.view.heads p (by simp [KeyMap.get?_nil, hh])
  have hd' : d = ⟨p, none, some h⟩ := by
    obtain ⟨k, b, a⟩ := d
    simp only at hk hb ha
    subst hk
    rw [hb, ha, KeyMap.get?_nil, hh]
  subst hd'
  simp only [View.diff, Mark.fresh, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨_, hd, rfl⟩)

theorem everyFactWakes : EveryFactWakes := by
  intro rec acked s t ht
  rcases mem_facts.mp ht with ⟨ch, -, hch⟩ | ⟨e, -, hte⟩
  · rcases (Change.told_eq_some_iff _ _ _ _).mp hch with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact ⟨rfl, rfl⟩
  · rcases (Entry.told_eq_some_iff _ _ _ _).mp hte with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem notesAreNotes : NotesAreNotes := by
  intro was now hidden acked pending s t ht
  rcases mem_notes.mp ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨_, _, _, _, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem gapIsNeverSilent : GapIsNeverSilent := by
  intro was now hidden acked pending s hfit hgap
  refine ⟨Note.told .gap true, mem_notes.mpr (.inr (.inl ⟨?_, rfl⟩)), rfl, rfl⟩
  rwa [Mark.base_of_fits hfit]

theorem resetIsNeverSilent : ResetIsNeverSilent := by
  intro was now hidden acked pending s hfit
  exact ⟨Note.told .reset true, mem_notes.mpr (.inl ⟨hfit, rfl⟩), rfl, rfl⟩

theorem aFailingGitHubIsTold : AFailingGitHubIsTold := by
  intro was now hidden acked pending s hdown hs
  refine ⟨Note.told (.down s.failStreak s.lastOk s.lastError) true,
    mem_notes.mpr (.inr (.inr (.inl ⟨?_, hs, rfl⟩))), ⟨_, _, _, rfl⟩, rfl⟩
  simp [Mark.base_toldDown, hdown]

theorem aChangedTopicIsTold : AChangedTopicIsTold := by
  intro was now hidden acked pending s h
  exact ⟨Note.told (.newTopic was now hidden) true,
    mem_notes.mpr (.inr (.inr (.inr (.inr (.inr ⟨h, rfl⟩))))), rfl, rfl⟩

theorem everyNoteIsReported : EveryNoteIsReported := by
  intro c sub rec was acked pending s t ht
  exact mem_report.mpr (.inl ht)

theorem theLensOnlyDropsOrHolds : TheLensOnlyDropsOrHolds :=
  fun _ _ _ _ hu => mem_lens.mp hu

theorem whatIsToldPassesTheLens : WhatIsToldPassesTheLens :=
  fun _ _ _ t ht h => mem_lens.mpr ⟨t, ht, h, rfl⟩

theorem aSubscriberHearsOnlyItsTopics : ASubscriberHearsOnlyItsTopics := by
  intro c sub rec was acked pending s t ht
  rcases mem_report.mp ht with hn | ⟨f, -, hf, rfl⟩
  · obtain ⟨n, hn⟩ := (Told.isNote_iff t).mp (notesAreNotes _ _ _ _ _ _ t hn)
    simp [Subscription.tells, hn, ToldItem.subject]
  · exact hf

theorem Change.peers_not_mem_kinds (ch : Change) : .peers ∉ ch.kinds := by
  rcases ch with ⟨p, b, a⟩ | ⟨p, b, _ | a⟩ | d
  · rcases b with _ | ⟨au, _, _⟩ <;> rcases a with _ | ⟨au', _, _⟩ <;>
      (try cases au) <;> (try cases au') <;> simp [Change.kinds, Change.lineKinds?, Author.kind,
        LineKinds.items]
  · simp [Change.kinds, Change.lineKinds?]
  · rw [Change.kinds_head]
    split <;> split <;> simp
  · simp [Change.kinds, Change.lineKinds?, LineKinds.items]

theorem Change.kinds_ne_nil_of_wakes {ch : Change} (h : ch.wakes = true) : ch.kinds ≠ [] := by
  have hs := Change.lineKinds?_isSome_of_wakes h
  rw [Change.kinds_eq]
  cases hl : ch.lineKinds? with
  | none => simp [hl] at hs
  | some l => cases l <;> simp [LineKinds.items]

theorem Author.kind_ne_peers (a : Author) : a.kind ≠ .peers := by cases a <;> simp [Author.kind]

theorem Refused.lineKind_ne_peers (x : Refused) : x.lineKind ≠ .peers := by
  unfold Refused.lineKind
  split <;> simp

theorem facts_subject {rec : Records} {acked : Mark} {s : Shared} {t : Told}
    (ht : t ∈ facts rec acked s) (app : String) :
    ∃ ks, t.item.subject app = .kinds ks ∧ ks ≠ [] ∧ (ks = [.peers] ∨ .peers ∉ ks) := by
  rcases mem_facts.mp ht with ⟨ch, -, hch⟩ | ⟨e, -, hte⟩
  · rcases (Change.told_eq_some_iff _ _ _ _).mp hch with ⟨p, b, -, -, rfl⟩ | ⟨-, hw, -, rfl⟩
    · exact ⟨_, rfl, by simp, .inr (by simpa using (Author.kind_ne_peers b.author).symm)⟩
    · exact ⟨_, rfl, Change.kinds_ne_nil_of_wakes hw, .inr (Change.peers_not_mem_kinds ch)⟩
  · rcases (Entry.told_eq_some_iff _ _ _ _).mp hte with ⟨p, -, -, rfl⟩ | ⟨c, -, -, rfl⟩ |
      ⟨x, -, -, rfl⟩
    · refine ⟨_, rfl, by simp, ?_⟩
      by_cases hk : p.kind app = .peers
      · exact .inl (by simp [hk])
      · exact .inr (by simpa using Ne.symm hk)
    · exact ⟨_, rfl, by simp, .inr (by simpa using (Author.kind_ne_peers c.author).symm)⟩
    · exact ⟨_, rfl, by simp, .inr (by simpa using (Refused.lineKind_ne_peers x).symm)⟩

theorem Scope.coversItem_repo (i : ToldItem) : Scope.repo.coversItem i = true := by
  cases i <;> simp [Scope.coversItem, Scope.covers, Scope.coversChange]
  next x => cases x.thread <;> rfl

theorem theCatchAllHearsEverything : TheCatchAllHearsEverything := by
  intro c sub rec was acked pending s hc t ht hp
  obtain ⟨hon, hhears⟩ := (Topic.catchAll_iff _).mp hc
  obtain ⟨ks, hks, hne, hpk⟩ := facts_subject ht c.app
  have hpk : .peers ∉ ks := hpk.resolve_left fun e => hp (e ▸ hks)
  have htell : sub.tells c.app t.item = true := by
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil ks hne
    simp only [Subscription.tells, hks, hon, Scope.coversItem_repo, Bool.and_true,
      List.any_eq_true]
    exact ⟨k, hk, hhears k fun e => hpk (e ▸ hk)⟩
  exact ⟨_, aFactTheTopicTellsIsReported ht htell, rfl, rfl, rfl⟩

theorem ownerWordsWakeWhoeverHearsWords : OwnerWordsWakeWhoeverHearsWords := by
  intro c sub rec was acked pending s e p hfit he hp hk hq hw hc
  obtain ⟨t, ht, hti, htt, htw⟩ := aNonQuietPostIsTold rec acked s e p hfit he hp hq
  have htell : sub.tells c.app t.item = true := by
    simp [Subscription.tells, hti, ToldItem.subject, hk, Kinds.has, hw, Scope.coversItem, hc]
  have hhold : sub.holds c.app t.item = false := by
    simp [Subscription.holds, hti, ToldItem.subject, hk, Kinds.has, hw, Rides.has]
  exact ⟨_, aFactTheTopicTellsIsReported ht htell, hti, htt, by simp [htw, hhold]⟩

theorem Mark.fresh_eq (gen : String) (since : Epoch) :
    Mark.fresh gen since = ⟨gen, {}, .since since, false⟩ := rfl

theorem ConsumerState.fresh_eq (acked : Mark) (sub : Subscription) (base : Nat) :
    ConsumerState.fresh acked sub base = ⟨acked, sub, .nothing, base⟩ := rfl

theorem ConsumerState.last_eq (a : Mark) (u : Subscription) (o n : Nat) (m : Mark) (r : Nat)
    (t : Subscription) :
    (⟨a, u, .nothing, o⟩ : ConsumerState).last = u ∧
      (⟨a, u, .offered n m r t, o⟩ : ConsumerState).last = t := ⟨rfl, rfl⟩

theorem ConsumerState.ack_iff (c c' : ConsumerState) (seen : Option Nat) :
    c.ack seen = c' ↔
      (∃ n m r t, c.pending = .offered n m r t ∧ seen = some n ∧
        c' = { c with acked := m, under := t, pending := .nothing }) ∨
      ((∀ n m r t, c.pending = .offered n m r t → seen ≠ some n) ∧ c' = c) := by
  rcases c with ⟨a, u, _ | ⟨n, m, r, t⟩, o⟩
  · simp [ConsumerState.ack, eq_comm (a := c')]
  · cases seen with
    | none => simp [ConsumerState.ack, eq_comm (a := c')]
    | some k =>
      by_cases h : n = k
      · subst h
        constructor
        · intro e
          refine .inl ⟨n, m, r, t, rfl, rfl, ?_⟩
          rw [← e]
          simp [ConsumerState.ack]
        · rintro (⟨n', m', r', t', e, -, rfl⟩ | ⟨h', -⟩)
          · simp only [Pending.offered.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            simp [ConsumerState.ack]
          · exact absurd rfl (h' n m r t rfl)
      · constructor
        · intro e
          refine .inr ⟨fun n' m' r' t' e' hk => ?_, ?_⟩
          · simp only [Pending.offered.injEq] at e'
            obtain ⟨rfl, -, -, -⟩ := e'
            exact h (Option.some.inj hk).symm
          · simp only [ConsumerState.ack, h, ite_false] at e
            exact e.symm
        · rintro (⟨n', m', r', t', e, hk, rfl⟩ | ⟨-, rfl⟩)
          · simp only [Pending.offered.injEq] at e
            obtain ⟨rfl, -, -, -⟩ := e
            exact absurd (Option.some.inj hk).symm h
          · simp [ConsumerState.ack, h]

theorem Note.told_eq (n : Note) (wakes : Bool) : Note.told n wakes = ⟨.note n, .owned, wakes⟩ := rfl

theorem Shared.mark_eq (s : Shared) :
    s.mark = ⟨s.gen, s.view, .after s.polls, decide (downAfter ≤ s.failStreak)⟩ := rfl

theorem Pending.repeats_eq (n : Nat) (m : Mark) (r : Nat) (t : Subscription) :
    Pending.nothing.repeats = 0 ∧ (Pending.offered n m r t).repeats = r + 1 := ⟨rfl, rfl⟩

theorem ConsumerState.offer_eq (c : ConsumerState) (s : Shared) (sub : Subscription) :
    c.offer s sub =
      ⟨c.acked, c.under, .offered (c.offers + 1) s.mark c.pending.repeats sub, c.offers + 1⟩ := rfl

theorem ConsumerState.offer_marks (c : ConsumerState) (s : Shared) (sub : Subscription) :
    ∃ r, c.offer s sub =
      { c with pending := .offered (c.offers + 1) s.mark r sub, offers := c.offers + 1 } :=
  ⟨_, rfl⟩

theorem ConsumerState.repeat_offer (c : ConsumerState) (s : Shared) (sub : Subscription) (k : Nat)
    (h : c.pending = .nothing) : Nat.repeat (·.offer s sub) (k + 1) c =
      { c with pending := .offered (c.offers + k + 1) s.mark k sub,
               offers := c.offers + k + 1 } := by
  induction k with
  | zero => simp [Nat.repeat, ConsumerState.offer, h, Pending.repeats]
  | succ k ih =>
    rw [Nat.repeat, ih]
    simp only [ConsumerState.offer, Pending.repeats, ConsumerState.mk.injEq, Pending.offered.injEq]
    exact ⟨trivial, trivial, ⟨by omega, trivial, trivial, trivial⟩, by omega⟩

theorem ConsumerState.ack_of_nothing {c : ConsumerState} (h : c.pending = .nothing)
    (seen : Option Nat) : c.ack seen = c := by
  simp [ConsumerState.ack, h]

theorem ConsumerState.ack_offers (c : ConsumerState) (seen : Option Nat) :
    (c.ack seen).offers = c.offers := by
  unfold ConsumerState.ack
  split
  · split <;> rfl
  · rfl

theorem ToldItem.subject_eq (app : String) (n : Note) (p : Post) (ch : Change) (cl : ClosedPull)
    (pr : Pr) (a : Author) (x : Refused) :
    (ToldItem.note n).subject app = .caller ∧ (ToldItem.post p).subject app = .kinds [p.kind app] ∧
      (ToldItem.change ch).subject app = .kinds ch.kinds ∧
      (ToldItem.closed cl).subject app = .kinds [cl.author.kind] ∧
      (ToldItem.gone pr a).subject app = .kinds [a.kind] ∧
      (ToldItem.refused x).subject app = .kinds [x.lineKind] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Scope.coversItem_items (ns : List Pr) (n : Note) (p : Post) (ch : Change) (cl : ClosedPull)
    (pr : Pr) (a : Author) (x : Refused) :
    (Scope.items ns).coversItem (.note n) = true ∧
      ((Scope.items ns).coversItem (.post p) = true ↔ p.thread ∈ ns) ∧
      ((Scope.items ns).coversItem (.change ch) = true ↔ ∃ q, ch.pr? = some q ∧ q ∈ ns) ∧
      ((Scope.items ns).coversItem (.closed cl) = true ↔ cl.number ∈ ns) ∧
      ((Scope.items ns).coversItem (.gone pr a) = true ↔ pr ∈ ns) ∧
      ((Scope.items ns).coversItem (.refused x) = true ↔ ∀ q, x.thread = some q → q ∈ ns) := by
  refine ⟨rfl, by simp [Scope.coversItem, Scope.covers], ?_,
    by simp [Scope.coversItem, Scope.covers], by simp [Scope.coversItem, Scope.covers], ?_⟩
  · simp only [Scope.coversItem, Scope.coversChange_iff]
    simp
  · obtain ⟨k, id, th, why⟩ := x
    cases th <;> simp [Scope.coversItem, Scope.covers]

theorem Subscription.tells_iff (sub : Subscription) (app : String) (i : ToldItem) :
    sub.tells app i = true ↔ i.subject app = .caller ∨
      ∃ ks, i.subject app = .kinds ks ∧ (∃ k ∈ ks, sub.topic.hears.has k = true) ∧
        sub.topic.on.coversItem i = true := by
  unfold Subscription.tells
  split <;> simp_all [List.any_eq_true]

theorem Subscription.holds_iff (sub : Subscription) (app : String) (i : ToldItem) :
    sub.holds app i = true ↔ ∃ ks, i.subject app = .kinds ks ∧
      ∀ k ∈ ks, sub.topic.hears.has k = true → sub.rides.has k = true := by
  unfold Subscription.holds
  split <;> simp_all only [List.all_eq_true, reduceCtorEq, false_iff, Subject.kinds.injEq,
    exists_eq_left', Bool.or_eq_true, Bool.not_eq_true', not_exists, not_and]
  · intro ks h; exact absurd h (by simp_all)
  · exact forall₂_congr fun k _ => by cases sub.topic.hears.has k <;> simp

theorem Subscription.lens_eq (sub : Subscription) (app : String) (t : Told) (ts : List Told) :
    sub.lens app [] = [] ∧
      sub.lens app (t :: ts) = (if sub.tells app t.item then
        [{ t with wakes := t.wakes && !sub.holds app t.item }] else []) ++ sub.lens app ts := by
  refine ⟨rfl, ?_⟩
  simp only [Subscription.lens, List.filter_cons]
  split <;> simp

theorem hiddenBy_eq (app : String) (was now : Topic) (t : Told) (fs : List Told) :
    hiddenBy app was now [] = 0 ∧
      hiddenBy app was now (t :: fs) = (if ({ topic := was } : Subscription).tells app t.item &&
        !({ topic := now } : Subscription).tells app t.item then 1 else 0) +
        hiddenBy app was now fs := by
  refine ⟨rfl, ?_⟩
  simp only [hiddenBy, List.filter_cons]
  split <;> simp_all
  omega

theorem Author.tier_eq : Author.own.tier = .owned ∧ Author.outside.tier = .outside := ⟨rfl, rfl⟩

theorem Change.tier_eq (p : Pr) (b a : Option PullFacts) (d : Delta Pr HeadFacts)
    (h : Delta Health Began) :
    (Change.pull ⟨p, b, a⟩).tier = ((a.or b).map (·.author.tier)).getD .owned ∧
      (Change.head d).tier = .owned ∧ (Change.health h).tier = .owned := ⟨rfl, rfl, rfl⟩

theorem facts_eq (rec : Records) (acked : Mark) (s : Shared) :
    facts rec acked s =
      (View.diff (acked.base s).view s.view).filterMap
          (Change.told (liveWrites s.gen (acked.base s).poll rec.writes)
            ((s.feed.newFor (acked.base s).feed).filterMap Entry.closed?)) ++
        (s.feed.newFor (acked.base s).feed).filterMap
          (Entry.told rec.posts (liveWrites s.gen (acked.base s).poll rec.writes)) := rfl

theorem report_eq (c : Consumer) (sub : Subscription) (rec : Records) (was : Topic) (acked : Mark)
    (pending : Pending) (s : Shared) :
    report c sub rec was acked pending s =
      notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked pending s ++
        sub.lens c.app (facts rec acked s) := rfl

theorem Pending.wakeFrom_eq (was : Topic) (acked : Mark) (n : Nat) (m : Mark) (r : Nat)
    (t : Subscription) :
    Pending.nothing.wakeFrom was acked = (was, acked, .nothing) ∧
      (Pending.offered n m 0 t).wakeFrom was acked = (was, acked, .offered n m 0 t) ∧
      (Pending.offered n m (r + 1) t).wakeFrom was acked = (t.topic, m, .nothing) :=
  ⟨rfl, rfl, rfl⟩

theorem waking_eq (c : Consumer) (sub : Subscription) (rec : Records) (was : Topic) (acked : Mark)
    (n : Nat) (m : Mark) (r : Nat) (t : Subscription) (s : Shared) :
    waking c sub rec was acked (.offered n m 0 t) s = true ∧
      waking c sub rec was acked (.offered n m (r + 1) t) s =
        waking c sub rec t.topic m .nothing s := by
  refine ⟨?_, rfl⟩
  obtain ⟨u, hu, -, hw⟩ := anUntakenOfferIsReplayed was sub.topic
    (hiddenBy c.app was sub.topic (facts rec acked s)) acked n m t s
  exact List.any_eq_true.mpr ⟨u, everyNoteIsReported c sub rec was acked _ s u hu, hw⟩

theorem waking_nothing_iff (c : Consumer) (sub : Subscription) (rec : Records) (was : Topic)
    (acked : Mark) (s : Shared) : waking c sub rec was acked .nothing s = true ↔
      acked.fits s = false ∨ s.feed.gap (acked.base s).feed = true ∨
        ((acked.base s).toldDown = false ∧ downAfter ≤ s.failStreak) ∨
        ((acked.base s).toldDown = true ∧ s.failStreak < downAfter) ∨ was ≠ sub.topic ∨
        ∃ t ∈ facts rec acked s, sub.tells c.app t.item = true ∧
          sub.holds c.app t.item = false := by
  show (report c sub rec was acked .nothing s).any (·.wakes) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hw⟩
    rcases mem_report.mp hu with hn | ⟨t, ht, htell, rfl⟩
    · rcases mem_notes.mp hn with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨_, _, _, _, h, -⟩ |
        ⟨h, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨h, h'⟩))
      · exact .inr (.inr (.inr (.inl ⟨h, h'⟩)))
      · cases h
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact .inr (.inr (.inr (.inr (.inr ⟨t, ht, htell, hw.2⟩))))
  · have note : ∀ u ∈ notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked
        .nothing s, u.wakes = true → ∃ u ∈ report c sub rec was acked .nothing s, u.wakes = true :=
      fun u hu hw => ⟨u, mem_report.mpr (.inl hu), hw⟩
    rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | ⟨t, ht, htell, hh⟩)
    · exact note _ (mem_notes.mpr (.inl ⟨h, rfl⟩)) rfl
    · exact note _ (mem_notes.mpr (.inr (.inl ⟨h, rfl⟩))) rfl
    · exact note _ (mem_notes.mpr (.inr (.inr (.inl ⟨h, h', rfl⟩)))) rfl
    · exact note _ (mem_notes.mpr (.inr (.inr (.inr (.inl ⟨h, h', rfl⟩))))) rfl
    · exact note _ (mem_notes.mpr (.inr (.inr (.inr (.inr (.inr ⟨h, rfl⟩)))))) rfl
    · exact ⟨_, aFactTheTopicTellsIsReported ht htell,
        by simp [hh, (everyFactWakes rec acked s t ht).1]⟩

theorem Told.skipsWindow_iff (t : Told) : t.skipsWindow = true ↔ t.wakes = true ∧
    ((∃ p, t.item = .post p ∧ ∀ a, p.speaker ≠ .app a) ∨
      ∃ x pl, t.item = .refused x ∧ x.kind = .post pl) := by
  obtain ⟨i, tier, w⟩ := t
  cases w <;> simp only [Told.skipsWindow, Bool.false_and, Bool.true_and, Bool.false_eq_true,
    false_and, true_and]
  cases i with
  | post p => cases hs : p.speaker <;> simp [hs]
  | refused x => obtain ⟨k, _, _, _⟩ := x; cases k <;> simp
  | _ => simp

theorem aRefusedItemReachesWhoeverHearsItsKind {c : Consumer} {sub : Subscription} {rec : Records}
    {was : Topic} {acked : Mark} {pending : Pending} {s : Shared} {e : Entry} {x : Refused}
    {seen : Epoch} (hfit : acked.fits s = true) (he : e ∈ s.feed.newFor acked.feed)
    (hx : e.fact = .refused x seen) (hk : sub.topic.hears.has x.lineKind = true)
    (hc : x.thread.all sub.topic.on.covers = true) :
    ∃ t ∈ report c sub rec was acked pending s, t.item = .refused x ∧ t.tier = .words ∧
      t.wakes = !sub.rides.has x.lineKind := by
  obtain ⟨t, ht, hti, htt, htw⟩ := aRefusedItemIsTold rec acked s e x seen hfit he hx
  have htell : sub.tells c.app t.item = true := by
    simp [Subscription.tells, hti, ToldItem.subject, hk, Scope.coversItem, hc]
  refine ⟨_, aFactTheTopicTellsIsReported ht htell, hti, htt, ?_⟩
  simp [htw, Subscription.holds, hti, ToldItem.subject, hk]

namespace Fixture

def aRedCheck : Told :=
  ⟨.change (.head ⟨512, none, some ⟨"abc1234", { gate := some (.done "failure") }⟩⟩), .owned, true⟩

def aGreenCheck : Told :=
  ⟨.change (.head ⟨513, none, some ⟨"def5678", { gate := some (.done "success") }⟩⟩), .owned, true⟩

def ownerSays (id thread : Nat) : Post :=
  Post.of { ownerSaid id 1795425128 with id, thread }

def anOwnerComment : Told := ⟨.post (ownerSays 41 512), .words, true⟩

theorem aFailuresAgentHearsOnlyTheRedCheck :
    let failures : Subscription := { topic := { hears := { failed := true, alarms := true } } }
    failures.lens "claude" [aRedCheck, aGreenCheck, anOwnerComment] = [aRedCheck] ∧
      failures.lens "claude" [aRedCheck, aGreenCheck, aRedCheck] = [aRedCheck, aRedCheck] := by
  decide +kernel

theorem aRidingFailureIsToldAndDoesNotWake :
    (({ rides := { failed := true, outside := true, alarms := true } } : Subscription).lens
        "claude" [aRedCheck, aGreenCheck, anOwnerComment]).map (·.wakes) = [false, true, true] := by
  decide +kernel

theorem anotherItemIsDropped :
    ({ topic := { on := .items [571] } } : Subscription).lens "claude"
      [aRedCheck, aGreenCheck, anOwnerComment] = [] := by decide +kernel

def aGreenGateBesideARedCheck : Told :=
  ⟨.change (.head ⟨514, none, some ⟨"0a1b2c3",
    { gate := some (.done "success"), scorecard := some (.done "failure") }⟩⟩), .owned, true⟩

theorem aGreenGateBesideARedCheckWakesTheRidingRoot :
    (({ rides := { failed := true, outside := true, alarms := true } } : Subscription).lens
        "claude" [aGreenGateBesideARedCheck]).map (·.wakes) = [true] ∧
      (({ topic := { hears := { passed := true } } } : Subscription).lens "claude"
        [aGreenGateBesideARedCheck]).map (·.wakes) = [true] ∧
      aGreenGateBesideARedCheck.item.subject "claude" = .kinds [.passed, .failed] := by
  decide +kernel

theorem aNarrowedRootCountsWhatItHides :
    let words : Topic := { hears := { words := true } }
    hiddenBy "claude" {} words [aRedCheck, aGreenCheck, anOwnerComment] = 2 ∧
      hiddenBy "claude" {} words [⟨.post aClaudeAppPost, .words, true⟩] = 0 ∧
      hiddenBy "codex" {} words [⟨.post aClaudeAppPost, .words, true⟩] = 1 ∧
      hiddenBy "claude" {} words [⟨.change (.pull ⟨9, none, some (outsidePullFacts [])⟩), .outside,
        true⟩] = 1 ∧
      hiddenBy "claude" {} { on := .items [7] } [aRedCheck] = 1 ∧
      hiddenBy "claude" {} words [{ aRedCheck with wakes := false }] = 1 := by
  decide +kernel

def root : Consumer := ⟨"claude", "root"⟩

def codex : Consumer := ⟨"chatgpt-codex-connector", "pr-571"⟩

def noRecords : Records := ⟨[], []⟩

def view7 (c : Checks) : View :=
  { pulls := [(7, ownPull [] [])], heads := [(7, ⟨shaA.text, c⟩)] }

def sAt (polls : Nat) (view : View) (entries : List Entry) : Shared :=
  { s0 with polls, view, feed := { entries, cursor := some ⟨tNow⟩ } }

def redGate : Checks := { gate := some (.done "failure") }

def pendingGate : Checks := { gate := some .pending }

def red7 : ToldItem := .change (.head ⟨7, some ⟨shaA.text, pendingGate⟩, some ⟨shaA.text, redGate⟩⟩)

def shown (ts : List Told) : List (ToldItem × Bool) := ts.map fun t => (t.item, t.wakes)

def offered1 : ConsumerState :=
  (ConsumerState.fresh (sAt 1 (view7 pendingGate) []).mark {} 500000).offer
    (sAt 2 (view7 redGate) []) {}

theorem aMissingSeenReplaysOnce :
    let s2 := sAt 2 (view7 redGate) []
    let c2 := (offered1.ack none).offer s2 {}
    offered1.ack none = offered1 ∧ offered1.pending = .offered 500001 s2.mark 0 {} ∧
      shown (report root {} noRecords {} offered1.acked offered1.pending s2) =
        [(.note (.redelivering 500001 0), true), (red7, true)] ∧
      waking root {} noRecords {} offered1.acked offered1.pending s2 = true ∧
      c2.pending = .offered 500002 s2.mark 1 {} ∧
      shown (report root {} noRecords {} c2.acked c2.pending s2) =
        [(.note (.redelivering 500002 1), false), (red7, true)] ∧
      waking root {} noRecords {} c2.acked c2.pending s2 = false := by
  decide +kernel

theorem aStaleSeenIsIgnored :
    let s2 := sAt 2 (view7 redGate) []
    let taken := offered1.ack (some 500001)
    offered1.ack (some 500000) = offered1 ∧ offered1.ack (some 500002) = offered1 ∧
      taken = { offered1 with acked := s2.mark, pending := .nothing } ∧
      ({ offered1 with offers := 500005 }.ack (some 500001)).offers = 500005 ∧
      report root {} noRecords taken.under.topic taken.acked taken.pending s2 = [] ∧
      waking root {} noRecords taken.under.topic taken.acked taken.pending s2 = false ∧
      taken.ack none = taken ∧ taken.ack (some 500001) = taken ∧ taken.ack (some 600000) = taken ∧
      offered1.ack (some 0) = offered1 ∧
      ((taken.ack none).offer s2 {}).pending = .offered 500002 s2.mark 0 {} ∧
      ({ offered1 with pending := .offered 0 s2.mark 0 {} }.ack (some 0)).pending = .nothing := by
  decide +kernel

theorem aGapSaysSo :
    let s : Shared :=
      { (sAt 5 (view7 redGate) []) with feed := { cursor := some ⟨tNow⟩, prunedPoll := 3 } }
    report root {} noRecords {} { s.mark with feed := .after 2 } .nothing s =
        [⟨.note .gap, .owned, true⟩] ∧
      (notes {} {} 0 { s.mark with gen := "g0", feed := .after 2 } .nothing s).map (·.item) =
        [.note .reset] ∧
      report root {} noRecords {} { s.mark with feed := .after 3 } .nothing s = [] := by
  decide +kernel

theorem aSinceMarkHearsAGapOnlyPastTheWindow :
    let s := sAt 5 {} []
    notes {} {} 0 (Mark.fresh "g1" ⟨tNow - 86400⟩) .nothing s = [] ∧
      shown (notes {} {} 0 (Mark.fresh "g1" ⟨tNow - 86401⟩) .nothing s) = [(.note .gap, true)] ∧
      notes {} {} 0 (Mark.fresh "g1" ⟨0⟩) .nothing { s with feed := {} } = [] := by
  decide +kernel

theorem aMarkAheadOfTheStateResets :
    let s := sAt 2 (view7 redGate) []
    let base := shown (facts noRecords (Mark.fresh "g1" s.feed.floor) s)
    base = [(.change (.pull ⟨7, none, some (ownPull [] [])⟩), true),
        (.change (.head ⟨7, none, some ⟨shaA.text, redGate⟩⟩), true)] ∧
      shown (report root {} noRecords {} { s.mark with feed := .after 3 } .nothing s) =
        (.note .reset, true) :: base ∧
      shown (report root {} noRecords {} { s.mark with gen := "g0" } .nothing s) =
        (.note .reset, true) :: base ∧
      { s.mark with gen := "g0" }.base s = Mark.fresh "g1" s.feed.floor ∧
      (notes {} {} 0 { (sAt 0 {} []).mark with gen := "g0" } .nothing (sAt 0 {} [])).map
        (·.item) = [.note .reset] ∧
      shown (report root {} noRecords {} { s.mark with feed := .after 3 } .nothing
          { s with feed := { s.feed with entries := [⟨.post (ownerSays 41 512), 2⟩] } }) =
        (.note .reset, true) :: base ++ [(.post (ownerSays 41 512), true)] := by
  decide +kernel

def prOwner7 : Subscription := { topic := { on := .items [7] } }

def view78 : View :=
  { pulls := [(7, ownPull [] []), (8, outsidePullFacts [])],
    heads := [(7, ⟨shaA.text, greenGate⟩), (8, ⟨shaB.text, greenGate⟩)] }

theorem aFreshPrOwnerHearsItsGreenGate :
    let s := sAt 3 view78 []
    (facts noRecords (Mark.fresh "g1" s.feed.floor) s).map (·.tier) =
        [.owned, .outside, .owned, .owned] ∧
    shown (report ⟨"claude", "pr-7"⟩ prOwner7 noRecords prOwner7.topic
        (Mark.fresh "g1" s.feed.floor) .nothing s) =
      [(.change (.pull ⟨7, none, some (ownPull [] [])⟩), true),
        (.change (.head ⟨7, none, some ⟨shaA.text, greenGate⟩⟩), true)] := by
  decide +kernel

def merged7 : ClosedPull := ⟨7, .own, true, ⟨tNow - 60⟩⟩

theorem ownMergeReadInOnePollIsQuiet :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 := sAt 2 {} [⟨.closed merged7, 2⟩]
    report root {} ⟨[], [rootWrote 1 0 (.merge 7)]⟩ {} s1.mark .nothing s2 = [] ∧
      report codex {} ⟨[], [rootWrote 1 0 (.merge 7)]⟩ {} s1.mark .nothing s2 = [] ∧
      shown (report root {} noRecords {} s1.mark .nothing s2) = [(.closed merged7, true)] ∧
      shown (report root {} ⟨[], [rootWrote 1 0 (.close 7)]⟩ {} s1.mark .nothing s2) =
        [(.closed merged7, true)] ∧
      (⟨.closed merged7, 2⟩ : Entry).closed? = some merged7 := by
  decide +kernel

theorem aRecordedAssignIsQuietInTheReport :
    let s3 := sAt 3 (view7 pendingGate) []
    let s4 := sAt 4 { view7 pendingGate with pulls := [(7, ownPull [] ["kitimark"])] } []
    let told := [(ToldItem.change (pullChange 7 (ownPull [] []) (ownPull [] ["kitimark"])), true)]
    report root {} ⟨[], [rootWrote 3 0 (.assign 7 "kitimark")]⟩ {} s3.mark .nothing s4 = [] ∧
      report codex {} ⟨[], [rootWrote 2 0 (.assign 7 "kitimark")]⟩ {} s3.mark .nothing s4 = [] ∧
      shown (report root {} noRecords {} s3.mark .nothing s4) = told ∧
      shown (report root {} ⟨[], [rootWrote 1 0 (.assign 7 "kitimark")]⟩ {} s3.mark .nothing s4) =
        told ∧
      shown (report root {} ⟨[], [⟨"g0", 3, 0, .assign 7 "kitimark"⟩]⟩ {} s3.mark .nothing s4) =
        told := by
  decide +kernel

def wordsOnly : Topic := { hears := { words := true } }

theorem aWiderTopicIsToldOnce :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 := sAt 2 (view7 redGate) []
    let narrow : Subscription := { topic := wordsOnly }
    let c1 := (ConsumerState.fresh s1.mark narrow 0).offer s2 narrow
    let c2 := c1.ack (some 1)
    let c3 := (c2.offer s2 {}).ack (some 2)
    (ConsumerState.fresh s1.mark narrow 0).last = narrow ∧ c1.last = narrow ∧ c2.under = narrow ∧
      c2.last = narrow ∧ (c2.offer s2 {}).last = {} ∧
      shown (report root {} noRecords c2.under.topic c2.acked c2.pending s2) =
        [(.note (.newTopic wordsOnly {} 0), true)] ∧
      c3.under = {} ∧ report root {} noRecords c3.under.topic c3.acked c3.pending s2 = [] ∧
      c2.ack (some 1) = c2 ∧ c2.ack none = c2 := by
  decide +kernel

theorem aNarrowerTopicIsToldWhatItPasses :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 := sAt 2 (view7 redGate) []
    let narrow : Subscription := { topic := wordsOnly }
    let c0 := ConsumerState.fresh s1.mark {} 0
    let c2 := (c0.offer s2 narrow).ack (some 1)
    shown (report root narrow noRecords c0.under.topic c0.acked c0.pending s2) =
        [(.note (.newTopic {} wordsOnly 1), true)] ∧
      c2.acked = s2.mark ∧ c2.under = narrow ∧
      shown (report root {} noRecords c2.under.topic c2.acked c2.pending s2) =
        [(.note (.newTopic wordsOnly {} 0), true)] := by
  decide +kernel

def everyRide : Rides := { passed := true, failed := true, outside := true, alarms := true }

def unreadable (thread : Option Pr) : Refused :=
  { kind := .post .issueComment, id := 51, thread, why := Excerpt.of "no app key" }

def heard (sub : Subscription) (x : Refused) : List (ToldItem × Bool) :=
  shown (report root sub noRecords sub.topic (sAt 1 {} []).mark .nothing
    (sAt 2 {} [⟨.refused x ⟨tNow⟩, 2⟩]))

theorem anUnreadablePostWakesWhoeverHearsWords :
    let failures : Subscription := { topic := { hears := { failed := true, alarms := true } } }
    let owner512 : Subscription := { topic := { on := .items [512] } }
    let allRide : Subscription := { rides := everyRide }
    heard {} (unreadable (some 512)) = [(.refused (unreadable (some 512)), true)] ∧
      heard allRide (unreadable (some 512)) = [(.refused (unreadable (some 512)), true)] ∧
      heard { topic := wordsOnly } (unreadable (some 512)) =
        [(.refused (unreadable (some 512)), true)] ∧
      heard owner512 (unreadable (some 512)) = [(.refused (unreadable (some 512)), true)] ∧
      heard prOwner7 (unreadable (some 512)) = [] ∧
      heard prOwner7 (unreadable none) = [(.refused (unreadable none), true)] ∧
      heard failures (unreadable (some 512)) = [] ∧ heard failures (unreadable none) = [] ∧
      Entry.told [] [] ⟨.refused (unreadable none) ⟨0⟩, 1⟩ =
        some ⟨.refused (unreadable none), .words, true⟩ := by
  decide +kernel

def lateClose : Refused := { stillRefused with thread := some 7 }

theorem aSinceMarkReadsRefusedItemsAndClosesByTheirTime :
    let s := sAt 3 {} [⟨.refused lateClose ⟨tNow - 100⟩, 1⟩,
      ⟨.closed ⟨8, .own, false, ⟨tNow - 90⟩⟩, 2⟩, ⟨.refused (unreadable (some 9)) ⟨tNow - 10⟩, 3⟩]
    shown (facts noRecords (Mark.fresh "g1" ⟨tNow - 100⟩) s) =
        [(.refused lateClose, true), (.closed ⟨8, .own, false, ⟨tNow - 90⟩⟩, true),
          (.refused (unreadable (some 9)), true)] ∧
      shown (facts noRecords (Mark.fresh "g1" ⟨tNow - 99⟩) s) =
        [(.closed ⟨8, .own, false, ⟨tNow - 90⟩⟩, true), (.refused (unreadable (some 9)), true)] ∧
      shown (facts noRecords (Mark.fresh "g1" ⟨tNow - 89⟩) s) =
        [(.refused (unreadable (some 9)), true)] ∧
      facts noRecords (Mark.fresh "g1" ⟨tNow - 9⟩) s = [] := by
  decide +kernel

theorem aPullClosedTwiceIsToldTwice :
    let first : ClosedPull := ⟨7, .own, false, ⟨tNow - 600⟩⟩
    let second : ClosedPull := ⟨7, .own, false, ⟨tNow - 60⟩⟩
    let s := sAt 4 {} [⟨.closed first, 2⟩, ⟨.closed second, 4⟩]
    shown (facts noRecords { s.mark with feed := .after 1 } s) =
        [(.closed first, true), (.closed second, true)] ∧
      shown (facts noRecords { s.mark with feed := .after 2 } s) = [(.closed second, true)] ∧
      facts ⟨[], [rootWrote 2 0 (.close 7)]⟩ { s.mark with feed := .after 2 } s = [] ∧
      shown (facts ⟨[], [rootWrote 2 0 (.close 7)]⟩ { s.mark with feed := .after 1 } s) = [] := by
  decide +kernel

theorem aSinceMarkSpendsNoRecord :
    let s := sAt 9 {} [⟨.closed merged7, 9⟩]
    let fresh := Mark.fresh "g1" s.feed.floor
    fresh.poll = 0 ∧
      liveWrites "g1" 0 [rootWrote 8 0 (.merge 7), ⟨"g0", 8, 0, .merge 8⟩] = [.merge 7] ∧
      facts ⟨[], [rootWrote 8 0 (.merge 7)]⟩ fresh s = [] ∧
      facts ⟨[], [rootWrote 0 0 (.merge 7)]⟩ fresh s = [] ∧
      facts ⟨[], [rootWrote 2 0 (.merge 7)]⟩ { s.mark with feed := .after 12 } s = [] ∧
      shown (facts ⟨[], [⟨"g0", 8, 0, .merge 7⟩]⟩ fresh s) = [(.closed merged7, true)] := by
  decide +kernel

theorem twoRecordsWithOneKeyKeepTheirOrder :
    let s1 := sAt 4 (view7 pendingGate) []
    let s2 := sAt 5 { view7 pendingGate with pulls := [(7, ownPull ["x"] [])] } []
    let tag := rootWrote 4 0 (.label 7 "x")
    let untag := rootWrote 4 0 (.unlabel 7 "x")
    liveWrites "g1" 4 [tag, untag] = [.label 7 "x", .unlabel 7 "x"] ∧
      liveWrites "g1" 4 [untag, tag] = [.unlabel 7 "x", .label 7 "x"] ∧
      shown (facts ⟨[], [tag, untag]⟩ s1.mark s2) =
        [(.change (pullChange 7 (ownPull [] []) (ownPull ["x"] [])), true)] ∧
      facts ⟨[], [untag, tag]⟩ s1.mark s2 = [] := by
  decide +kernel

theorem aClaudeAppPostIsToldToCodexNotToTheClaudeRoot :
    let s := sAt 2 {} [⟨.post aClaudeAppPost, 2⟩]
    let m := (sAt 1 {} []).mark
    shown (facts noRecords m s) = [(.post aClaudeAppPost, true)] ∧
      report root {} noRecords {} m .nothing s = [] ∧
      shown (report codex {} noRecords {} m .nothing s) = [(.post aClaudeAppPost, true)] ∧
      shown (report root { topic := { hears := { peers := true } } } noRecords
        { hears := { peers := true } } m .nothing s) = [(.post aClaudeAppPost, true)] ∧
      report codex {} ⟨[⟨.issueComment, 31⟩], []⟩ {} m .nothing s = [] ∧
      shown (report codex { topic := wordsOnly } noRecords {} m .nothing s) =
        [(.note (.newTopic {} wordsOnly 1), true)] ∧
      waking codex {} noRecords {} m .nothing s = true ∧
      waking root {} noRecords {} m .nothing s = false := by
  decide +kernel

def anUntoldPost : Post := Post.of { ownerSaid 43 1795425128 with place := .reviewComment }

theorem typedAndUntoldWordsWakeWhoeverHearsWords :
    let s := sAt 2 {} [⟨.post (ownerSays 42 512), 2⟩, ⟨.post anUntoldPost, 2⟩]
    let m := (sAt 1 {} []).mark
    let told : List Told :=
      [⟨.post (ownerSays 42 512), .words, true⟩, ⟨.post anUntoldPost, .words, true⟩]
    facts noRecords m s = told ∧ report root {} noRecords {} m .nothing s = told ∧
      report root { topic := wordsOnly } noRecords wordsOnly m .nothing s = told ∧
      facts ⟨[⟨.issueComment, 42⟩, ⟨.reviewComment, 43⟩], []⟩ m s = told.take 1 := by
  decide +kernel

theorem anOutsidePullIsToldAtItsTierAndRides :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 :=
      sAt 2 { view7 pendingGate with pulls := [(7, ownPull [] []), (9, outsidePullFacts [])] } []
    let opened : Told := ⟨.change (.pull ⟨9, none, some (outsidePullFacts [])⟩), .outside, true⟩
    facts noRecords s1.mark s2 = [opened] ∧
      report root {} noRecords {} s1.mark .nothing s2 = [{ opened with wakes := false }] ∧
      waking root {} noRecords {} s1.mark .nothing s2 = false ∧
      report root { rides := {} } noRecords {} s1.mark .nothing s2 = [opened] ∧
      report root { topic := { hears := { outside := true } } } noRecords
        { hears := { outside := true } } s1.mark .nothing s2 =
        [{ opened with wakes := false }] := by
  decide +kernel

def outsideClose : ClosedPull := ⟨9, .outside, false, ⟨tNow - 30⟩⟩

theorem aPullThatLeftIsToldOnceByItsKindAndTier :
    let s1 :=
      sAt 1 { pulls := [(7, ownPull [] []), (8, ownPull [] []), (9, outsidePullFacts [])] } []
    let s2 := sAt 2 {} [⟨.closed ⟨8, .own, false, ⟨tNow - 60⟩⟩, 2⟩, ⟨.closed outsideClose, 2⟩]
    let pullsOnly : Subscription := { topic := { hears := { pulls := true } } }
    facts noRecords s1.mark s2 =
        [⟨.gone 7 .own, .owned, true⟩, ⟨.closed ⟨8, .own, false, ⟨tNow - 60⟩⟩, .owned, true⟩,
          ⟨.closed outsideClose, .outside, true⟩] ∧
      shown (report root pullsOnly noRecords pullsOnly.topic s1.mark .nothing s2) =
        [(.gone 7 .own, true), (.closed ⟨8, .own, false, ⟨tNow - 60⟩⟩, true)] ∧
      shown (report root prOwner7 noRecords prOwner7.topic s1.mark .nothing s2) =
        [(.gone 7 .own, true)] ∧
      (⟨.closed outsideClose, 2⟩ : Entry).closed? = some outsideClose ∧
      shown (report root {} noRecords {} s1.mark .nothing s2) =
        [(.gone 7 .own, true), (.closed ⟨8, .own, false, ⟨tNow - 60⟩⟩, true),
          (.closed outsideClose, false)] := by
  decide +kernel

theorem aPullThatLeftWithNoNewCloseIsGone :
    let oldClose : Entry := ⟨.closed ⟨7, .own, false, ⟨tNow - 600⟩⟩, 1⟩
    let s1 := sAt 1 { pulls := [(7, ownPull [] []), (9, outsidePullFacts [])] } [oldClose]
    let s2 := sAt 2 {} [oldClose]
    facts noRecords s1.mark s2 =
        [⟨.gone 7 .own, .owned, true⟩, ⟨.gone 9 .outside, .outside, true⟩] ∧
      shown (report root {} noRecords {} s1.mark .nothing s2) =
        [(.gone 7 .own, true), (.gone 9 .outside, false)] ∧
      shown (report root prOwner7 noRecords prOwner7.topic s1.mark .nothing s2) =
        [(.gone 7 .own, true)] := by
  decide +kernel

theorem anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside :
    let openPull : Refused := { stillRefused with kind := .openPull, thread := some 9 }
    let pullsOnly : Subscription := { topic := { hears := { pulls := true } } }
    heard { topic := wordsOnly } lateClose = [] ∧
      heard pullsOnly lateClose = [(.refused lateClose, true)] ∧
      heard pullsOnly openPull = [] ∧ heard {} openPull = [(.refused openPull, false)] ∧
      heard { rides := {} } openPull = [(.refused openPull, true)] ∧
      [lateClose, openPull, unreadable none].map (fun x => (facts noRecords (sAt 1 {} []).mark
        (sAt 2 {} [⟨.refused x ⟨tNow⟩, 2⟩])).map (·.tier)) = [[.words], [.words], [.words]] := by
  decide +kernel

theorem aStaleRunIsAnAlarmForTheCatchAll :
    let alarm : Change := .health ⟨.stale 44, none, some ⟨⟨tNow - 900⟩⟩⟩
    let s1 := sAt 1 {} []
    let s2 := sAt 2 { health := [(.stale 44, ⟨⟨tNow - 900⟩⟩)] } []
    facts noRecords s1.mark s2 = [⟨.change alarm, .owned, true⟩] ∧
      shown (report root {} noRecords {} s1.mark .nothing s2) = [(.change alarm, true)] ∧
      report root { topic := wordsOnly } noRecords wordsOnly s1.mark .nothing s2 = [] ∧
      report root prOwner7 noRecords prOwner7.topic s1.mark .nothing s2 = [] ∧
      (Scope.items [0]).coversItem (.change alarm) = false := by
  decide +kernel

theorem aRidingKindHoldsOnlyWhatTheTopicHears :
    let failedRides : Subscription :=
      { topic := { hears := { failed := true } }, rides := { failed := true } }
    (failedRides.lens "claude" [aGreenGateBesideARedCheck]).map (·.wakes) = [false] ∧
      (({} : Subscription).lens "claude" [{ aRedCheck with wakes := false }]).map (·.wakes) =
        [false] ∧
      hiddenBy "claude" wordsOnly { hears := { failed := true } }
        [aGreenCheck, anOwnerComment] = 1 ∧
      ({} : Subscription).holds "claude" (.change (.head ⟨7, some ⟨shaA.text, pendingGate⟩,
        some ⟨shaA.text, pendingGate⟩⟩)) = true ∧
      (({ rides := { outside := true } } : Subscription).lens "claude"
        [{ aRedCheck with tier := .outside }]).map (·.wakes) = [true] := by
  decide +kernel

def everyNote : List Note :=
  [.reset, .gap, .down 5 ⟨0⟩ (Excerpt.of ""), .up, .redelivering 1 0, .newTopic {} wordsOnly 0]

theorem onlyNotesAreNotesAndEveryScopeCoversThem :
    everyNote.all (fun n => (Note.told n true).isNote) = true ∧
      [aRedCheck, anOwnerComment, ⟨.gone 7 .own, .owned, true⟩, ⟨.closed merged7, .owned, true⟩,
        ⟨.refused (unreadable none), .words, true⟩].all (!·.isNote) = true ∧
      everyNote.all (fun n => (Scope.items [7]).coversItem (.note n) &&
        (ToldItem.note n).subject "codex" == .caller &&
        prOwner7.tells "claude" (.note n) && !prOwner7.holds "claude" (.note n)) = true ∧
      Scope.repo.coversItem (.note .up) = true ∧
      everyNote.all (fun n => Note.told n true == ⟨.note n, .owned, true⟩ &&
        Note.told n false == ⟨.note n, .owned, false⟩) = true ∧
      prOwner7.lens "claude" (everyNote.map fun n => ⟨.note n, .owned, true⟩) =
        everyNote.map fun n => ⟨.note n, .owned, true⟩ := by
  decide +kernel

theorem aFailingGitHubIsToldOnceAndItsReturnOnce :
    let down : Shared := { sAt 6 {} [] with failStreak := 5, lastError := Excerpt.of "HTTP 502" }
    let back := sAt 7 {} []
    let four : Shared := { down with failStreak := 4 }
    report root {} noRecords {} four.mark .nothing four = [] ∧
      report root {} noRecords {} (sAt 5 {} []).mark .nothing down =
        [Note.told (.down 5 down.lastOk (Excerpt.of "HTTP 502")) true] ∧
      report root {} noRecords {} down.mark .nothing down = [] ∧
      report root {} noRecords {} { down.mark with gen := "g0" } .nothing down =
        [Note.told .reset true, Note.told (.down 5 down.lastOk (Excerpt.of "HTTP 502")) true] ∧
      report root {} noRecords {} down.mark .nothing back = [Note.told .up true] ∧
      report root {} noRecords {} back.mark .nothing back = [] ∧
      report root {} noRecords {} (sAt 5 {} []).mark .nothing { down with failStreak := 4 } = [] ∧
      report root {} noRecords {} (sAt 5 {} []).mark .nothing { down with failStreak := 7 } =
        [Note.told (.down 7 down.lastOk (Excerpt.of "HTTP 502")) true] ∧
      report root {} noRecords {} { down.mark with gen := "g0" } .nothing back =
        [Note.told .reset true] ∧
      shown (report root {} noRecords {} down.mark .nothing back) = [(.note .up, true)] ∧
      waking root {} noRecords {} down.mark .nothing back = true := by
  decide +kernel

theorem theNotesComeInOneOrder :
    let s : Shared := { sAt 5 {} [] with feed := { cursor := some ⟨tNow⟩, prunedPoll := 3 } }
    let down : Shared := { s with failStreak := 5 }
    let offer : Pending := .offered 4 s.mark 0 {}
    let behind : Mark := { s.mark with feed := .after 2 }
    let rest : List ToldItem := [.note (.redelivering 4 0), .note (.newTopic wordsOnly {} 0)]
    (notes wordsOnly {} 0 { s.mark with gen := "g0" } offer down).map (·.item) =
        .note .reset :: .note (.down 5 s.lastOk s.lastError) :: rest ∧
      (notes wordsOnly {} 0 behind offer down).map (·.item) =
        .note .gap :: .note (.down 5 s.lastOk s.lastError) :: rest ∧
      (notes wordsOnly {} 0 { behind with toldDown := true } offer s).map (·.item) =
        .note .gap :: .note .up :: rest := by
  decide +kernel

theorem aReplayUnderANewTopicIsReadUnderTheOffersTopic :
    let s1 := sAt 1 (view7 pendingGate) []
    let s2 := sAt 2 (view7 redGate) []
    let narrow : Subscription := { topic := wordsOnly }
    let c1 := (ConsumerState.fresh s1.mark {} 0).offer s2 narrow
    let c2 := (c1.ack none).offer s2 narrow
    shown (report root narrow noRecords c1.under.topic c1.acked c1.pending s2) =
        [(.note (.redelivering 1 0), true), (.note (.newTopic {} wordsOnly 1), true)] ∧
      waking root narrow noRecords c1.under.topic c1.acked c1.pending s2 = true ∧
      c1.pending.wakeFrom c1.under.topic c1.acked = (c1.under.topic, c1.acked, c1.pending) ∧
      c2.pending = .offered 2 s2.mark 1 narrow ∧ c2.under = {} ∧ c2.last = narrow ∧
      Pending.wakeFrom {} c1.acked (.offered 3 s2.mark 2 narrow) = (wordsOnly, s2.mark, .nothing) ∧
      waking root narrow noRecords c2.under.topic c2.acked c2.pending s2 = false ∧
      waking root {} noRecords c2.under.topic c2.acked c2.pending s2 = true := by
  decide +kernel

theorem whatSkipsTheWindow :
    let openPull : Refused := { stillRefused with kind := .openPull, thread := some 9 }
    anOwnerComment.skipsWindow = true ∧
      (⟨.post anUntoldPost, .words, true⟩ : Told).skipsWindow = true ∧
      (⟨.post aClaudeAppPost, .words, true⟩ : Told).skipsWindow = false ∧
      (⟨.refused (unreadable none), .words, true⟩ : Told).skipsWindow = true ∧
      (⟨.refused lateClose, .words, true⟩ : Told).skipsWindow = false ∧
      (⟨.refused openPull, .words, true⟩ : Told).skipsWindow = false ∧
      { anOwnerComment with wakes := false }.skipsWindow = false ∧ aRedCheck.skipsWindow = false ∧
      (Note.told .gap true).skipsWindow = false ∧
      ([⟨.closed merged7, .owned, true⟩, ⟨.gone 7 .own, .owned, true⟩,
        ⟨.change (pullChange 7 (ownPull [] []) (ownPull ["x"] [])), .owned, true⟩,
        ⟨.post { aClaudeAppPost with speaker := .app "chatgpt-codex-connector" }, .words, true⟩] :
          List Told).all (!·.skipsWindow) = true ∧
      everyNote.all (fun n => !Told.skipsWindow ⟨.note n, .owned, true⟩) = true := by
  decide +kernel

theorem aQuietChangeIsNotTold :
    let s1 := sAt 1 { view7 {} with health := [(.stale 44, ⟨⟨tNow - 900⟩⟩)] } []
    facts noRecords s1.mark (sAt 2 (view7 pendingGate) []) = [] ∧
      facts noRecords s1.mark
        (sAt 2 { view7 {} with pulls := [(7, outsidePullFacts [])] } []) = [] ∧
      (Change.pull ⟨7, some (outsidePullFacts []), some (ownPull [] [])⟩).tier = .owned ∧
      (Change.pull ⟨7, some (outsidePullFacts []), none⟩).tier = .outside ∧
      (Change.pull ⟨7, none, none⟩).tier = .owned := by
  decide +kernel

theorem aScopeCoversWhatNamesItsPulls :
    let on7 := Scope.items [7]
    ([.post (ownerSays 41 7), .change (.pull ⟨7, none, some (ownPull [] [])⟩), red7,
        .closed merged7, .gone 7 .own, .refused lateClose, .refused (unreadable none),
        .note .up] : List ToldItem).all on7.coversItem = true ∧
      ([.post (ownerSays 41 8), .change (.pull ⟨8, none, some (ownPull [] [])⟩),
        .change (.head ⟨8, none, some ⟨shaB.text, redGate⟩⟩), .closed { merged7 with number := 8 },
        .gone 8 .own, .refused (unreadable (some 8)),
        .change (.health ⟨.stale 44, none, some ⟨⟨tNow - 900⟩⟩⟩)] : List ToldItem).all
        (!on7.coversItem ·) = true ∧
      shown (report root prOwner7 noRecords prOwner7.topic (sAt 1 (view7 pendingGate) []).mark
        .nothing (sAt 2 {} [⟨.closed merged7, 2⟩])) = [(.closed merged7, true)] := by
  decide +kernel

theorem everyNewsWakesTheWaiter :
    let s := sAt 2 (view7 pendingGate) []
    let m1 := (sAt 1 (view7 pendingGate) []).mark
    let with2 (f : Fact) : Shared := { s with feed := { s.feed with entries := [⟨f, 2⟩] } }
    let wakes (m : Mark) (was : Topic) (s : Shared) := waking root {} noRecords was m .nothing s
    [wakes m1 {} (with2 (.post (ownerSays 42 512))), wakes m1 {} { s with failStreak := 5 },
        wakes m1 {} (sAt 2 (view7 redGate) []),
        wakes m1 {} { s with feed := { s.feed with prunedPoll := 2 } },
        wakes { m1 with gen := "g0" } {} (sAt 2 {} []), wakes { m1 with toldDown := true } {} s,
        wakes m1 wordsOnly s, wakes m1 {} (sAt 2 { view7 pendingGate with
          pulls := [(7, ownPull ["x"] [])] } []),
        wakes m1 {} (sAt 2 { view7 pendingGate with pulls := [] } []),
        wakes m1 {} (with2 (.closed merged7)),
        wakes m1 {} (with2 (.refused (unreadable (some 512)) ⟨tNow⟩)),
        wakes m1 {} (sAt 2 { view7 pendingGate with health := [(.stale 44, ⟨⟨tNow - 900⟩⟩)] } [])] =
        List.replicate 12 true ∧
      wakes m1 {} s = false ∧ waking root {} noRecords {} m1 (.offered 1 m1 0 {}) s = true := by
  decide +kernel

theorem anOfferIgnoredSixTimesWakesOnce :
    let s2 := sAt 2 (view7 redGate) []
    let after (k : Nat) := Nat.repeat (fun c => (c.ack none).offer s2 {}) k
      (ConsumerState.fresh (sAt 1 (view7 pendingGate) []).mark {} 0)
    [1, 2, 3, 4, 5, 6].map (fun k =>
        ((after k).pending, waking root {} noRecords {} (after k).acked (after k).pending s2)) =
      [(.offered 1 s2.mark 0 {}, true), (.offered 2 s2.mark 1 {}, false),
        (.offered 3 s2.mark 2 {}, false), (.offered 4 s2.mark 3 {}, false),
        (.offered 5 s2.mark 4 {}, false), (.offered 6 s2.mark 5 {}, false)] := by
  decide +kernel

theorem aReplayMarksTheStateItIsMadeAt :
    let s2 := sAt 2 (view7 redGate) []
    let s3 := sAt 3 (view7 redGate) [⟨.post (ownerSays 42 512), 3⟩]
    let narrow : Subscription := { topic := wordsOnly }
    let c2 := (ConsumerState.fresh (sAt 1 (view7 pendingGate) []).mark {} 0).offer s2 {}
    let c3 := (c2.ack none).offer s3 narrow
    c3.pending = .offered 2 s3.mark 1 narrow ∧ c3.last = narrow ∧
      (c3.ack (some 2)).acked = s3.mark ∧ (c3.ack (some 2)).under = narrow ∧
      report root narrow noRecords narrow.topic (c3.ack (some 2)).acked .nothing s3 = [] := by
  decide +kernel

def failing : Shared :=
  { sAt 2 {} [] with failStreak := 5, lastTry := ⟨900⟩, lastOk := ⟨100⟩, lastError := Excerpt.of "no" }

theorem aDownNoteNamesTheLastGoodReadNotTheLastTry :
    shown (report root {} noRecords {} (sAt 1 {} []).mark .nothing failing) =
      [(.note (.down 5 ⟨100⟩ (Excerpt.of "no")), true)] ∧
    failing.lastTry ≠ failing.lastOk := by
  decide +kernel

theorem anUpIsToldAtEveryStreakBelowTheLimit :
    let was : Mark := { (sAt 1 {} []).mark with toldDown := true }
    let at' (streak : Nat) : List (ToldItem × Bool) :=
      shown (report root {} noRecords {} was .nothing { sAt 2 {} [] with failStreak := streak })
    at' 0 = [(.note .up, true)] ∧ at' 1 = [(.note .up, true)] ∧ at' 4 = [(.note .up, true)] ∧
      at' 5 = [] := by
  decide +kernel

theorem aStaleMarkReadsTheRecordsOfTheCurrentGeneration :
    let s := sAt 2 {} [⟨.closed merged7, 2⟩]
    let stale : Mark := { (sAt 1 (view7 pendingGate) []).mark with gen := "g0" }
    shown (report root {} ⟨[], [rootWrote 0 0 (.merge 7)]⟩ {} stale .nothing s) =
        [(.note .reset, true)] ∧
      shown (report root {} ⟨[], [⟨"g0", 0, 0, .merge 7⟩]⟩ {} stale .nothing s) =
        [(.note .reset, true), (.closed merged7, true)] := by
  decide +kernel

theorem aGapIsToldAndWakesWhileDown :
    let s : Shared := { failing with polls := 5, feed := { cursor := some ⟨tNow⟩, prunedPoll := 3 } }
    let behind : Mark := { (sAt 5 {} []).mark with feed := .after 2 }
    shown (report root {} noRecords {} behind .nothing s) =
        [(.note .gap, true), (.note (.down 5 ⟨100⟩ (Excerpt.of "no")), true)] ∧
      waking root {} noRecords {} behind .nothing s = true := by
  decide +kernel

theorem aPullThatTurnsOutsideIsToldAtTheTierOfWhatItBecame :
    let s1 := sAt 1 { view7 pendingGate with pulls := [(7, ownPull ["x"] [])] } []
    let s2 := sAt 2 { view7 pendingGate with pulls := [(7, outsidePullFacts [])] } []
    let turned : Change := .pull ⟨7, some (ownPull ["x"] []), some (outsidePullFacts [])⟩
    turned.tier = .outside ∧
      (Change.pull ⟨7, some (outsidePullFacts []), some (ownPull ["x"] [])⟩).tier = .owned ∧
      facts noRecords s1.mark s2 = [⟨.change turned, .outside, true⟩] := by
  decide +kernel

theorem aHiddenFactReadTwiceIsCountedTwice :
    hiddenBy "claude" {} wordsOnly [aRedCheck, aRedCheck] = 2 ∧
      hiddenBy "claude" {} wordsOnly [aRedCheck, anOwnerComment, aRedCheck] = 2 := by
  decide +kernel

end Fixture

end MitosGate.Watch
