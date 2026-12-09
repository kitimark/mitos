module

public import MitosGate.Watch.Voice
public import MitosGate.Watch.Observe

@[expose] public section

namespace MitosGate.Watch

open Land (Pr)

@[irreducible] def overlap : Nat := 3600
@[irreducible] def keep : Nat := 86400
@[irreducible] def slack : Nat := 60

inductive EntryKey
  | post (place : Place) (id : Nat) (updated : Epoch)
  | close (pr : Pr) (closedAt : Epoch)
  | refused (kind : ItemKind) (id : Nat)
  deriving DecidableEq, Repr

inductive Fact
  | post (p : Post)
  | closed (c : ClosedPull)
  | refused (x : Refused) (seen : Epoch)
  deriving DecidableEq

def Fact.key : Fact → EntryKey
  | .post p => .post p.place p.id p.updated
  | .closed c => .close c.number c.closedAt
  | .refused x _ => .refused x.kind x.id

def Fact.time : Fact → Epoch
  | .post p => p.updated
  | .closed c => c.closedAt
  | .refused _ seen => seen

def Fact.isRefused : Fact → Bool
  | .refused .. => true
  | _ => false

structure Entry where
  fact : Fact
  poll : Nat
  deriving DecidableEq

@[ext] structure Feed where
  entries : List Entry := []
  cursor : Option Epoch := none
  prunedPoll : Nat := 0
  deriving DecidableEq

def Feed.WF (f : Feed) : Prop := (f.entries.map (·.fact.key)).Nodup

instance Feed.decideWF (f : Feed) : Decidable f.WF := by unfold Feed.WF; infer_instance

def Feed.start : Feed := {}

def Feed.floor (f : Feed) : Epoch :=
  match f.cursor with
  | none => ⟨0⟩
  | some c => ⟨c.seconds - keep⟩

def Feed.sinceAt (serverNow : Epoch) (f : Feed) : Epoch :=
  match f.cursor with
  | none => ⟨serverNow.seconds - keep⟩
  | some c => ⟨min c.seconds serverNow.seconds - overlap⟩

def Feed.nextCursor (serverNow : Epoch) (f : Feed) : Epoch :=
  match f.cursor with
  | none => serverNow
  | some c =>
    if c.seconds ≤ serverNow.seconds + slack then ⟨max c.seconds serverNow.seconds⟩ else serverNow

def Feed.lostWindow (serverNow : Epoch) (f : Feed) : Bool :=
  decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)

def inWindow (cursor t : Epoch) : Bool := decide (cursor.seconds - keep ≤ t.seconds)

def Feed.fresh (n : Nat) : List EntryKey → List Fact → List Entry
  | _, [] => []
  | seen, x :: xs =>
    if seen.contains x.key then Feed.fresh n seen xs else ⟨x, n⟩ :: Feed.fresh n (x.key :: seen) xs

def Feed.add (n : Nat) (serverNow : Epoch) (facts : List Fact) (f : Feed) : Feed :=
  let cursor := f.nextCursor serverNow
  let kept := f.entries.filter fun e => inWindow cursor e.fact.time
  let gone := f.entries.filter fun e => !inWindow cursor e.fact.time
  let pruned := (gone.map (·.poll)).foldl max f.prunedPoll
  { entries :=
      kept ++ Feed.fresh n (kept.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time)
    cursor := some cursor
    prunedPoll := if f.lostWindow serverNow then max n pruned else pruned }

inductive FeedMark
  | since (t : Epoch)
  | after (poll : Nat)
  deriving DecidableEq, Repr

def Feed.newFor (m : FeedMark) (f : Feed) : List Entry :=
  match m with
  | .since t => f.entries.filter fun e => t ≤ e.fact.time
  | .after p => f.entries.filter fun e => p < e.poll

def Feed.gap (m : FeedMark) (f : Feed) : Bool :=
  match m, f.cursor with
  | .since t, some c => decide (t.seconds < c.seconds - keep)
  | .since _, none => false
  | .after p, _ => decide (p < f.prunedPoll)

def Feed.PollsBelow (k : Nat) (f : Feed) : Prop := (∀ e ∈ f.entries, e.poll ≤ k) ∧ f.prunedPoll ≤ k

instance Feed.decidePollsBelow (k : Nat) (f : Feed) : Decidable (f.PollsBelow k) := by
  unfold Feed.PollsBelow; infer_instance

section
open Feed

theorem Fact.time_of_key {x y : Fact} (h : x.key = y.key) (hx : x.isRefused = false) :
    x.time = y.time := by
  cases x <;> cases y <;> simp_all [Fact.key, Fact.time, Fact.isRefused]

theorem fresh_mem {n : Nat} {seen : List EntryKey} {xs : List Fact} {e : Entry}
    (h : e ∈ Feed.fresh n seen xs) : e.fact ∈ xs ∧ e.fact.key ∉ seen ∧ e.poll = n := by
  induction xs generalizing seen with
  | nil => simp [Feed.fresh] at h
  | cons x xs ih =>
    unfold Feed.fresh at h
    split at h
    · obtain ⟨hm, hs, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hs, hp⟩
    · next hc =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self .., by simpa using hc, rfl⟩
      · obtain ⟨hm, hs, hp⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, fun e => hs (List.mem_cons_of_mem _ e), hp⟩

theorem fresh_nodup (n : Nat) (seen : List EntryKey) (xs : List Fact) :
    ((Feed.fresh n seen xs).map (·.fact.key)).Nodup := by
  induction xs generalizing seen with
  | nil => simp [Feed.fresh]
  | cons x xs ih =>
    unfold Feed.fresh
    split
    · exact ih seen
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih _⟩
      obtain ⟨e, he, hk⟩ := List.mem_map.mp hm
      exact (fresh_mem he).2.1 (hk ▸ List.mem_cons_self ..)

theorem fresh_covers {n : Nat} {seen : List EntryKey} {xs : List Fact} {x : Fact} (hx : x ∈ xs)
    (hs : x.key ∉ seen) : ∃ e ∈ Feed.fresh n seen xs, e.fact.key = x.key := by
  induction xs generalizing seen with
  | nil => simp at hx
  | cons y ys ih =>
    unfold Feed.fresh
    split
    · next hc =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd (by simpa using hc) hs
      · exact ih hx hs
    · by_cases hk : y.key = x.key
      · exact ⟨⟨y, n⟩, List.mem_cons_self .., hk⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hk
        · obtain ⟨e, he, ek⟩ :=
            ih hx fun hm => (List.mem_cons.mp hm).elim (fun e => hk e.symm) hs
          exact ⟨e, List.mem_cons_of_mem _ he, ek⟩

theorem fresh_nil {n : Nat} {seen : List EntryKey} {xs : List Fact}
    (h : ∀ x ∈ xs, x.key ∈ seen) : Feed.fresh n seen xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : seen.contains x.key = true := by simpa using h x (List.mem_cons_self ..)
    simp only [Feed.fresh, hx, ↓reduceIte]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem foldl_max_le {l : List Nat} {a k : Nat} (ha : a ≤ k) (hl : ∀ x ∈ l, x ≤ k) :
    l.foldl max a ≤ k := by
  rw [List.foldl_max]
  cases h : l.max? with
  | none => simpa using ha
  | some m => exact Nat.max_le.mpr ⟨ha, (List.max?_le_iff h).mpr hl⟩

theorem Feed.mem_add {f : Feed} {n : Nat} {now : Epoch} {facts : List Fact} {e : Entry} :
    e ∈ (f.add n now facts).entries ↔
      (e ∈ f.entries ∧ inWindow (f.nextCursor now) e.fact.time = true) ∨
        e ∈ Feed.fresh n ((f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time).map
          (·.fact.key)) (facts.filter fun x => inWindow (f.nextCursor now) x.time) := by
  show e ∈ _ ++ _ ↔ _
  rw [List.mem_append, List.mem_filter]

theorem Feed.add_entries (f : Feed) (n : Nat) (now : Epoch) (facts : List Fact) :
    (f.add n now facts).entries =
      (f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time) ++
        Feed.fresh n ((f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time).map
          (·.fact.key)) (facts.filter fun x => inWindow (f.nextCursor now) x.time) := rfl

theorem Feed.add_prunedPoll (f : Feed) (n : Nat) (now : Epoch) (facts : List Fact) :
    (f.add n now facts).prunedPoll =
      let pruned := ((f.entries.filter fun e => !inWindow (f.nextCursor now) e.fact.time).map
        (·.poll)).foldl max f.prunedPoll
      if f.lostWindow now then max n pruned else pruned := rfl

theorem Feed.add_prunedPoll_of {g : Feed} {m : Nat} {now : Epoch} {facts : List Fact}
    (hgone : (g.entries.filter fun e => !inWindow (g.nextCursor now) e.fact.time) = [])
    (hlost : g.lostWindow now = false) : (g.add m now facts).prunedPoll = g.prunedPoll := by
  rw [Feed.add_prunedPoll, hgone, hlost]
  rfl

theorem Feed.add_cursor (f : Feed) (n : Nat) (now : Epoch) (facts : List Fact) :
    (f.add n now facts).cursor = some (f.nextCursor now) := rfl

theorem Feed.nextCursor_bounds (f : Feed) (now : Epoch) :
    now.seconds ≤ (f.nextCursor now).seconds ∧
      (f.nextCursor now).seconds ≤ now.seconds + slack := by
  unfold Feed.nextCursor
  split
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · split
    · next h => exact ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨h, Nat.le_add_right _ _⟩⟩
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

theorem Feed.nextCursor_some {f : Feed} {now c : Epoch} (h : f.cursor = some c)
    (h1 : c.seconds ≤ now.seconds + slack) : f.nextCursor now = ⟨max c.seconds now.seconds⟩ := by
  simp only [Feed.nextCursor, h, h1, ↓reduceIte]

theorem Feed.nextCursor_of_cursor {f : Feed} {now c : Epoch} (h : f.cursor = some c)
    (h0 : now.seconds ≤ c.seconds) (h1 : c.seconds ≤ now.seconds + slack) :
    f.nextCursor now = c := by
  simp only [Feed.nextCursor, h, h1, ↓reduceIte, Nat.max_eq_left h0]

end

def AddKeepsEachKeyOnce : Prop :=
  ∀ (f : Feed) n now facts, f.WF → (f.add n now facts).WF

theorem addKeepsEachKeyOnce : AddKeepsEachKeyOnce := by
  intro f n now facts wf
  simp only [Feed.WF, Feed.add, List.map_append]
  refine List.nodup_append.mpr ⟨?_, fresh_nodup _ _ _, fun a ha b hb e => ?_⟩
  · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) wf
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact (fresh_mem hx).2.1 (e ▸ ha)

def ARereadFactKeepsItsPoll : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (e : Entry), e ∈ f.entries →
    (f.nextCursor now).seconds - keep ≤ e.fact.time.seconds → e ∈ (f.add n now facts).entries

theorem aRereadFactKeepsItsPoll : ARereadFactKeepsItsPoll := by
  intro f n now facts e he hw
  exact Feed.mem_add.mpr (.inl ⟨he, by simpa [inWindow] using hw⟩)

def AddKeepsTheWindow : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts, ∀ e ∈ (f.add n now facts).entries,
    (f.nextCursor now).seconds - keep ≤ e.fact.time.seconds

theorem addKeepsTheWindow : AddKeepsTheWindow := by
  intro f n now facts e he
  rcases Feed.mem_add.mp he with ⟨_, hw⟩ | hf
  · simpa [inWindow] using hw
  · have := (List.mem_filter.mp (fresh_mem hf).1).2
    simpa [inWindow] using this

def CursorNeverGoesBack : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (c : Epoch), f.cursor = some c →
    c.seconds ≤ now.seconds + slack → ∃ c', (f.add n now facts).cursor = some c' ∧ c ≤ c'

theorem cursorNeverGoesBack : CursorNeverGoesBack := by
  intro f n now facts c hc hs
  refine ⟨f.nextCursor now, rfl, ?_⟩
  show c.seconds ≤ (f.nextCursor now).seconds
  simp only [Feed.nextCursor, hc, hs, ↓reduceIte]
  exact Nat.le_max_left _ _

def CursorNeverPassesGitHubNow : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (c' : Epoch), (f.add n now facts).cursor = some c' →
    c'.seconds ≤ now.seconds + slack

theorem cursorNeverPassesGitHubNow : CursorNeverPassesGitHubNow := by
  intro f n now facts c' h
  rw [Feed.add_cursor, Option.some.injEq] at h
  exact h ▸ (f.nextCursor_bounds now).2

def ANewFeedAsksForADay : Prop :=
  ∀ now : Epoch, Feed.start.sinceAt now = ⟨now.seconds - keep⟩

theorem aNewFeedAsksForADay : ANewFeedAsksForADay := fun _ => rfl

def AfterIsOnlyNewer : Prop :=
  ∀ (f : Feed) (p : Nat), ∀ e ∈ f.newFor (.after p), p < e.poll

theorem afterIsOnlyNewer : AfterIsOnlyNewer := by
  intro f p e he
  simpa [Feed.newFor] using (List.mem_filter.mp he).2

def ANewFactIsAfterEveryOlderMark : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (x : Fact) (p : Nat), x ∈ facts →
    x.key ∉ f.entries.map (·.fact.key) → (f.nextCursor now).seconds - keep ≤ x.time.seconds →
    p < n → ∃ e ∈ (f.add n now facts).newFor (.after p), e.fact.key = x.key

theorem aNewFactIsAfterEveryOlderMark : ANewFactIsAfterEveryOlderMark := by
  intro f n now facts x p hx hk hw hp
  have hs : x.key ∉ (f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time).map
      (·.fact.key) := fun hm => hk ((List.Sublist.map _ List.filter_sublist).subset hm)
  have hin : x ∈ facts.filter fun x => inWindow (f.nextCursor now) x.time :=
    List.mem_filter.mpr ⟨hx, by simpa [inWindow] using hw⟩
  obtain ⟨e, he, ek⟩ := fresh_covers (n := n) hin hs
  refine ⟨e, List.mem_filter.mpr ⟨Feed.mem_add.mpr (.inr he), ?_⟩, ek⟩
  simpa [(fresh_mem he).2.2] using hp

def TheSameFactsTwiceAddNothing : Prop :=
  ∀ (f : Feed) n m now facts, f.WF → (f.add n now facts).add m now facts = f.add n now facts

theorem theSameFactsTwiceAddNothing : TheSameFactsTwiceAddNothing := by
  intro f n m now facts _
  have hb := f.nextCursor_bounds now
  have hc : (f.add n now facts).nextCursor now = f.nextCursor now :=
    Feed.nextCursor_of_cursor (Feed.add_cursor f n now facts) hb.1 hb.2
  have hw : ∀ e ∈ (f.add n now facts).entries,
      inWindow ((f.add n now facts).nextCursor now) e.fact.time = true := by
    intro e he
    rw [hc]
    simpa [inWindow] using addKeepsTheWindow f n now facts e he
  have hkept : ((f.add n now facts).entries.filter fun e =>
      inWindow ((f.add n now facts).nextCursor now) e.fact.time) = (f.add n now facts).entries :=
    List.filter_eq_self.mpr hw
  have hgone : ((f.add n now facts).entries.filter fun e =>
      !inWindow ((f.add n now facts).nextCursor now) e.fact.time) = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [hw e he]
  have hfresh : Feed.fresh m ((f.add n now facts).entries.map (·.fact.key))
      (facts.filter fun x => inWindow ((f.add n now facts).nextCursor now) x.time) = [] := by
    apply fresh_nil
    intro x hx
    rw [hc] at hx
    by_cases hk : x.key ∈ (f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time).map
        (·.fact.key)
    · obtain ⟨e, he, ek⟩ := List.mem_map.mp hk
      exact List.mem_map.mpr ⟨e, Feed.mem_add.mpr (.inl (List.mem_filter.mp he)), ek⟩
    · obtain ⟨e, he, ek⟩ := fresh_covers (n := n) hx hk
      exact List.mem_map.mpr ⟨e, Feed.mem_add.mpr (.inr he), ek⟩
  have hlost : (f.add n now facts).lostWindow now = false := by
    simp only [Feed.lostWindow, Feed.sinceAt, Feed.add_cursor, hc, decide_eq_false_iff_not]
    simp only [overlap, keep, slack] at hb ⊢
    omega
  refine Feed.ext ?_ ?_ ?_
  · rw [Feed.add_entries (f.add n now facts), hkept, hfresh, List.append_nil]
  · rw [Feed.add_cursor, Feed.add_cursor, hc]
  · exact Feed.add_prunedPoll_of hgone hlost

def AnUnpolledDayIsAGap : Prop :=
  ∀ (f : Feed) n now facts p, f.lostWindow now = true → p < n →
    (f.add n now facts).gap (.after p) = true

theorem anUnpolledDayIsAGap : AnUnpolledDayIsAGap := by
  intro f n now facts p hl hp
  simp only [Feed.gap, Feed.add, hl, ↓reduceIte, decide_eq_true_eq]
  exact Nat.lt_of_lt_of_le hp (Nat.le_max_left _ _)

def AddKeepsPollsBelow : Prop :=
  ∀ (f : Feed) n now facts k, f.PollsBelow k → k ≤ n → (f.add n now facts).PollsBelow n

theorem addKeepsPollsBelow : AddKeepsPollsBelow := by
  intro f n now facts k ⟨he, hp⟩ hk
  have hpr : ((f.entries.filter fun e => !inWindow (f.nextCursor now) e.fact.time).map
      (·.poll)).foldl max f.prunedPoll ≤ n := by
    refine foldl_max_le (Nat.le_trans hp hk) fun x hx => ?_
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (he e (List.mem_filter.mp he').1) hk
  refine ⟨fun e hm => ?_, ?_⟩
  · rcases Feed.mem_add.mp hm with ⟨hm, _⟩ | hf
    · exact Nat.le_trans (he e hm) hk
    · exact Nat.le_of_eq (fresh_mem hf).2.2
  · show (if f.lostWindow now then max n _ else _) ≤ n
    split
    · exact Nat.max_le.mpr ⟨Nat.le_refl _, hpr⟩
    · exact hpr

theorem Feed.reread_adds_only_refused {f : Feed} {n m : Nat} {now now' : Epoch}
    {facts facts' : List Fact} (hp : f.PollsBelow n) (hn : now.seconds ≤ now'.seconds)
    (hsame : ∀ x ∈ facts', x.isRefused = true ∨ x ∈ facts) :
    ∀ e ∈ ((f.add n now facts).add m now' facts').newFor (.after n), e.fact.isRefused = true := by
  intro e he
  have hpoll := (List.mem_filter.mp he).2
  have he := (List.mem_filter.mp he).1
  have hb := f.nextCursor_bounds now
  have hc' : (f.add n now facts).nextCursor now' = ⟨max (f.nextCursor now).seconds now'.seconds⟩ :=
    Feed.nextCursor_some (Feed.add_cursor f n now facts) (by omega)
  rcases Feed.mem_add.mp he with ⟨he, _⟩ | hf
  · have := addKeepsPollsBelow f n now facts n hp (Nat.le_refl _) |>.1 e he
    simp at hpoll
    omega
  · obtain ⟨hx, hk, _⟩ := fresh_mem hf
    obtain ⟨hx, hw⟩ := List.mem_filter.mp hx
    cases hr : e.fact.isRefused
    · exfalso
      rcases hsame _ hx with h | hx
      · rw [hr] at h; cases h
      · have hw1 : inWindow (f.nextCursor now) e.fact.time = true := by
          simp only [inWindow, hc', decide_eq_true_eq] at hw ⊢
          have :=
            Nat.sub_le_sub_right (Nat.le_max_left (f.nextCursor now).seconds now'.seconds) keep
          omega
        obtain ⟨d, hd, dk⟩ : ∃ d ∈ (f.add n now facts).entries, d.fact.key = e.fact.key := by
          by_cases hk1 : e.fact.key ∈
              (f.entries.filter fun e => inWindow (f.nextCursor now) e.fact.time).map (·.fact.key)
          · obtain ⟨d, hd, dk⟩ := List.mem_map.mp hk1
            exact ⟨d, Feed.mem_add.mpr (.inl (List.mem_filter.mp hd)), dk⟩
          · obtain ⟨d, hd, dk⟩ := fresh_covers (n := n)
              (xs := facts.filter fun x => inWindow (f.nextCursor now) x.time)
              (List.mem_filter.mpr ⟨hx, hw1⟩) hk1
            exact ⟨d, Feed.mem_add.mpr (.inr hd), dk⟩
        have ht : d.fact.time = e.fact.time := (Fact.time_of_key dk.symm hr).symm
        apply hk
        refine List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, dk⟩
        rw [ht]
        exact hw
    · rfl

namespace Fixture

def tNow : Nat := 1795428728

def ownerSaid (id updated : Nat) : Said :=
  { place := .issueComment, id, thread := 512, login := "o", via := .null, created := ⟨updated⟩,
    updated := ⟨updated⟩, state := none, body := "please split it" }

def postAt (id updated : Nat) : Fact := .post (Post.of (ownerSaid id updated))

def closeAt (pr closedAt : Nat) : Fact := .closed ⟨pr, .own, true, ⟨closedAt⟩⟩

def stillRefused : Refused :=
  { kind := .close, id := 7, thread := none, why := Excerpt.of "no closed_at" }

def keysAndPolls (f : Feed) : List (EntryKey × Nat) := f.entries.map fun e => (e.fact.key, e.poll)

theorem anEditIsANewEntry :
    let f := Feed.start.add 1 ⟨tNow⟩ [postAt 21 (tNow - 600)]
    keysAndPolls (f.add 2 ⟨tNow + 60⟩ [postAt 21 (tNow + 30)]) =
      [(.post .issueComment 21 ⟨tNow - 600⟩, 1), (.post .issueComment 21 ⟨tNow + 30⟩, 2)] := by
  decide +kernel

def sixtyCloses : List Fact := (List.range 60).map fun i => closeAt (100 + i) (tNow - i)

theorem sixtyClosesInAGapAreAllKept :
    let g := (Feed.start.add 1 ⟨tNow - 7200⟩ []).add 2 ⟨tNow⟩ sixtyCloses
    g.entries.length = 60 ∧ g.WF ∧ (g.newFor (.after 1)).length = 60 := by
  decide +kernel

theorem aLateListedPostLandsAfterAnOlderMark :
    let g := (Feed.start.add 1 ⟨tNow⟩ [postAt 21 (tNow - 10)]).add 2 ⟨tNow + 60⟩
      [postAt 21 (tNow - 10), postAt 22 (tNow - 20)]
    (g.newFor (.after 1)).map (·.fact.key) = [.post .issueComment 22 ⟨tNow - 20⟩] ∧
      (g.newFor (.since ⟨tNow⟩)).map (·.fact.key) = [] ∧
      (g.newFor (.since ⟨tNow - 20⟩)).map (·.fact.key) =
        [.post .issueComment 21 ⟨tNow - 10⟩, .post .issueComment 22 ⟨tNow - 20⟩] := by
  decide +kernel

theorem aDayWithNoPollIsAGap :
    let f := Feed.start.add 1 ⟨tNow - 108000⟩ []
    let g := f.add 2 ⟨tNow⟩ [postAt 22 (tNow - 100800), postAt 23 (tNow - 3600)]
    keysAndPolls g = [(.post .issueComment 23 ⟨tNow - 3600⟩, 2)] ∧ g.gap (.after 1) = true ∧
      g.gap (.since ⟨tNow - 108000⟩) = true ∧
      g.gap (.after 2) = false ∧ g.gap (.since ⟨tNow - 3600⟩) = false ∧
      (f.add 2 ⟨tNow - 104400⟩ []).gap (.after 1) = false ∧ f.gap (.after 0) = false := by
  decide +kernel

theorem aPrunedEntryIsAGapToAnOlderMark :
    let f := ((Feed.start.add 1 ⟨tNow⟩ [postAt 21 tNow]).add 2 ⟨tNow + 43200⟩ []).add 3
      ⟨tNow + 86460⟩ []
    keysAndPolls f = [] ∧ f.prunedPoll = 1 ∧ f.gap (.after 0) = true ∧
      f.gap (.after 1) = false := by
  decide +kernel

theorem aRefusedItemPrunedAndRelistedIsAddedOnce :
    let f : Feed := { entries := [⟨.refused stillRefused ⟨0⟩, 1⟩], cursor := some ⟨100000⟩ }
    let g := f.add 2 ⟨100000⟩ [.refused stillRefused ⟨100000⟩]
    let g' := g.add 3 ⟨100000⟩ [.refused stillRefused ⟨100000⟩, .refused stillRefused ⟨100000⟩]
    keysAndPolls g = [(.refused .close 7, 2)] ∧ keysAndPolls g' = keysAndPolls g ∧
      g'.cursor = g.cursor ∧ g'.prunedPoll = g.prunedPoll := by
  decide +kernel

theorem aRefusedItemIsToldOnceADay :
    let f1 := (Feed.start.add 1 ⟨tNow⟩ [.refused stillRefused ⟨tNow⟩]).add 2 ⟨tNow + 60⟩
      [.refused stillRefused ⟨tNow + 60⟩]
    let f2 := f1.add 3 ⟨tNow + 43200⟩ [.refused stillRefused ⟨tNow + 43200⟩]
    let f3 := f2.add 4 ⟨tNow + 86460⟩
      [.refused stillRefused ⟨tNow + 86460⟩, .refused stillRefused ⟨tNow + 86460⟩]
    keysAndPolls f1 = [(.refused .close 7, 1)] ∧ keysAndPolls f2 = [(.refused .close 7, 1)] ∧
      keysAndPolls f3 = [(.refused .close 7, 4)] ∧ f3.gap (.after 1) = false := by
  decide +kernel

theorem theCursorHoldsOnlyWithinSlack :
    ({ cursor := some ⟨tNow + 30⟩ } : Feed).nextCursor ⟨tNow⟩ = ⟨tNow + 30⟩ ∧
      ({ cursor := some ⟨tNow + 61⟩ } : Feed).nextCursor ⟨tNow⟩ = ⟨tNow⟩ ∧
      ({ cursor := some ⟨tNow - 30⟩ } : Feed).nextCursor ⟨tNow⟩ = ⟨tNow⟩ ∧
      ({ cursor := some ⟨tNow + 30⟩ } : Feed).sinceAt ⟨tNow⟩ = ⟨tNow - 3600⟩ := by
  decide +kernel

theorem theFloorIsADayBeforeTheCursor :
    ({ cursor := some ⟨tNow⟩ } : Feed).floor = ⟨tNow - 86400⟩ ∧ Feed.start.floor = ⟨0⟩ := by
  decide +kernel

end Fixture

end MitosGate.Watch
