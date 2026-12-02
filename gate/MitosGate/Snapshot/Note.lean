import MitosGate.Snapshot.Obs

namespace MitosGate.Snapshot

open Land (Obs OwnerWord Word newestOwner)

inductive Unread
  | protection | stacks | provenanceIssue | comments | reviewComments | reviews | activity | files
  | checks
  deriving DecidableEq

def Unread.name : Unread → String
  | .protection => "protection" | .stacks => "stacks" | .provenanceIssue => "provenance-issue"
  | .comments => "comments" | .reviewComments => "review-comments" | .reviews => "reviews"
  | .activity => "activity" | .files => "files" | .checks => "checks"

def Unread.all : List Unread :=
  [.protection, .stacks, .provenanceIssue, .comments, .reviewComments, .reviews, .activity, .files,
   .checks]

inductive ReviewHold where
  | route | history | fail | hold | pendingReceipt | ownerCapture | ownerHold | staleHead | creationHistory
  | reviewUnavailable | independence | ambiguousReview | lineage | protections | ci | ciFailed | ciCancelled | ciSkipped | controls
  deriving DecidableEq

def ReviewHold.all : List ReviewHold := [.route, .history, .fail, .hold, .pendingReceipt,
  .ownerCapture, .ownerHold, .staleHead, .creationHistory, .reviewUnavailable, .independence, .ambiguousReview, .lineage,
  .protections, .ci, .ciFailed, .ciCancelled, .ciSkipped, .controls]

def ReviewHold.name : ReviewHold → String
  | .route => "review-route-unavailable"
  | .history => "review-history-unavailable"
  | .fail => "adverse-fail-unresolved"
  | .hold => "adverse-hold-unresolved"
  | .pendingReceipt => "review-receipt-pending"
  | .ownerCapture => "owner-capture-unavailable"
  | .ownerHold => "owner-hold"
  | .staleHead => "owner-command-stale-head"
  | .creationHistory => "creation-history-unavailable"
  | .reviewUnavailable => "bound-review-unavailable"
  | .independence => "independent-review-unavailable"
  | .ambiguousReview => "ambiguous-prior-review"
  | .lineage => "lineage-unresolved"
  | .protections => "required-protection-pending"
  | .ci => "exact-head-ci-pending"
  | .ciFailed => "exact-head-ci-failed"
  | .ciCancelled => "exact-head-ci-cancelled"
  | .ciSkipped => "exact-head-ci-skipped"
  | .controls => "ordinary-controls-pending"

inductive Unmet
  | footer | unanswered | label | provenance | entry | author | verdict | review (reason : ReviewHold)
  deriving DecidableEq

def Unmet.name : Unmet → String
  | .footer => "footer" | .unanswered => "unanswered" | .label => "label"
  | .provenance => "provenance" | .entry => "entry" | .author => "author" | .verdict => "verdict" | .review why => why.name

def Unmet.all : List Unmet := [.footer, .unanswered, .label, .provenance, .entry, .author, .verdict] ++
  ReviewHold.all.map .review

def ownerWords : List OwnerWord := [.none, .held, .unnamed, .spoke, .stale, .stands]

def ownerWordName : OwnerWord → String
  | .none => "none" | .held => "held" | .unnamed => "unnamed" | .spoke => "spoke"
  | .stale => "stale" | .stands => "stands"

structure Note where
  unread : List Unread
  unmet : List Unmet
  ownerMayDecide : Bool
  ownerWord : Option OwnerWord
  deriving DecidableEq

def flagged (l : List (α × Bool)) : List α := l.filterMap fun (k, b) => if b then some k else none

def unreadOf (g : Global) (p : Pull) (r : Reads) : List Unread :=
  flagged [(.protection, g.protection.isNone), (.stacks, g.stacked.isNone),
    (.provenanceIssue, !g.issueRead), (.comments, r.comments.isNone),
    (.reviewComments, r.reviewComments.isNone), (.reviews, r.reviews.isNone),
    (.activity, (activity p r).isNone), (.files, r.files.isNone), (.checks, r.checks.isNone)]

def unmetOf (g : Global) (p : Pull) (r : Reads) (x : Git) : List Unmet :=
  let fact := provenanceFact g p.number
  let author := fun f => Provenance.authorOf (sourceObs g p r x) f
  flagged [(.footer, !oneFooter p.body), (.unanswered, !(unanswered g (posts r)).isEmpty),
    (.label, (r.files.map (·.any specPath)).getD true && !p.labels.contains "spec-approved"),
    (.provenance, g.provenance.isNone), (.entry, g.provenance.isSome && fact.isNone),
    (.author, fact.any fun f => (author f).isNone),
    (.verdict, fact.any fun f =>
      (author f).isSome && !Provenance.sourceGuard (sourceObs g p r x) f p.labels)]

def completeWords (g : Global) (p : Pull) (r : Reads) : List Word :=
  (Speech.words (ctx g p r) (r.comments.getD []) ((activity p r).getD []) (complete := true)).1

def ownerMayDecide (g : Global) (p : Pull) (r : Reads) : Bool :=
  r.comments.isNone || (completeWords g p r).any (·.decides)

def wordReads (p : Pull) (r : Reads) : Bool :=
  r.comments.isSome && r.reviewComments.isSome && r.reviews.isSome && (activity p r).isSome &&
    r.files.isSome

def wordObs (g : Global) (p : Pull) (r : Reads) (x : Git) : Obs :=
  { sourceObs g p r x with words := withReviewSpeech g p r (completeWords g p r) }

def ownerWord (g : Global) (p : Pull) (r : Reads) (x : Git) : Option OwnerWord :=
  if wordReads p r then some (wordObs g p r x).word else none

def note (g : Global) (p : Pull) (r : Reads) (x : Git) : Note :=
  ⟨unreadOf g p r, unmetOf g p r x, ownerMayDecide g p r, ownerWord g p r x⟩

def SameWordReads (g g' : Global) (r r' : Reads) : Prop :=
  g'.owner = g.owner ∧ r'.comments = r.comments ∧ r'.reviewComments = r.reviewComments ∧
    r'.reviews = r.reviews ∧ r'.activity = r.activity ∧ r'.files = r.files

def EveryFailedReadIsNamed : Prop :=
  ∀ g p r x, complete g p r = false ↔ (note g p r x).unread ≠ []

def UnmetRestIsNamed : Prop :=
  ∀ g p r x, (obs g p r x).rest = false ↔ (note g p r x).unmet ≠ []

def NoOwnerWordWhereTheOwnerDecidedNothing : Prop :=
  ∀ g p r x, (note g p r x).ownerMayDecide = false →
    r.comments.isSome = true ∧
      newestOwner (withReviewSpeech g p r (completeWords g p r)) = none

def OwnerWordIsTheCompleteReadsWord : Prop :=
  ∀ g p r x w, (note g p r x).ownerWord = some w →
    ∀ g' r', SameWordReads g g' r r' → complete g' p r' = true → (obs g' p r' x).word = w

def OwnerWordNeedsItsReads : Prop :=
  ∀ g p r x, (note g p r x).ownerWord.isSome = true ↔
    ∀ u ∈ [Unread.comments, .reviewComments, .reviews, .activity, .files],
      u ∉ (note g p r x).unread

theorem flagged_ne_nil (l : List (α × Bool)) : flagged l ≠ [] ↔ l.any (·.2) = true := by
  induction l with
  | nil => simp [flagged]
  | cons a l _ =>
    obtain ⟨k, b⟩ := a
    cases b <;> simp [flagged]

theorem everyFailedReadIsNamed : EveryFailedReadIsNamed := by
  intro g p r x
  have bools : ∀ a b c d e f h i j : Bool,
      (a && b && c && d && e && f && h && i && j) = false ↔
        (!a || (!b || (!c || (!d || (!e || (!f || (!h || (!i || (!j || false))))))))) = true := by
    decide
  simp only [note, unreadOf, flagged_ne_nil, List.any_cons, List.any_nil, complete,
    ← Option.not_isSome]
  exact bools ..

theorem unguardedWithoutAuthor {o : Land.Obs} {f : Provenance.PullFact} {labels : List String}
    (h : Provenance.authorOf o f = none) : Provenance.sourceGuard o f labels = false := by
  simp [Provenance.sourceGuard, Provenance.withFacts, h]

theorem unmetRestIsNamed : UnmetRestIsNamed := by
  intro g p r x
  have bools : ∀ a b c d s : Bool,
      (a && b && (!c || d) && s) = false ↔
        (!a || (!b || (c && !d || (false || (true && false || (false || (true && !s || false))))))) =
          true := by decide
  simp only [note, unmetOf, flagged_ne_nil, List.any_cons, List.any_nil, obs_projection]
  show (rest g p r && _) = false ↔ _
  cases hf : provenanceFact g p.number with
  | none => cases hp : g.provenance <;> simp
  | some f =>
    have hp : g.provenance.isSome = true := by
      cases hq : g.provenance with
      | none => simp [provenanceFact, hq] at hf
      | some _ => rfl
    have hn : g.provenance.isNone = false := by
      cases hq : g.provenance with
      | none => rw [hq] at hp; cases hp
      | some _ => rfl
    cases ha : Provenance.authorOf (sourceObs g p r x) f with
    | none => simp [hp, ha, unguardedWithoutAuthor ha]
    | some a =>
      simp only [Option.any_some, hp, hn, ha]
      exact bools ..

theorem noOwnerWordWhereTheOwnerDecidedNothing : NoOwnerWordWhereTheOwnerDecidedNothing := by
  intro g p r x h
  simp only [note, ownerMayDecide, Bool.or_eq_false_iff] at h
  refine ⟨by simpa using h.1, ?_⟩
  rw [newestOwner_withReviewSpeech, Land.onlyLandOrHoldChangesTheWord]
  have : (completeWords g p r).filter (·.decides) = [] := by
    simpa [List.filter_eq_nil_iff] using h.2
  rw [this]
  rfl

theorem word_of_complete {g : Global} {p : Pull} {r : Reads} (x : Git)
    (hc : complete g p r = true) : (obs g p r x).word = (wordObs g p r x).word := by
  rw [obs_projection]
  simp only [wordObs, sourceObs, completeWords, hc]
  rfl

theorem wordObs_sameReads {g g' : Global} {p : Pull} {r r' : Reads} (x : Git)
    (h : SameWordReads g g' r r') : (wordObs g' p r' x).word = (wordObs g p r x).word := by
  obtain ⟨ho, hc, hrc, hrv, ha, hf⟩ := h
  cases g
  cases g'
  cases r
  cases r'
  simp only at ho hc hrc hrv ha hf
  subst ho hc hrc hrv ha hf
  rfl

theorem ownerWordIsTheCompleteReadsWord : OwnerWordIsTheCompleteReadsWord := by
  intro g p r x w h g' r' hs hc
  simp only [note, ownerWord] at h
  split at h
  · cases h
    rw [word_of_complete x hc]
    exact wordObs_sameReads x hs
  · cases h

theorem mem_flagged {k : α} {l : List (α × Bool)} : k ∈ flagged l ↔ (k, true) ∈ l := by
  induction l with
  | nil => simp [flagged]
  | cons a l ih =>
    obtain ⟨j, b⟩ := a
    cases b <;> simp_all [flagged]

theorem ownerWordNeedsItsReads : OwnerWordNeedsItsReads := by
  intro g p r x
  have bools : ∀ (a b c d e f h i j : Bool) (w : OwnerWord),
      (if (a && b && c && d && e) = true then some w else none).isSome = true ↔
        ∀ u ∈ [Unread.comments, .reviewComments, .reviews, .activity, .files],
          ¬(u, true) ∈ [(Unread.protection, !f), (.stacks, !h), (.provenanceIssue, !i),
            (.comments, !a), (.reviewComments, !b), (.reviews, !c), (.activity, !d), (.files, !e),
            (.checks, !j)] := by
    intro a b c d e f h i j w
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
  simp only [note, ownerWord, unreadOf, wordReads, mem_flagged, ← Option.not_isSome]
  exact bools ..

end MitosGate.Snapshot
