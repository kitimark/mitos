import MitosGate.Speech.Syntax

namespace MitosGate.OwnerReview

set_option warningAsError true

structure Pull where
  repo : String
  number : Nat

abbrev ReviewedHead := { sha : String // Speech.isSha sha.toList = true }

abbrev CommentId := { id : Nat // 0 < id }

inductive Command where
  | bare
  | explicit (head : ReviewedHead) (reviewId : CommentId)
  deriving DecidableEq, BEq

structure AuthenticatedOwnerCommand (_pull : Pull) where
  commentId : CommentId
  created : Speech.Stamp
  command : Command
  deriving DecidableEq, BEq

inductive Result where
  | pass | fail | hold
  deriving DecidableEq, BEq

abbrev PrincipalId := { id : Nat // 0 < id }

structure ReviewedPublication where
  reviewer : PrincipalId
  base : ReviewedHead
  bodyHash : String
  deriving DecidableEq, BEq

inductive PassEvidence where
  | eligible (publication : ReviewedPublication)
  | ineligible | unknown
  deriving DecidableEq, BEq

structure Review (_pull : Pull) where
  reviewId : CommentId
  head : ReviewedHead
  created : Speech.Stamp
  result : Result
  publicationPresent : Bool
  passEvidence : PassEvidence

def Review.eligible (r : Review pull) : Bool :=
  r.result == .pass && r.publicationPresent && (r.passEvidence matches .eligible _)

def Review.unresolved (r : Review pull) : Bool :=
  r.result == .pass && r.passEvidence != .ineligible && !r.eligible

theorem Review.eligible_iff (r : Review pull) : r.eligible = true ↔
    r.result = .pass ∧ r.publicationPresent = true ∧ ∃ p, r.passEvidence = .eligible p := by
  cases result : r.result <;> cases evidence : r.passEvidence <;>
    cases present : r.publicationPresent <;> simp [Review.eligible, result, evidence, present] <;> decide

inductive BarePolicy where
  | allowed | explicitHeadRequired | unknown

structure Creation (pull : Pull) where
  ownerComment : CommentId
  barePolicy : BarePolicy
  headAtCreation : Option ReviewedHead
  reviewHistory : Option (List (Review pull))

structure Binding (_pull : Pull) where
  private mk ::
  ownerComment : CommentId
  head : ReviewedHead
  reviewId : CommentId
  passEvidence : PassEvidence
  deriving DecidableEq

inductive Blocker where
  | missingOwnerAuthentication
  | wrongCreationEvent
  | explicitHeadRequired
  | missingPathEvidence
  | missingCreationHead
  | incompleteHistory
  | inconsistentHistory
  | unresolvedReview
  | noEligibleReview
  | ambiguousReview
  | staleHead
  | inactiveOwnerCommand
  | boundReviewUnavailable
  | standingFail
  | standingHold
  | unknownStanding
  | protectionsPending
  | exactHeadCiPending
  deriving DecidableEq, Repr

def prior (commentId : CommentId) (rows : List (Review pull)) : List (Review pull) :=
  rows.filter fun r => r.reviewId.val < commentId.val

def consistent (created : Speech.Stamp) (rows : List (Review pull)) : Bool :=
  (rows.zipWith (fun a b => a.reviewId.val < b.reviewId.val && a.created ≤ b.created)
    rows.tail).all id && rows.all (·.created ≤ created)

def atHead (head : ReviewedHead) (rows : List (Review pull)) : List (Review pull) :=
  rows.filter fun r => decide (r.head = head)

private def withId (id : Option CommentId) (rows : List (Review pull)) : List (Review pull) :=
  rows.filter fun r => id.all (fun i => decide (r.reviewId = i))

private def select (rows : List (Review pull)) : Except Blocker (Review pull) :=
  if rows.any Review.unresolved then .error .unresolvedReview
  else
    match rows.filter Review.eligible with
    | [] => .error .noEligibleReview
    | [r] => .ok r
    | _ => .error .ambiguousReview

private def target (policy : BarePolicy) (observed : Option ReviewedHead) (command : Command) :
    Except Blocker (ReviewedHead × Option CommentId) :=
  match command with
  | .explicit head id => .ok (head, some id)
  | .bare =>
    match policy, observed with
    | .explicitHeadRequired, _ => .error .explicitHeadRequired
    | .unknown, _ => .error .missingPathEvidence
    | .allowed, none => .error .missingCreationHead
    | .allowed, some head => .ok (head, none)

private def bindAt (owner : AuthenticatedOwnerCommand pull) (history : List (Review pull))
    (head : ReviewedHead) (id : Option CommentId) : Except Blocker (Binding pull) :=
  let rows := prior owner.commentId history
  if consistent owner.created rows then
    (select (withId id (atHead head rows))).map fun review =>
      Binding.mk owner.commentId head review.reviewId review.passEvidence
  else .error .inconsistentHistory

def bind (owner : Option (AuthenticatedOwnerCommand pull)) (creation : Creation pull) :
    Except Blocker (Binding pull) :=
  match owner with
  | none => .error .missingOwnerAuthentication
  | some owner =>
    if owner.commentId = creation.ownerComment then
      match target creation.barePolicy creation.headAtCreation owner.command, creation.reviewHistory with
      | .error reason, _ => .error reason
      | .ok _, none => .error .incompleteHistory
      | .ok (head, id), some history => bindAt owner history head id
    else .error .wrongCreationEvent

inductive StandingAdverse where
  | clear | fail | hold | unknown

structure Current (pull : Pull) where
  head : ReviewedHead
  activeOwnerComment : Option CommentId
  selectedReview : Option (Review pull)
  standingAdverse : StandingAdverse
  protectionsClear : Bool
  exactHeadCiGreen : Bool

def checkReview (binding : Binding pull) (active : Option CommentId) (selected : Option (Review pull))
    (standing : StandingAdverse) : Except Blocker Unit :=
  if active ≠ some binding.ownerComment then .error .inactiveOwnerCommand
  else match standing with
    | .fail => .error .standingFail
    | .hold => .error .standingHold
    | .unknown => .error .unknownStanding
    | .clear =>
      match selected with
      | none => .error .boundReviewUnavailable
      | some review =>
        if review.reviewId ≠ binding.reviewId ∨ review.head ≠ binding.head ∨
            review.passEvidence ≠ binding.passEvidence ∨ !review.eligible then
          .error .boundReviewUnavailable
        else .ok ()

def checkGates (protectionsClear exactHeadCiGreen : Bool) : Except Blocker Unit :=
  if !protectionsClear then .error .protectionsPending
  else if !exactHeadCiGreen then .error .exactHeadCiPending
  else .ok ()

def check (binding : Binding pull) (current : Current pull) : Except Blocker Unit := do
  if current.head ≠ binding.head then throw .staleHead
  checkReview binding current.activeOwnerComment current.selectedReview current.standingAdverse
  checkGates current.protectionsClear current.exactHeadCiGreen

theorem check_ok_iff (binding : Binding pull) (current : Current pull) :
    check binding current = .ok () ↔
      current.head = binding.head ∧ current.activeOwnerComment = some binding.ownerComment ∧
      current.standingAdverse = .clear ∧
      (∃ r, current.selectedReview = some r ∧ r.reviewId = binding.reviewId ∧
        r.head = binding.head ∧ r.passEvidence = binding.passEvidence ∧ r.eligible = true) ∧
      current.protectionsClear = true ∧ current.exactHeadCiGreen = true := by
  by_cases h : current.head = binding.head
  · by_cases o : current.activeOwnerComment = some binding.ownerComment
    · cases a : current.standingAdverse <;> cases r : current.selectedReview <;>
        simp [check, checkReview, checkGates, h, o, a, r, Bind.bind, Except.bind]
      split <;> simp_all <;> grind
    · simp [check, checkReview, h, o, Bind.bind, Except.bind]
  · simp [check, h, Bind.bind, Except.bind]

private theorem select_ok_iff {rows : List (Review pull)} {r : Review pull} :
    select rows = .ok r ↔ rows.any Review.unresolved = false ∧ rows.filter Review.eligible = [r] := by
  unfold select
  cases rows.any Review.unresolved with
  | true => simp
  | false =>
    cases rows.filter Review.eligible with
    | nil => simp
    | cons first rest => cases rest <;> simp

private theorem bindAt_ok {owner : AuthenticatedOwnerCommand pull} {history : List (Review pull)}
    {head : ReviewedHead} {id : Option CommentId} {binding : Binding pull}
    (h : bindAt owner history head id = .ok binding) :
    binding.ownerComment = owner.commentId ∧ binding.head = head ∧
      ∃ r ∈ history, r.reviewId = binding.reviewId ∧ r.head = head ∧
        r.passEvidence = binding.passEvidence ∧ r.reviewId.val < owner.commentId.val ∧ r.eligible = true ∧
        (∀ named, id = some named → r.reviewId = named) := by
  simp only [bindAt] at h
  split at h
  · cases hs : select (withId id (atHead head (prior owner.commentId history))) with
    | error reason => simp [hs, Except.map] at h
    | ok r =>
      simp [hs, Except.map] at h
      subst binding
      have hm : r ∈ (withId id (atHead head (prior owner.commentId history))).filter Review.eligible := by
        rw [(select_ok_iff.mp hs).2]
        exact List.mem_cons_self
      simp only [withId, atHead, prior, List.mem_filter, decide_eq_true_eq] at hm
      refine ⟨rfl, rfl, r, hm.1.1.1.1, rfl, hm.1.1.2, rfl, hm.1.1.1.2, hm.2, ?_⟩
      intro named hid
      simpa [hid] using hm.1.2
  · cases h

theorem bind_names_prior {owner : AuthenticatedOwnerCommand pull} {creation : Creation pull}
    {binding : Binding pull} (h : bind (some owner) creation = .ok binding) :
    binding.ownerComment = owner.commentId ∧ binding.ownerComment = creation.ownerComment ∧
      (match owner.command with
        | .bare => creation.barePolicy = .allowed ∧ creation.headAtCreation = some binding.head
        | .explicit head id => binding.head = head ∧ binding.reviewId = id) ∧
      ∃ history, creation.reviewHistory = some history ∧
        ∃ r ∈ history, r.head = binding.head ∧ r.reviewId = binding.reviewId ∧
          r.passEvidence = binding.passEvidence ∧ r.reviewId.val < owner.commentId.val ∧ r.eligible = true := by
  have sameEvent : owner.commentId = creation.ownerComment := by
    by_cases same : owner.commentId = creation.ownerComment
    · exact same
    · simp [bind, same] at h
  cases hh : creation.reviewHistory with
  | none =>
    cases ht : target creation.barePolicy creation.headAtCreation owner.command <;>
      simp [bind, sameEvent, hh, ht] at h
  | some history =>
    cases hc : owner.command with
    | explicit head id =>
      simp [bind, sameEvent, hh, hc, target] at h
      obtain ⟨ho, he, r, hm, hi, hr, hw, hp, hg, hid⟩ := bindAt_ok h
      exact ⟨ho, ho.trans sameEvent, ⟨he, hi.symm.trans (hid id rfl)⟩,
        history, rfl, r, hm, hr.trans he.symm, hi, hw, hp, hg⟩
    | bare =>
      cases hb : creation.barePolicy <;> cases ht : creation.headAtCreation <;>
        simp [bind, sameEvent, hh, hc, target, hb, ht] at h
      obtain ⟨ho, he, r, hm, hi, hr, hw, hp, hg, _⟩ := bindAt_ok h
      exact ⟨ho, ho.trans sameEvent, ⟨rfl, congrArg some he.symm⟩,
        history, rfl, r, hm, hr.trans he.symm, hi, hw, hp, hg⟩

theorem bind_bare_iff {owner : AuthenticatedOwnerCommand pull} {creation : Creation pull}
    {binding : Binding pull} (bare : owner.command = .bare) :
    bind (some owner) creation = .ok binding ↔
      owner.commentId = creation.ownerComment ∧ creation.barePolicy = .allowed ∧
      creation.headAtCreation = some binding.head ∧ binding.ownerComment = owner.commentId ∧
      ∃ history, creation.reviewHistory = some history ∧
        consistent owner.created (prior owner.commentId history) = true ∧
        let candidates := atHead binding.head (prior owner.commentId history)
        candidates.any Review.unresolved = false ∧ ∃ r, candidates.filter Review.eligible = [r] ∧
          r.reviewId = binding.reviewId ∧ r.passEvidence = binding.passEvidence := by
  have allIds (rs : List (Review pull)) : withId none rs = rs := by
    simp [withId, List.filter_eq_self]
  constructor
  · intro success
    obtain ⟨ho, hc, shape, history, captured, _⟩ := bind_names_prior success
    rw [bare] at shape
    obtain ⟨allowed, observed⟩ := shape
    have same := ho.symm.trans hc
    refine ⟨same, allowed, observed, ho, history, captured, ?_⟩
    simp only [bind, same, ite_true, bare, target, allowed, observed, captured, bindAt, allIds] at success
    rw [← same] at success
    split at success <;> rename_i order
    · cases picked : select (atHead binding.head (prior owner.commentId history)) with
      | error why => simp [picked, Except.map] at success
      | ok r =>
        have chosen := select_ok_iff.mp picked
        simp [picked, Except.map] at success
        exact ⟨order, chosen.1, r, chosen.2,
          congrArg Binding.reviewId success, congrArg Binding.passEvidence success⟩
    · contradiction
  · rintro ⟨same, allowed, observed, ho, history, captured, order, resolved, r, unique, hi, he⟩
    have picked := select_ok_iff.mpr ⟨resolved, unique⟩
    simp only [bind, same, ite_true, bare, target, allowed, observed, captured, bindAt, allIds]
    rw [← same]
    simp only [order, ite_true, picked]
    cases binding
    simp_all [Except.map]

theorem bare_explicit_equivalent
    (owner : AuthenticatedOwnerCommand pull) (creation : Creation pull)
    (history : List (Review pull)) (head : ReviewedHead) (r : Review pull)
    (bare : creation.barePolicy = .allowed)
    (observed : creation.headAtCreation = some head)
    (captured : creation.reviewHistory = some history)
    (unresolved : (atHead head (prior owner.commentId history)).any Review.unresolved = false)
    (unique : (atHead head (prior owner.commentId history)).filter Review.eligible = [r]) :
    bind (some {owner with command := .bare}) creation =
      bind (some {owner with command := .explicit head r.reviewId}) creation := by
  by_cases sameEvent : owner.commentId = creation.ownerComment
  · simp only [bind, target, bare, observed, captured, bindAt, sameEvent, ite_true]
    rw [← sameEvent]
    have resolved : (withId (some r.reviewId) (atHead head (prior owner.commentId history))).any
        Review.unresolved = false := by
      simp only [List.any_eq_false] at unresolved ⊢
      intro row member
      exact unresolved row (List.mem_filter.mp member).1
    have same : (withId (some r.reviewId) (atHead head (prior owner.commentId history))).filter
        Review.eligible = [r] := by
      unfold withId
      rw [show List.filter Review.eligible (List.filter _ _) =
          List.filter (fun row => (some r.reviewId).all (fun i => decide (row.reviewId = i)))
            (List.filter Review.eligible (atHead head (prior owner.commentId history))) by
          simp only [List.filter_filter, Bool.and_comm], unique]
      simp
    have noId : withId none (atHead head (prior owner.commentId history)) =
        atHead head (prior owner.commentId history) := by
      simp [withId, List.filter_eq_self]
    simp only [noId]
    rw [select_ok_iff.mpr ⟨unresolved, unique⟩]
    rw [select_ok_iff.mpr ⟨resolved, same⟩]
  · simp [bind, sameEvent]

theorem later_reviews_do_not_rebind (owner : AuthenticatedOwnerCommand pull)
    (creation : Creation pull) (history later : List (Review pull))
    (after : ∀ r ∈ later, owner.commentId.val ≤ r.reviewId.val) :
    bind (some owner) {creation with reviewHistory := some (history ++ later)} =
      bind (some owner) {creation with reviewHistory := some history} := by
  have empty : prior owner.commentId later = [] := by
    simpa [prior] using after
  have same : prior owner.commentId (history ++ later) = prior owner.commentId history := by
    unfold prior at empty ⊢
    rw [List.filter_append, empty, List.append_nil]
  cases h : target creation.barePolicy creation.headAtCreation owner.command with
  | error reason => simp [bind, h]
  | ok value =>
    cases value
    simp [bind, bindAt, h, same]

end MitosGate.OwnerReview
