import MitosGate.Land
import MitosGate.Shadow.Lacks
import MitosGate.Shadow.Reading
import MitosGate.Snapshot.Fields
import MitosGate.Snapshot.Note

/-!
# What the land workflow answers to an owner word

`land.yml`'s `report` job posts one comment per change of answer (amendment #178, section 4).
Every answer known before `apply` runs is decided and rendered here, from the queue `plan` reads,
as the workflow sees it: a teammate that is no delegate (`Shadow.outsider`). The pull request the
plan merges is `apply`'s to answer, from the merge call's result.

`namedWith` pairs each protected answer with the snapshot's `Note` for its pull request,
which names the failed read, the owner's own word beside it and the unmet part of `rest`, and with
the comment of the owner's newest `/land`, so `report` answers each new `/land` once (#509, #520).
-/

namespace MitosGate.LandAnswer

open Land
open Shadow (Clause lacks outsider)
open Snapshot (Note Unread Unmet)

inductive Waiting
  | behind (pr : Pr)
  | replay
  | gate
  deriving DecidableEq

inductive Answer
  | unnamed (head : Sha)
  | queued (head : Sha) (why : Waiting)
  | held (head : Sha)
  | spoke (head : Sha)
  | stale (head about : Sha)
  | notEligible (lacks : List Clause)
  | stuck (why : Stuck)
  deriving DecidableEq

inductive Reply
  | answer (a : Answer)
  /-- The plan merges this pull request at `head`: `apply` makes the call, and `report` answers
  from its result. -/
  | landing (head : Sha)
  deriving DecidableEq

def aboutOf (o : Obs) : Sha :=
  match newestOwner o.words with
  | some (.ownerLand m) => m.about
  | _ => o.head

def replyFor (selected : Plan) (readStep : Obs → Step) (o : Obs) : Option Reply :=
  match o.word with
  | .none => none
  | .held => some (.answer (.held o.head))
  | .unnamed => some (.answer (.unnamed o.head))
  | .spoke => some (.answer (.spoke o.head))
  | .stale => some (.answer (.stale o.head (aboutOf o)))
  | .stands =>
    if selected = .merge o.pr o.head then some (.landing o.head)
    else
      match readStep o with
      | .stop (.stuck why) => some (.answer (.stuck why))
      | .stop _ => some (.answer (.notEligible (lacks o)))
      | .wait n => some (.answer (.queued o.head (.behind n)))
      | .awaitPush _ => some (.answer (.queued o.head .replay))
      | _ => some (.answer (.queued o.head .gate))

def reply (q : Queue) : Obs → Option Reply :=
  replyFor (plan q) (fun o => step (outsider o).1 q o)

/-- One entry per pull request whose reply is an answer, in the snapshot's order. -/
def answers (os : List Obs) : List (Pr × Answer) :=
  os.filterMap fun o =>
    match reply (queueOf os) o with
    | some (.answer a) => some (o.pr, a)
    | _ => none

/-- What `apply` acts on: the pull request and head the plan merges, and the comment whose `/land`
is the entry next. A reader places a comment's word at twice its id. -/
structure Handoff where
  pr : Pr
  head : Sha
  approval : Nat
  requiresSpec : Bool
  deriving DecidableEq

def commentId (said : Nat) : Option Nat := if said % 2 = 0 then some (said / 2) else none

def handoff (q : Queue) : Option Handoff :=
  match plan q, next q with
  | .merge p h, some (e, o) =>
    (commentId e.mark.said).map fun c =>
      ⟨p, h, c, (o.paths.map (·.any Snapshot.specPath)).getD true⟩
  | _, _ => none

def marker : String := "<!-- land-report -->"

def clauseOrder : List Clause := [.covered, .rest, .updatable, .enforced]

def clauseText : Clause → String
  | .covered => "no covering verdict"
  | .rest => "an unanswered owner comment, a missing required label or footer, or unmet author or reviewer verification requirements"
  | .updatable => "a draft or a stack"
  | .enforced => "protection"

def stuckText : Stuck → String
  | .red => "red gate"
  | .conflict => "conflict"
  | .contentChanged => "a replay that changes content"
  | .historyError => "a history error"
  | .unread => "a failed read"

def waitingText : Waiting → String
  | .behind n => s!"#{n} to land first"
  | .replay => "the replay"
  | .gate => "gate"

def Answer.lines : Answer → List String
  | .unnamed h =>
    ["This PR touches a path you keep. To approve and merge it, comment only this line:", "",
     "```", s!"/land {h}", "```"]
  | .queued h why => [s!"Queued at {h}: waiting for {waitingText why}."]
  | .held h => [s!"Held by your /hold, an edited comment or a failed read. Comment /land {h} to go on."]
  | .spoke h => [s!"Your later comment paused it. Comment /land {h} again to go on."]
  | .stale h a => [s!"{h} is new content since {a}. After its verdict, comment /land {h}."]
  | .notEligible ls =>
    [s!"Stopped: {", ".intercalate ((clauseOrder.filter ls.contains).map clauseText)}."]
  | .stuck why => [s!"Stopped: {stuckText why}."]

def Answer.line (a : Answer) : String := a.lines.headD ""

def Answer.body (a : Answer) : String := "\n".intercalate (marker :: a.lines)

def unmetText : Unmet → String
  | .footer => "a PR body without exactly one footer or with a session link"
  | .unanswered => "an unanswered owner comment"
  | .label => "a spec path without the spec-approved label"
  | .provenance => "unread provenance (provenance admission incomplete)"
  | .entry => "no provenance entry for the author (provenance admission incomplete)"
  | .author => "a recorded author that does not cover this head (provenance admission incomplete)"
  | .verdict => "verdicts short of the reviewer requirements (provenance admission incomplete)"
  | .review why => why.name

def clauseTextWith (n : Option Note) : Clause → String
  | .rest =>
    match n.map (·.unmet) with
    | some (u :: us) => ", ".intercalate ((u :: us).map unmetText)
    | _ => clauseText .rest
  | c => clauseText c

inductive Ask
  | nothing
  | wait
  | land
  deriving DecidableEq

def ask (note : Note) : Ask :=
  if note.unread.isEmpty then .land
  else
    match note.ownerWord with
    | some .stands => .nothing
    | some .held | some .spoke | some .stale | some .unnamed => .land
    | _ => .wait

def Ask.text (h : Sha) : Ask → String
  | .nothing => "The next run reads again, so no new comment is needed."
  | .wait => "The next run reads again."
  | .land => s!"Comment /land {h} to go on."

def alsoText (h : Sha) : OwnerWord → String
  | .spoke => ", and your later comment paused it"
  | .stale => s!", and {h} is new content since your /land"
  | .unnamed => ", and this PR touches a path you keep, which your /land does not approve"
  | _ => ""

def heldWhy (h : Sha) (note : Note) : String :=
  if note.unread.isEmpty || note.ownerWord == some .held then
    "Held by your /hold or an edited comment."
  else
    s!"Held at {h}: a read failed (unread {", ".intercalate (note.unread.map (·.name))}){(note.ownerWord.map (alsoText h)).getD ""}."

def Answer.linesWith (n : Option Note) : Answer → List String
  | .held h =>
    match n with
    | some note => [s!"{heldWhy h note} {(ask note).text h}"]
    | none => (Answer.held h).lines
  | .notEligible ls =>
    [s!"Stopped: {", ".intercalate ((clauseOrder.filter ls.contains).map (clauseTextWith n))}."]
  | a => a.lines

def greatest : List Nat → Option Nat
  | [] => none
  | n :: ns => some (max n ((greatest ns).getD 0))

def lands (ws : List Word) : List Nat :=
  ws.filterMap fun
    | .ownerLand m => commentId m.said
    | _ => none

def asked (o : Obs) : Option Nat := greatest (lands o.words)

def unasked (n : Option Note) : Answer → Bool
  | .held _ => n.any fun note => !note.unread.isEmpty && !note.ownerMayDecide
  | _ => false

structure Named where
  pr : Pr
  answer : Answer
  note : Option Note
  land : Option Nat

def Named.lines (x : Named) : List String := x.answer.linesWith x.note

def Named.line (x : Named) : String := x.lines.headD ""

def Named.body (x : Named) : String := "\n".intercalate (marker :: x.lines)

def namedWith (respond : Obs → Option Reply) (notes : List (Pr × Note)) (os : List Obs) : List Named :=
  os.filterMap fun o =>
    match respond o with
    | some (.answer a) =>
      if unasked (notes.lookup o.pr) a then none else some ⟨o.pr, a, notes.lookup o.pr, asked o⟩
    | _ => none

def named (notes : List (Pr × Note)) (os : List Obs) : List Named :=
  namedWith (reply (queueOf os)) notes os

def AnswersOnlyOwnerWords : Prop :=
  ∀ q o, (reply q o).isSome = true ↔ o.word ≠ .none

def LandingIsThePlannedMerge : Prop :=
  ∀ q o h, reply q o = some (.landing h) ↔
    o.word = .stands ∧ plan q = .merge o.pr o.head ∧ h = o.head

def HandoffIsThePlannedMerge : Prop :=
  ∀ q x, handoff q = some x →
    plan q = .merge x.pr x.head ∧ ∃ e o, next q = some (e, o) ∧ o.pr = x.pr ∧ o.head = x.head ∧
      e.lander = .owner ∧ e.mark.said = 2 * x.approval ∧ newestOwner o.words = some (.ownerLand e.mark) ∧
      x.requiresSpec = (o.paths.map (·.any Snapshot.specPath)).getD true

def HandoffIsTheWrittenMerge : Prop :=
  ∀ main q x, handoff q = some x → write main q = .merge x.pr x.head main

def NamedAnswersAreAnswers : Prop :=
  ∀ notes os, ∀ x ∈ named notes os,
    (x.pr, x.answer) ∈ answers os ∧ x.note = notes.lookup x.pr ∧
      ∃ o ∈ os, o.pr = x.pr ∧ x.land = asked o

def OnlyAnUnaskedReadHoldIsLeftOut : Prop :=
  ∀ notes os p a, (p, a) ∈ answers os →
    (∃ x ∈ named notes os, x.pr = p ∧ x.answer = a) ∨
      ∃ h n, a = .held h ∧ notes.lookup p = some n ∧ n.unread ≠ [] ∧ n.ownerMayDecide = false

def WithoutANoteTheLinesAreTheSame : Prop :=
  ∀ a : Answer, a.linesWith none = a.lines

def AskedIsTheOwnersNewestLand : Prop :=
  ∀ (o : Obs) c, asked o = some c →
    (∃ m, Word.ownerLand m ∈ o.words ∧ m.said = 2 * c) ∧
      ∀ m, Word.ownerLand m ∈ o.words → m.said % 2 = 0 → m.said ≤ 2 * c

def TheAskFollowsTheOwnersWord : Prop :=
  ∀ note : Note,
    (ask note = .nothing ↔ note.unread ≠ [] ∧ note.ownerWord = some .stands) ∧
    (ask note = .land ↔ note.unread = [] ∨
      note.ownerWord ∈ [some OwnerWord.held, some .spoke, some .stale, some .unnamed])

def NoNewCommentOnlyWhereTheLandStands : Prop :=
  ∀ g p r x, ask (Snapshot.note g p r x) = .nothing →
    Snapshot.complete g p r = false ∧
      ∀ g' r', Snapshot.SameWordReads g g' r r' → Snapshot.complete g' p r' = true →
        (Snapshot.obs g' p r' x).word = .stands

def AFailedReadChangesNoAnswerToTheOwnersHold : Prop :=
  ∀ (h : Sha) (note : Note), note.ownerWord = some .held →
    (Answer.held h).linesWith (some note) = (Answer.held h).linesWith (some { note with unread := [] })

theorem commentId_eq {said c : Nat} (h : commentId said = some c) : said = 2 * c := by
  unfold commentId at h
  split at h
  · cases h; omega
  · cases h

theorem namedAnswersAreAnswers : NamedAnswersAreAnswers := by
  intro notes os x hx
  simp only [named, namedWith, List.mem_filterMap] at hx
  obtain ⟨o, ho, hx⟩ := hx
  split at hx
  · next a ha =>
    split at hx
    · cases hx
    · cases hx
      refine ⟨?_, rfl, o, ho, rfl, rfl⟩
      simp only [answers, List.mem_filterMap]
      exact ⟨o, ho, by rw [ha]⟩
  · cases hx

theorem onlyAnUnaskedReadHoldIsLeftOut : OnlyAnUnaskedReadHoldIsLeftOut := by
  intro notes os p a h
  simp only [answers, List.mem_filterMap] at h
  obtain ⟨o, ho, h⟩ := h
  split at h
  · next b hb =>
    cases h
    cases hu : unasked (notes.lookup o.pr) a with
    | false =>
      refine .inl ⟨⟨o.pr, a, notes.lookup o.pr, asked o⟩, ?_, rfl, rfl⟩
      simp only [named, namedWith, List.mem_filterMap]
      exact ⟨o, ho, by rw [hb]; simp [hu]⟩
    | true =>
      right
      cases a with
      | held h' =>
        cases hn : notes.lookup o.pr with
        | none => simp [unasked, hn] at hu
        | some n =>
          simp only [unasked, hn, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
            List.isEmpty_eq_false_iff] at hu
          exact ⟨h', n, rfl, rfl, hu.1, hu.2⟩
      | _ => simp [unasked] at hu
  · cases h

theorem withoutANoteTheLinesAreTheSame : WithoutANoteTheLinesAreTheSame := by
  intro a
  have h : clauseTextWith none = clauseText := by
    funext c
    cases c <;> rfl
  cases a <;> simp [Answer.linesWith, Answer.lines, h]

theorem greatest_spec : ∀ {ns : List Nat} {c : Nat}, greatest ns = some c →
    c ∈ ns ∧ ∀ n ∈ ns, n ≤ c
  | [], _, h => by cases h
  | n :: ns, c, h => by
    simp only [greatest, Option.some.injEq] at h
    cases hn : greatest ns with
    | none =>
      have hns : ns = [] := by
        cases ns with
        | nil => rfl
        | cons a as => simp [greatest] at hn
      subst hns
      simp only [hn, Option.getD_none, Nat.max_zero] at h
      subst h
      simp
    | some d =>
      obtain ⟨hd, hmax⟩ := greatest_spec hn
      simp only [hn, Option.getD_some] at h
      subst h
      refine ⟨?_, fun k hk => ?_⟩
      · rcases Nat.le_total n d with hle | hle
        · rw [Nat.max_eq_right hle]; exact List.mem_cons_of_mem _ hd
        · rw [Nat.max_eq_left hle]; exact List.mem_cons_self
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (hmax k hk) (Nat.le_max_right ..)

theorem askedIsTheOwnersNewestLand : AskedIsTheOwnersNewestLand := by
  intro o c h
  obtain ⟨hc, hmax⟩ := greatest_spec h
  refine ⟨?_, fun m hm he => ?_⟩
  · simp only [lands, List.mem_filterMap] at hc
    obtain ⟨w, hw, hc⟩ := hc
    cases w with
    | ownerLand m => exact ⟨m, hw, commentId_eq hc⟩
    | _ => cases hc
  · have : m.said / 2 ∈ lands o.words := by
      simp only [lands, List.mem_filterMap]
      exact ⟨.ownerLand m, hm, by simp [commentId, he]⟩
    have := hmax _ this
    omega

theorem theAskFollowsTheOwnersWord : TheAskFollowsTheOwnersWord := by
  intro note
  unfold ask
  cases hu : note.unread with
  | nil => simp
  | cons u us =>
    cases hw : note.ownerWord with
    | none => simp
    | some w => cases w <;> simp

theorem noNewCommentOnlyWhereTheLandStands : NoNewCommentOnlyWhereTheLandStands := by
  intro g p r x h
  obtain ⟨hu, hw⟩ := (theAskFollowsTheOwnersWord _).1.1 h
  exact ⟨(Snapshot.everyFailedReadIsNamed g p r x).2 hu,
    Snapshot.ownerWordIsTheCompleteReadsWord g p r x _ hw⟩

theorem aFailedReadChangesNoAnswerToTheOwnersHold : AFailedReadChangesNoAnswerToTheOwnersHold := by
  intro h note hw
  simp [Answer.linesWith, heldWhy, ask, hw]

theorem answersOnlyOwnerWords : AnswersOnlyOwnerWords := by
  intro q o
  unfold reply replyFor
  cases o.word with
  | none => simp
  | held => simp
  | unnamed => simp
  | spoke => simp
  | stale => simp
  | stands =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    split
    · rfl
    · split <;> rfl

theorem landingIsThePlannedMerge : LandingIsThePlannedMerge := by
  intro q o h
  unfold reply replyFor
  constructor
  · intro hr
    cases hw : o.word with
    | none => simp [hw] at hr
    | held => simp [hw] at hr
    | unnamed => simp [hw] at hr
    | spoke => simp [hw] at hr
    | stale => simp [hw] at hr
    | stands =>
      rw [hw] at hr
      simp only at hr
      split at hr
      · next hp =>
        simp only [Option.some.injEq, Reply.landing.injEq] at hr
        exact ⟨rfl, hp, hr.symm⟩
      · split at hr <;> simp at hr
  · rintro ⟨hw, hp, rfl⟩
    simp [hw, hp]

theorem handoffIsThePlannedMerge : HandoffIsThePlannedMerge := by
  intro q x hx
  unfold handoff at hx
  split at hx
  · next p h e o' hp hn =>
    cases hc : commentId e.mark.said with
    | none => rw [hc] at hx; cases hx
    | some c =>
      rw [hc] at hx
      cases hx
      obtain ⟨e', o, hn', hpr, hh, -, -, -, -, -, -, hl, hw, -⟩ := plannedMergeIsGated q p h hp
      rw [hn] at hn'
      cases hn'
      exact ⟨hp, e, o', hn, hpr, hh.symm, hl, commentId_eq hc, hw, rfl⟩
  · cases hx

theorem handoffIsTheWrittenMerge : HandoffIsTheWrittenMerge := by
  intro main q x hx
  have hp := (handoffIsThePlannedMerge q x hx).1
  rw [plan_eq main q] at hp
  obtain ⟨m, hm⟩ := Write.plan_eq_merge hp
  rw [hm, (writtenMergeIsGated main q x.pr x.head m hm).1]

namespace Fixture

open Land.Fixture

def bareOnKept : Obs := { ownerKeptBehind with words := [.ownerLand ⟨900, "aaa", false⟩] }
def second : Obs := { ownerKeptPushed with pr := 154, words := [.ownerLand ⟨950, "ar", true⟩] }

def lineOf (q : Queue) (o : Obs) : Option String :=
  (reply q o).map fun
    | .answer a => a.line
    | .landing _ => ""

theorem aBareLandOnAKeptPathAsksForTheLine :
    reply (queueOf [bareOnKept]) bareOnKept = some (.answer (.unnamed "aaa")) ∧
      (Answer.unnamed "aaa").body =
        "<!-- land-report -->\nThis PR touches a path you keep. To approve and merge it, comment only this line:\n\n```\n/land aaa\n```" := by
  decide +kernel
theorem theApprovedGreenHeadIsLeftToApply :
    reply (queueOf [ownerKeptPushed]) ownerKeptPushed = some (.landing "ar") ∧
      handoff (queueOf [ownerKeptPushed]) = some ⟨153, "ar", 450, false⟩ ∧
      answers [ownerKeptPushed] = [] := by decide +kernel
theorem aRerunOrAPushHandsApplyNothing :
    write "m" (queueOf [{ ownerKeptPushed with gate := .cancelled }]) = .rerun 153 "ar" ∧
      handoff (queueOf [{ ownerKeptPushed with gate := .cancelled }]) = none ∧
      write "m" (queueOf [ownerKeptBehind]) = .push 153 "aaa" "ar" "m" ∧
      handoff (queueOf [ownerKeptBehind]) = none := by decide +kernel
theorem anotherLandingGoesFirst :
    lineOf (queueOf [ownerKeptPushed, second]) second =
      some "Queued at ar: waiting for #153 to land first." := by decide +kernel
theorem aBehindHeadWaitsForTheReplay :
    lineOf (queueOf [ownerKeptBehind]) ownerKeptBehind =
      some "Queued at aaa: waiting for the replay." := by decide +kernel
theorem aPushedHeadWaitsForGate :
    lineOf (queueOf [ownerKeptJustPushed]) ownerKeptJustPushed =
      some "Queued at ar: waiting for gate." := by decide +kernel
theorem aHoldIsHeld :
    lineOf (queueOf [ownerKeptHeld]) ownerKeptHeld =
      some "Held by your /hold, an edited comment or a failed read. Comment /land aaa to go on." := by
  decide +kernel
theorem aLaterCommentPausesIt :
    lineOf (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerSpoke 950] }])
      { ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerSpoke 950] } =
      some "Your later comment paused it. Comment /land ar again to go on." := by decide +kernel
theorem newContentNamesBothCommits :
    lineOf (queueOf [ownerKeptNewContent]) ownerKeptNewContent =
      some "fff is new content since aaa. After its verdict, comment /land fff." := by decide +kernel
theorem eachMissingClauseIsNamedInOrder :
    lineOf (queueOf [{ ownerKeptPushed with updatable := false, verdicts := [] }])
      { ownerKeptPushed with updatable := false, verdicts := [] } =
      some "Stopped: no covering verdict, a draft or a stack." := by decide +kernel
theorem unenforcedIsProtection :
    lineOf (queueOf [{ ownerKeptPushed with enforced := false }])
      { ownerKeptPushed with enforced := false } = some "Stopped: protection." := by decide +kernel
theorem aRedGateIsStuck :
    lineOf (queueOf [{ ownerKeptPushed with gate := .failure }])
      { ownerKeptPushed with gate := .failure } = some "Stopped: red gate." := by decide +kernel
theorem noOwnerWordNoReply :
    reply (queueOf [ownerKeptPushed, agentBehind]) agentBehind = none := by decide +kernel
theorem anOddPositionHandsNothing :
    handoff (queueOf [{ ownerKeptPushed with words := [.ownerLand ⟨901, "aaa", true⟩] }]) = none := by
  decide +kernel

theorem aSpecMergeRequiresItsLabel :
    (handoff (queueOf [{ ownerKeptPushed with paths := some ["core/Mitos/Core.lean"] }])).map
      (·.requiresSpec) = some true := by decide +kernel

def namedLines (notes : List (Pr × Note)) (os : List Obs) : List (Pr × String × Option Nat) :=
  (named notes os).map fun x => (x.pr, x.line, x.land)
def notAdmitted : Obs := { ownerKeptPushed with author := none, verdicts := [], rest := false }

theorem aFailedReadNamesTheRead :
    namedLines [(153, ⟨[.provenanceIssue, .protection], [], true, some .stands⟩)] [ownerKeptHeld] =
      [(153, "Held at aaa: a read failed (unread provenance-issue, protection). The next run reads again, so no new comment is needed.",
        some 450)] := by decide +kernel
theorem aHoldWithEveryReadIsTheOwners :
    namedLines [(153, ⟨[], [], true, some .held⟩)] [ownerKeptHeld] =
      [(153, "Held by your /hold or an edited comment. Comment /land aaa to go on.", some 450)] := by
  decide +kernel
theorem aHoldWithoutANoteKeepsTheGeneralLine :
    namedLines [] [ownerKeptHeld] =
      [(153, "Held by your /hold, an edited comment or a failed read. Comment /land aaa to go on.",
        some 450)] := by decide +kernel
theorem aReadHoldWhereTheOwnerAskedNothingIsLeftOut :
    namedLines [(153, ⟨[.provenanceIssue], [], false, some .none⟩)]
      [{ ownerKeptBehind with words := [.ownerHold 307] }] =
      [] ∧
    answers [{ ownerKeptBehind with words := [.ownerHold 307] }] = [(153, .held "aaa")] := by
  decide +kernel
theorem aReadHoldWhereTheOwnerAskedIsAnswered :
    (namedLines [(153, ⟨[.provenanceIssue], [], true, some .stands⟩)] [ownerKeptHeld]).map (·.1) =
      [153] := by decide +kernel
theorem theOwnersOwnHoldIsAnsweredWhateverTheNoteSays :
    (namedLines [(153, ⟨[], [], false, some .held⟩)] [ownerKeptHeld]).map (·.1) = [153] := by
  decide +kernel
theorem aMissingEntryIsNamed :
    namedLines [(153, ⟨[], [.entry], true, some .stands⟩)] [notAdmitted] =
      [(153, "Stopped: no covering verdict, no provenance entry for the author (provenance admission incomplete).",
        some 450)] := by decide +kernel
theorem severalUnmetPartsAreNamedInOrder :
    namedLines [(153, ⟨[], [.unanswered, .label, .verdict], true, some .stands⟩)]
      [{ ownerKeptPushed with rest := false }] =
      [(153, "Stopped: an unanswered owner comment, a spec path without the spec-approved label, verdicts short of the reviewer requirements (provenance admission incomplete).",
        some 450)] := by decide +kernel
theorem aNoteThatNamesNothingKeepsTheGeneralLine :
    namedLines [(153, ⟨[], [], true, some .stands⟩)] [{ ownerKeptPushed with rest := false }] =
      namedLines [] [{ ownerKeptPushed with rest := false }] ∧
    namedLines [] [{ ownerKeptPushed with rest := false }] =
      [(153, "Stopped: an unanswered owner comment, a missing required label or footer, or unmet author or reviewer verification requirements.",
        some 450)] := by decide +kernel
theorem aNoteForAnotherPullRequestNamesNothing :
    namedLines [(154, ⟨[.provenanceIssue], [.entry], false, none⟩)] [ownerKeptHeld] =
      namedLines [] [ownerKeptHeld] := by decide +kernel
theorem eachUnmetPartHasItsWords :
    Unmet.all.map unmetText =
      ["a PR body without exactly one footer or with a session link", "an unanswered owner comment",
       "a spec path without the spec-approved label",
       "unread provenance (provenance admission incomplete)",
       "no provenance entry for the author (provenance admission incomplete)",
       "a recorded author that does not cover this head (provenance admission incomplete)",
       "verdicts short of the reviewer requirements (provenance admission incomplete)",
       "review-route-unavailable", "review-history-unavailable", "adverse-fail-unresolved",
       "adverse-hold-unresolved", "review-receipt-pending", "owner-capture-unavailable", "owner-hold",
       "owner-command-stale-head", "creation-history-unavailable", "bound-review-unavailable",
       "independent-review-unavailable", "ambiguous-prior-review", "lineage-unresolved",
       "required-protection-pending", "exact-head-ci-pending", "exact-head-ci-failed",
       "exact-head-ci-cancelled", "exact-head-ci-skipped", "ordinary-controls-pending"] := by
  decide +kernel
theorem eachReadHasTheNameSnapshotPrints :
    Unread.all.map (·.name) = ["protection", "stacks", "provenance-issue", "comments",
      "review-comments", "reviews", "activity", "files", "checks"] := by decide +kernel
theorem theNewestLandIsTheOneAnswered :
    asked { ownerKeptBehind with
      words := [.ownerLand ownerKeptMark, .ownerHold 950, .ownerLand ⟨1000, "aaa", true⟩] } =
      some 500 ∧
    asked { ownerKeptBehind with words := [.ownerHold 950, .ownerSpoke 960] } = none ∧
    asked agentBehind = none := by decide +kernel
theorem theBodyStartsWithTheMarker :
    (named [(153, ⟨[.provenanceIssue], [], true, some .stands⟩)] [ownerKeptHeld]).map (·.body) =
      ["<!-- land-report -->\nHeld at aaa: a read failed (unread provenance-issue). The next run reads again, so no new comment is needed."] := by
  decide +kernel

def unreadWith (o : Obs) (ws : List Word) : Obs := { o with words := ws ++ [.ownerHold 1901] }
def laterComment : Obs := unreadWith ownerKeptBehind [.ownerLand ownerKeptMark, .ownerSpoke 1900]
def unreadLine (w : Option OwnerWord) (o : Obs) (unread : List Unread := [.provenanceIssue]) :
    List (Pr × String × Option Nat) :=
  namedLines [(153, ⟨unread, [], true, w⟩)] [o]

theorem aLaterCommentAndAFailedReadAreBothNamed :
    unreadLine (some .spoke) laterComment =
      [(153, "Held at aaa: a read failed (unread provenance-issue), and your later comment paused it. Comment /land aaa to go on.",
        some 450)] ∧
    unreadLine (some .spoke) laterComment [.activity] =
      [(153, "Held at aaa: a read failed (unread activity), and your later comment paused it. Comment /land aaa to go on.",
        some 450)] := by decide +kernel
theorem aFailedReadChangesNoAnswerToAHoldOrAnEdit :
    unreadLine (some .held) (unreadWith ownerKeptBehind [.ownerLand ownerKeptMark, .ownerHold 950]) =
      [(153, "Held by your /hold or an edited comment. Comment /land aaa to go on.", some 450)] ∧
    unreadLine (some .held) (unreadWith ownerKeptBehind [.ownerLand ownerKeptMark, .ownerHold 901]) =
      namedLines [(153, ⟨[], [], true, some .held⟩)] [ownerKeptHeld] := by decide +kernel
theorem newContentAndAFailedReadAreBothNamed :
    unreadLine (some .stale) (unreadWith ownerKeptNewContent [.ownerLand ownerKeptMark]) =
      [(153, "Held at fff: a read failed (unread provenance-issue), and fff is new content since your /land. Comment /land fff to go on.",
        some 450)] := by decide +kernel
theorem aBareLandOnAKeptPathAndAFailedReadAreBothNamed :
    unreadLine (some .unnamed) (unreadWith ownerKeptBehind [.ownerLand ⟨900, "aaa", false⟩]) =
      [(153, "Held at aaa: a read failed (unread provenance-issue), and this PR touches a path you keep, which your /land does not approve. Comment /land aaa to go on.",
        some 450)] := by decide +kernel
theorem withoutAWordTheAnswerOnlyNamesTheRead :
    unreadLine none laterComment [.activity] =
      [(153, "Held at aaa: a read failed (unread activity). The next run reads again.", some 450)] ∧
    unreadLine (some .none) laterComment = unreadLine none laterComment := by decide +kernel
theorem eachAskHasItsWords :
    [Ask.nothing, .wait, .land].map (·.text "aaa") =
      ["The next run reads again, so no new comment is needed.", "The next run reads again.",
       "Comment /land aaa to go on."] := by decide +kernel
theorem onlyAStandingWordAsksNothing :
    (none :: Snapshot.ownerWords.map some).map (fun w => ask ⟨[.provenanceIssue], [], true, w⟩) =
      [.wait, .wait, .land, .land, .land, .land, .nothing] := by decide +kernel

end Fixture

open Lean in
#eval show CoreM Unit from do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let fixtures := (← getEnv).constants.fold (fun acc n c =>
    if (`MitosGate.LandAnswer.Fixture).isPrefixOf n && c.isTheorem then acc.push n else acc) #[]
  if fixtures.isEmpty then throwError "no fixture theorem found"
  for n in [``answersOnlyOwnerWords, ``landingIsThePlannedMerge, ``handoffIsThePlannedMerge,
      ``handoffIsTheWrittenMerge,
      ``namedAnswersAreAnswers, ``onlyAnUnaskedReadHoldIsLeftOut, ``withoutANoteTheLinesAreTheSame,
      ``askedIsTheOwnersNewestLand, ``theAskFollowsTheOwnersWord,
      ``noNewCommentOnlyWhereTheLandStands, ``aFailedReadChangesNoAnswerToTheOwnersHold] ++
      fixtures.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.LandAnswer
