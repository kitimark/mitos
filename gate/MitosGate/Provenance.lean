import MitosGate.Land

namespace MitosGate.Provenance

open Land (Sha Pr Teammate Author Verdict Result Obs)

inductive Effort
  | low | medium | high | xhigh | max
  deriving DecidableEq, Repr

structure Identity where
  provider : String
  actor : String
  actualModel : Option String
  requestedModel : Option String

def Identity.who (i : Identity) : Teammate := ⟨i.provider, i.actor⟩

structure AuthorFact where
  head : Sha
  identity : Identity

structure VerdictFact where
  head : Sha
  identity : Identity
  effort : Option Effort
  result : Result
  order : Nat
  evidence : String

structure PullFact where
  number : Pr
  author : AuthorFact
  verdicts : List VerdictFact

def VerdictFact.toLand (v : VerdictFact) : Verdict :=
  ⟨v.order, v.head, v.identity.who, v.identity.actualModel.getD "unknown", v.result⟩

def authorOf (o : Obs) (p : PullFact) : Option Author := do
  unless o.carries p.author.head do none
  match p.author.identity.actualModel with
  | some actual =>
    unless (ModelIdentity.key p.author.identity.provider actual).isSome do none
    return ⟨p.author.identity.who, .reported actual⟩
  | none =>
    unless ModelIdentity.canonicalOutside p.author.identity.provider do none
    return ⟨p.author.identity.who, .absent⟩

def withFacts (o : Obs) (p : PullFact) : Obs :=
  { o with author := authorOf o p, verdicts := p.verdicts.map VerdictFact.toLand }

def highEnough : Option Effort → Bool
  | some .xhigh | some .max => true
  | _ => false

def requiresTopTier (paths : Option (List String)) (labels : List String) : Bool :=
  (paths.map (·.any Land.criticalPath)).getD true || labels.contains "spec-approved"

def VerdictFact.qualifies (v : VerdictFact) (a : Author) (critical : Bool) : Bool :=
  let m := v.identity.actualModel.getD "unknown"
  v.result == .pass && v.identity.who != a.who &&
    ModelIdentity.acceptedVerifier a.who.provider a.model v.identity.provider m &&
    ModelIdentity.independent a.who.provider a.model v.identity.provider m &&
    v.effort.isSome && (!critical || (highEnough v.effort && ModelIdentity.topTier v.identity.provider m))

def sourceGuard (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  let x := withFacts o p
  p.verdicts.any fun v => decide (x.stands v.toLand) && x.author.any fun a =>
    (v.result == .wordingOnly && v.identity.provider == "claude" && v.identity.actor == "root" &&
      a.model != .absent && v.identity.who != a.who && v.effort.isSome &&
      ModelIdentity.acceptedClaude v.identity.provider (v.identity.actualModel.getD "unknown")) ||
    v.qualifies a (requiresTopTier x.paths labels)

def admitted (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  (withFacts o p).covered && sourceGuard o p labels

def project (o : Obs) (p : PullFact) (labels : List String := []) : Obs :=
  { withFacts o p with rest := o.rest && sourceGuard o p labels }

theorem projectionPreservesEvents (o : Obs) (p : PullFact) :
    (project o p).verdicts = p.verdicts.map VerdictFact.toLand := rfl

theorem eligibleNeedsAdmission {o : Obs} {p : PullFact} {labels : List String}
    (h : (project o p labels).eligibleBeforeRebase = true) : admitted o p labels = true := by
  simp only [Land.Obs.eligibleBeforeRebase, Bool.and_eq_true] at h
  have hc : (withFacts o p).covered = true := h.1.2
  have hr : o.rest && sourceGuard o p labels = true := h.2
  exact Bool.and_eq_true_iff.mpr ⟨hc, (Bool.and_eq_true_iff.mp hr).2⟩

theorem projectionEligibility (o : Obs) (p : PullFact) (labels : List String) :
    (project o p labels).eligibleBeforeRebase =
      ((withFacts o p).eligibleBeforeRebase && sourceGuard o p labels) := by
  simp only [Land.Obs.eligibleBeforeRebase, project, withFacts, Bool.and_assoc]
  rfl

theorem highEnough_iff (effort : Option Effort) :
    highEnough effort = true ↔ effort = some .xhigh ∨ effort = some .max := by
  cases effort with
  | none => decide
  | some e => cases e <;> decide

theorem qualifies_iff {v : VerdictFact} {a : Author} {critical : Bool} :
    v.qualifies a critical = true ↔
      v.result = .pass ∧ v.identity.who ≠ a.who ∧
      ModelIdentity.acceptedVerifier a.who.provider a.model v.identity.provider
        (v.identity.actualModel.getD "unknown") = true ∧
      ModelIdentity.independent a.who.provider a.model v.identity.provider
        (v.identity.actualModel.getD "unknown") = true ∧
      v.effort.isSome = true ∧ (critical = true → highEnough v.effort = true ∧
        ModelIdentity.topTier v.identity.provider (v.identity.actualModel.getD "unknown") = true) := by
  cases critical <;> simp [VerdictFact.qualifies, and_assoc]

theorem unknownVerifierCannotQualify (v : VerdictFact) (a : Author) (critical : Bool)
    (h : v.identity.actualModel = none ∨ v.identity.actualModel = some "unknown" ∨ v.effort = none) :
    v.qualifies a critical = false := by
  rcases h with h | h | h <;>
    simp [VerdictFact.qualifies, h, ModelIdentity.unknownAcceptedVerifier]

private theorem admittedWitness {o : Obs} {p : PullFact} {labels : List String}
    (h : admitted o p labels = true) :
    ∃ v ∈ p.verdicts, (withFacts o p).stands v.toLand ∧ ∃ a, (withFacts o p).author = some a ∧
      ((v.result = .wordingOnly ∧ a.model ≠ .absent) ∨
        v.qualifies a (requiresTopTier (withFacts o p).paths labels) = true) := by
  obtain ⟨v, hv, hs⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨hs, ha⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨a, ha, he⟩ := (Option.any_eq_true _ _).mp ha
  rcases Bool.or_eq_true_iff.mp he with hw | hp
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hw
    obtain ⟨hr, _, _, hm, _⟩ := hw
    exact ⟨v, hv, of_decide_eq_true hs, a, ha, .inl ⟨hr, hm⟩⟩
  · exact ⟨v, hv, of_decide_eq_true hs, a, ha, .inr hp⟩

theorem admittedRequiredHasEffort {o : Obs} {p : PullFact} {labels : List String}
    (h : admitted o p labels = true) (hc : requiresTopTier (withFacts o p).paths labels = true)
    (hw : ∀ v ∈ p.verdicts, v.result ≠ .wordingOnly) :
    ∃ v ∈ p.verdicts, (withFacts o p).stands v.toLand ∧ ∃ a, (withFacts o p).author = some a ∧
      v.result = .pass ∧ v.identity.who ≠ a.who ∧
      ModelIdentity.independent a.who.provider a.model v.identity.provider
        (v.identity.actualModel.getD "unknown") = true ∧ highEnough v.effort = true ∧
      ModelIdentity.topTier v.identity.provider (v.identity.actualModel.getD "unknown") = true := by
  obtain ⟨v, hv, hs, a, ha, hw' | hp⟩ := admittedWitness h
  · exact (hw v hv hw'.1).elim
  · obtain ⟨hr, hj, _, hi, _, ht⟩ := qualifies_iff.mp hp
    exact ⟨v, hv, hs, a, ha, hr, hj, hi, ht hc⟩

theorem absentAuthorOf {o : Obs} {p : PullFact} (hm : p.author.identity.actualModel = none) :
    authorOf o p =
      if o.carries p.author.head && ModelIdentity.canonicalOutside p.author.identity.provider then
        some ⟨p.author.identity.who, .absent⟩ else none := by
  cases hc : o.carries p.author.head <;>
    cases hp : ModelIdentity.canonicalOutside p.author.identity.provider <;>
    simp [authorOf, hm, hc, hp]

theorem unknownAdmitted {o : Obs} {p : PullFact} {labels : List String}
    (h : admitted o p labels = true) (hm : p.author.identity.actualModel = none) :
    o.carries p.author.head = true ∧ ModelIdentity.canonicalOutside p.author.identity.provider = true ∧
    (withFacts o p).author = some ⟨p.author.identity.who, .absent⟩ ∧
    ∃ v ∈ p.verdicts, (withFacts o p).stands v.toLand ∧ v.result = .pass ∧
      v.identity.who ≠ p.author.identity.who ∧ v.identity.provider ≠ p.author.identity.provider ∧
      ∃ actual, v.identity.actualModel = some actual ∧
        ModelIdentity.acceptedClaude v.identity.provider actual = true := by
  have hc : (withFacts o p).Covered := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨a, ha, _⟩ := Land.coverIsAnotherJudgesWord _ hc
  have ha' : authorOf o p = some a := ha
  rw [absentAuthorOf hm] at ha'
  split at ha'
  · rename_i hok
    have hp := Bool.and_eq_true_iff.mp hok
    cases ha'
    have retained : (withFacts o p).author = some ⟨p.author.identity.who, .absent⟩ := ha
    refine ⟨hp.1, hp.2, retained, ?_⟩
    obtain ⟨v, hv, hs, a, hva, hword | hpass⟩ := admittedWitness h
    · rw [retained] at hva
      cases hva
      exact (hword.2 rfl).elim
    · rw [retained] at hva
      cases hva
      obtain ⟨hr, hj, hac, hi, _⟩ := qualifies_iff.mp hpass
      rw [ModelIdentity.acceptedForAbsent] at hac
      cases hm' : v.identity.actualModel with
      | none => simp [hm', ModelIdentity.unknownAcceptedClaude] at hac
      | some m =>
        exact ⟨v, hv, hs, hr, hj, (ModelIdentity.independent_iff.mp hi).1.symm,
          m, hm', by simpa [hm'] using hac⟩
  · cases ha'

theorem unknownRequiredHasEffort {o : Obs} {p : PullFact} {labels : List String}
    (h : admitted o p labels = true) (hm : p.author.identity.actualModel = none)
    (hc : requiresTopTier (withFacts o p).paths labels = true) :
    ∃ v ∈ p.verdicts, (withFacts o p).stands v.toLand ∧ v.result = .pass ∧
      v.identity.who ≠ p.author.identity.who ∧ v.identity.provider ≠ p.author.identity.provider ∧
      highEnough v.effort = true ∧ ∃ actual, v.identity.actualModel = some actual ∧
        ModelIdentity.opus v.identity.provider actual = true := by
  have retained := (unknownAdmitted h hm).2.2.1
  obtain ⟨v, hv, hs, a, ha, hword | hpass⟩ := admittedWitness h
  · rw [retained] at ha
    cases ha
    exact (hword.2 rfl).elim
  · rw [retained] at ha
    cases ha
    obtain ⟨hr, hj, hac, hi, _, ht⟩ := qualifies_iff.mp hpass
    rw [ModelIdentity.acceptedForAbsent] at hac
    have hp := ModelIdentity.acceptedNeedsClaude hac
    obtain ⟨he, ht⟩ := ht hc
    cases hm' : v.identity.actualModel with
    | none => simp [hm', ModelIdentity.unknownTopTier] at ht
    | some m =>
      exact ⟨v, hv, hs, hr, hj, (ModelIdentity.independent_iff.mp hi).1.symm,
        he, m, hm', by simpa [ModelIdentity.topTier, hp, hm'] using ht⟩

end MitosGate.Provenance
