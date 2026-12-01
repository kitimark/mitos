import MitosGate.Provenance

namespace MitosGate.Provenance

open Land (Obs)

namespace Before824

def Covered (o : Obs) : Prop :=
  match o.author with
  | none => False
  | some a =>
    (match a.model with
      | .reported actual => (ModelIdentity.key a.who.provider actual).isSome
      | .absent => true) = true ∧
    (∀ v ∈ o.verdicts, o.stands v → v.result ≠ .fail ∧ v.result ≠ .hold) ∧
    ((a.model ≠ .absent ∧
      ∃ v ∈ o.verdicts, o.stands v ∧ v.result = .wordingOnly ∧ v.judge ≠ a.who) ∨
      ((∃ v ∈ o.verdicts, o.stands v ∧ v.result = .pass ∧ v.judge ≠ a.who ∧
        ModelIdentity.acceptedClaude v.judge.provider v.model = true ∧
        ModelIdentity.different a.who.provider a.model v.judge.provider v.model = true) ∧
        (o.critical = true → ∃ v ∈ o.verdicts, o.stands v ∧ v.result = .pass ∧
          v.judge ≠ a.who ∧ ModelIdentity.opus v.judge.provider v.model = true)))

instance (o : Obs) : Decidable (Covered o) := by unfold Covered; split <;> infer_instance

def highEnough : Option Effort → Bool
  | some .xhigh | some .max => true
  | _ => false

def requiresOpus (paths : Option (List String)) (labels : List String) : Bool :=
  (paths.map (·.any Land.criticalPath)).getD true || labels.contains "spec-approved"

def opusPass (x : Obs) (p : PullFact) : Bool :=
  p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .pass &&
    highEnough v.effort && ModelIdentity.opus v.identity.provider
      (v.identity.actualModel.getD "unknown") &&
    x.author.any (fun a => v.identity.who != a.who)

def sourceGuard (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  let x := withFacts o p
  (p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .wordingOnly &&
    v.identity.provider == "claude" && v.identity.actor == "root" &&
    x.author.any (fun a => a.model != .absent && v.identity.who != a.who)) ||
  ((p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .pass &&
    ModelIdentity.acceptedClaude v.identity.provider (v.identity.actualModel.getD "unknown") &&
    x.author.any (fun a => v.identity.who != a.who &&
      ModelIdentity.different a.who.provider a.model v.identity.provider
        (v.identity.actualModel.getD "unknown"))) &&
    (!requiresOpus x.paths labels || opusPass x p))

def admitted (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  decide (Covered (withFacts o p)) && sourceGuard o p labels

end Before824

private theorem coveredPreserved {o : Obs} (h : Before824.Covered o) : o.Covered := by
  cases ha : o.author with
  | none => simp [Before824.Covered, ha] at h
  | some a =>
    simp only [Before824.Covered, ha] at h
    simp only [Land.Obs.Covered, ha]
    rcases h with ⟨hk, hb, hw | ⟨⟨v, hv, hs, hr, hj, hc, hd⟩, ht⟩⟩
    · exact ⟨hk, hb, Or.inl hw⟩
    · refine ⟨hk, hb, Or.inr ⟨⟨v, hv, hs, hr, hj, ?_, hd⟩, ?_⟩⟩
      · simp [ModelIdentity.acceptedVerifier, hc]
      · intro hcrit
        obtain ⟨w, hw, hs, hr, hj, ho⟩ := ht hcrit
        exact ⟨w, hw, hs, hr, hj, by simp [ModelIdentity.criticalVerifier, ho]⟩

private theorem opusPassPreserved {x : Obs} {p : PullFact} (h : Before824.opusPass x p = true) :
    topTierPass x p = true := by
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
  simp only [Bool.and_eq_true] at he ⊢
  obtain ⟨⟨⟨⟨hs, hp⟩, heff⟩, hopus⟩, ha⟩ := he
  obtain ⟨a, ha, hj⟩ := (Option.any_eq_true _ _).mp ha
  refine ⟨⟨⟨hs, hp⟩, heff⟩, (Option.any_eq_true _ _).mpr ⟨a, ha, ?_⟩⟩
  simp [ModelIdentity.criticalVerifier, hj, hopus]

private theorem sourceGuardPreserved {o : Obs} {p : PullFact} {labels : List String}
    (h : Before824.sourceGuard o p labels = true) : sourceGuard o p labels = true := by
  simp only [Before824.sourceGuard, sourceGuard, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with hw | ⟨ho, ht⟩
  · exact Or.inl hw
  · refine Or.inr ⟨?_, ht.imp_right opusPassPreserved⟩
    obtain ⟨v, hv, he⟩ := List.any_eq_true.mp ho
    refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
    simp only [Bool.and_eq_true] at he ⊢
    obtain ⟨⟨⟨hs, hp⟩, hc⟩, ha⟩ := he
    obtain ⟨a, ha, hd⟩ := (Option.any_eq_true _ _).mp ha
    obtain ⟨hj, hd⟩ := Bool.and_eq_true_iff.mp hd
    refine ⟨⟨hs, hp⟩, (Option.any_eq_true _ _).mpr ⟨a, ha, ?_⟩⟩
    simp [VerdictFact.otherFamily, hc, hd, hj]

theorem mainAdmissionPreserved {o : Obs} {p : PullFact} {labels : List String}
    (h : Before824.admitted o p labels = true) : admitted o p labels = true := by
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (coveredPreserved (of_decide_eq_true hc)), sourceGuardPreserved hs⟩

namespace Before831

def acceptedVerifier (ap : String) (am : ModelIdentity.AuthorModel) (vp vm : String) : Bool :=
  ModelIdentity.acceptedClaude vp vm || ModelIdentity.gptForClaude ap am vp vm

def criticalVerifier (ap : String) (am : ModelIdentity.AuthorModel) (vp vm : String) : Bool :=
  ModelIdentity.opus vp vm ||
    (ModelIdentity.gptForClaude ap am vp vm && ModelIdentity.topTierGptModels.contains vm)

def Covered (o : Obs) : Prop :=
  match o.author with
  | none => False
  | some a =>
    (match a.model with
      | .reported actual => (ModelIdentity.key a.who.provider actual).isSome
      | .absent => true) = true ∧
    (∀ v ∈ o.verdicts, o.stands v → v.result ≠ .fail ∧ v.result ≠ .hold) ∧
    ((a.model ≠ .absent ∧
      ∃ v ∈ o.verdicts, o.stands v ∧ v.result = .wordingOnly ∧ v.judge ≠ a.who) ∨
      ((∃ v ∈ o.verdicts, o.stands v ∧ v.result = .pass ∧ v.judge ≠ a.who ∧
        acceptedVerifier a.who.provider a.model v.judge.provider v.model = true ∧
        ModelIdentity.different a.who.provider a.model v.judge.provider v.model = true) ∧
        (o.critical = true → ∃ v ∈ o.verdicts, o.stands v ∧ v.result = .pass ∧
          v.judge ≠ a.who ∧ criticalVerifier a.who.provider a.model v.judge.provider v.model = true)))

instance (o : Obs) : Decidable (Covered o) := by unfold Covered; split <;> infer_instance

def otherFamily (v : VerdictFact) (a : Land.Author) : Bool :=
  let m := v.identity.actualModel.getD "unknown"
  (ModelIdentity.acceptedClaude v.identity.provider m ||
    (v.effort.isSome && ModelIdentity.gptForClaude a.who.provider a.model v.identity.provider m)) &&
    ModelIdentity.different a.who.provider a.model v.identity.provider m

def topTierPass (x : Obs) (p : PullFact) : Bool :=
  p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .pass && highEnough v.effort &&
    x.author.any (fun a => v.identity.who != a.who &&
      criticalVerifier a.who.provider a.model v.identity.provider
        (v.identity.actualModel.getD "unknown"))

def sourceGuard (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  let x := withFacts o p
  (p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .wordingOnly &&
    v.identity.provider == "claude" && v.identity.actor == "root" &&
    x.author.any (fun a => a.model != .absent && v.identity.who != a.who)) ||
  ((p.verdicts.any fun v => decide (x.stands v.toLand) && v.result == .pass &&
    x.author.any (fun a => v.identity.who != a.who && otherFamily v a)) &&
    (!requiresTopTier x.paths labels || topTierPass x p))

def admitted (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  decide (Covered (withFacts o p)) && sourceGuard o p labels

def eligibleBeforeRebase (o : Obs) (p : PullFact) (labels : List String := []) : Bool :=
  o.updatable && o.enforced && admitted o p labels && o.rest

private theorem acceptedVerifierPreserved {ap am vp vm}
    (h : acceptedVerifier ap am vp vm = true) : ModelIdentity.acceptedVerifier ap am vp vm = true := by
  simp only [acceptedVerifier, ModelIdentity.acceptedVerifier, ModelIdentity.gptVerifier,
    Bool.or_eq_true] at h ⊢
  exact h.imp_right Or.inl

private theorem criticalVerifierPreserved {ap am vp vm}
    (h : criticalVerifier ap am vp vm = true) : ModelIdentity.criticalVerifier ap am vp vm = true := by
  simp only [criticalVerifier, ModelIdentity.criticalVerifier, ModelIdentity.gptVerifier,
    Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp_right fun ⟨hg, ht⟩ => ⟨Or.inl hg, ht⟩

theorem coveredPreserved {o : Obs} (h : Covered o) : o.Covered := by
  cases ha : o.author with
  | none => simp [Covered, ha] at h
  | some a =>
    simp only [Covered, Land.Obs.Covered, ha] at h ⊢
    rcases h with ⟨hk, hb, hw | ⟨⟨v, hv, hs, hr, hj, hvok, hd⟩, ht⟩⟩
    · exact ⟨hk, hb, Or.inl hw⟩
    · refine ⟨hk, hb, Or.inr ⟨⟨v, hv, hs, hr, hj, acceptedVerifierPreserved hvok, hd⟩, ?_⟩⟩
      intro hc
      obtain ⟨w, hw, hs, hr, hj, hvok⟩ := ht hc
      exact ⟨w, hw, hs, hr, hj, criticalVerifierPreserved hvok⟩

private theorem otherFamilyPreserved {v a} (h : otherFamily v a = true) :
    v.otherFamily a = true := by
  simp only [otherFamily, VerdictFact.otherFamily, ModelIdentity.gptVerifier,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨h.1.imp_right (fun ⟨he, hg⟩ => ⟨he, Or.inl hg⟩), h.2⟩

private theorem topTierPassPreserved {x p} (h : topTierPass x p = true) :
    Provenance.topTierPass x p = true := by
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
  simp only [Bool.and_eq_true] at he ⊢
  obtain ⟨a, ha, hj⟩ := (Option.any_eq_true _ _).mp he.2
  obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp hj
  exact ⟨he.1, (Option.any_eq_true _ _).mpr
    ⟨a, ha, Bool.and_eq_true_iff.mpr ⟨hg, criticalVerifierPreserved ht⟩⟩⟩

theorem sourceGuardPreserved {o p labels} (h : sourceGuard o p labels = true) :
    Provenance.sourceGuard o p labels = true := by
  simp only [sourceGuard, Provenance.sourceGuard, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with hw | ⟨ho, ht⟩
  · exact Or.inl hw
  · refine Or.inr ⟨?_, ht.imp_right topTierPassPreserved⟩
    obtain ⟨v, hv, he⟩ := List.any_eq_true.mp ho
    refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
    simp only [Bool.and_eq_true] at he ⊢
    obtain ⟨a, ha, hj⟩ := (Option.any_eq_true _ _).mp he.2
    obtain ⟨hg, hf⟩ := Bool.and_eq_true_iff.mp hj
    exact ⟨he.1, (Option.any_eq_true _ _).mpr
      ⟨a, ha, Bool.and_eq_true_iff.mpr ⟨hg, otherFamilyPreserved hf⟩⟩⟩

end Before831

theorem admissionBefore831Preserved {o : Obs} {p : PullFact} {labels : List String}
    (h : Before831.admitted o p labels = true) : admitted o p labels = true := by
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (Before831.coveredPreserved (of_decide_eq_true hc)),
      Before831.sourceGuardPreserved hs⟩

theorem eligibilityBefore831Preserved {o : Obs} {p : PullFact} {labels : List String}
    (h : Before831.eligibleBeforeRebase o p labels = true) :
    (project o p labels).eligibleBeforeRebase = true := by
  simp only [Before831.eligibleBeforeRebase, Bool.and_eq_true] at h
  have ha := admissionBefore831Preserved h.1.2
  simp only [admitted, Bool.and_eq_true] at ha
  rw [projectionEligibility]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ha.2⟩
  change (o.updatable && o.enforced && (withFacts o p).covered && o.rest) = true
  simp [h.1.1.1, h.1.1.2, ha.1, h.2]

end MitosGate.Provenance
