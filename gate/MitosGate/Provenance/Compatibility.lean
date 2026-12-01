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

end MitosGate.Provenance
