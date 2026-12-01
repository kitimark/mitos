namespace MitosGate.ModelIdentity

inductive AuthorModel
  | reported (actual : String)
  | absent
  deriving DecidableEq, Repr

def canonicalOutside : String → Bool
  | "openai" | "google" => true
  | _ => false

inductive Key
  | opus | sonnet | haiku | fable
  | reported (provider model : String)
  deriving DecidableEq, Repr

private def family : String → Option Key
  | "opus" => some .opus
  | "sonnet" => some .sonnet
  | "haiku" => some .haiku
  | "fable" => some .fable
  | _ => none

private def version (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 2 && s.toList.all Char.isDigit &&
    (s.length == 1 || s.toList.head? != some '0')

private def date (s : String) : Bool :=
  s.length == 8 && s.toList.all Char.isDigit && s.startsWith "20" &&
    ((String.ofList (s.toList.drop 4 |>.take 2)).toNat?).any (fun n => 1 ≤ n && n ≤ 12) &&
    ((String.ofList (s.toList.drop 6)).toNat?).any (fun n => 1 ≤ n && n ≤ 31)

private def versions : List String → Bool
  | [major] => version major && major != "0"
  | [major, minor] => version major && major != "0" && (version minor || date minor)
  | [major, minor, stamp] => version major && major != "0" && version minor && date stamp
  | _ => false

private def parts : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == '-' then [] :: parts cs
    else match parts cs with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

def claudeKey (model : String) : Option Key :=
  match (parts model.toList).map String.ofList with
  | [alias] => family alias
  | "claude" :: name :: rest =>
    match family name with
    | some f => if versions rest then some f else none
    | none =>
      match rest with
      | [f, stamp] => if versions [name, stamp] then family f else none
      | [minor, f, stamp] => if versions [name, minor, stamp] then family f else none
      | _ => none
  | _ => none

def key (provider model : String) : Option Key :=
  if ["", "unknown", "inherited", "requested", "default", "?"].contains provider.toLower ||
      ["", "unknown", "inherited", "requested", "default", "?"].contains model.toLower then none
  else match claudeKey model with
    | some f => some f
    | none =>
      if provider == "claude" || ["claude", "opus", "sonnet", "haiku", "fable"].any
          (fun p => p.toList.isPrefixOf model.toLower.toList) then none
      else some (.reported provider model)

def acceptedClaude (provider model : String) : Bool :=
  provider == "claude" && (claudeKey model).isSome

def opus (provider model : String) : Bool :=
  provider == "claude" && claudeKey model == some .opus

def namesAVersion (model : String) : Bool := model.toList.any Char.isDigit

def outsideModel (provider model : String) : Bool :=
  key provider model == some (.reported provider model) && namesAVersion model

theorem outsideModel_key {p m : String} (h : outsideModel p m = true) :
    key p m = some (.reported p m) := by
  simp only [outsideModel, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem familyIsNotReported {s : String} {k : Key} (h : family s = some k) (p q : String) :
    k ≠ .reported p q := by
  intro he
  subst he
  unfold family at h
  split at h <;> simp at h

theorem claudeKeyIsNotReported {m : String} {k : Key} (h : claudeKey m = some k) (p q : String) :
    k ≠ .reported p q := by
  unfold claudeKey at h
  split at h
  · exact familyIsNotReported h p q
  · split at h
    · split at h
      · cases h; exact familyIsNotReported ‹_› p q
      · cases h
    · split at h
      · split at h
        · exact familyIsNotReported h p q
        · cases h
      · split at h
        · exact familyIsNotReported h p q
        · cases h
      · cases h
  · cases h

theorem outsideModelIsNotClaude {p m : String} (h : outsideModel p m = true) : claudeKey m = none := by
  have hk := outsideModel_key h
  cases hc : claudeKey m with
  | none => rfl
  | some f =>
    exfalso
    unfold key at hk
    split at hk
    · cases hk
    · rw [hc] at hk
      exact claudeKeyIsNotReported hc p m (Option.some.inj hk)

def different (authorProvider : String) (authorModel : AuthorModel)
    (judgeProvider judgeModel : String) : Bool :=
  match authorModel with
  | .reported actual =>
    match key authorProvider actual, key judgeProvider judgeModel with
    | some a, some v => a != v
    | _, _ => false
  | .absent => canonicalOutside authorProvider && authorProvider != judgeProvider &&
      (key judgeProvider judgeModel).isSome

def topTierGptModels : List String := ["gpt-6.2-astra"]

def knownGptModels : List String := topTierGptModels ++
  ["gpt-6.2-sol", "gpt-6.1-terra", "gpt-6.1-sol", "gpt-6-astra", "gpt-6-sol", "gpt-6-luna",
    "gpt-5.6-sol", "gpt-5.6-terra", "gpt-5.6-luna", "gpt-5.5"]

def knownGpt (provider model : String) : Bool :=
  provider == "openai" && knownGptModels.contains model

def gptForClaude (ap : String) (am : AuthorModel) (vp vm : String) : Bool :=
  match am with
  | .reported m => acceptedClaude ap m && knownGpt vp vm
  | .absent => false

def gptVerifier (ap : String) (am : AuthorModel) (vp vm : String) : Bool :=
  gptForClaude ap am vp vm ||
    match am with
    | .reported actual => knownGpt ap actual && knownGpt vp vm && actual != vm
    | .absent => false

def acceptedVerifier (ap : String) (am : AuthorModel) (vp vm : String) : Bool :=
  acceptedClaude vp vm || gptVerifier ap am vp vm

def criticalVerifier (ap : String) (am : AuthorModel) (vp vm : String) : Bool :=
  opus vp vm || (gptVerifier ap am vp vm && topTierGptModels.contains vm)

theorem reportedDifferent_eq (ap am vp vm : String) :
    different ap (.reported am) vp vm =
      (match key ap am, key vp vm with
       | some a, some v => a != v
       | _, _ => false) := rfl

theorem acceptedNeedsClaude {p m : String} (h : acceptedClaude p m = true) : p = "claude" := by
  simp only [acceptedClaude, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem differentNeedsKnown {ap am vp vm : String} (h : different ap (.reported am) vp vm = true) :
    (key ap am).isSome = true ∧ (key vp vm).isSome = true := by
  simp only [different] at h
  split at h
  · simp_all
  · cases h

theorem unknownClaudeKey : claudeKey "unknown" = none := by decide +kernel

theorem unknownAcceptedClaude (provider : String) : acceptedClaude provider "unknown" = false := by
  simp [acceptedClaude, unknownClaudeKey]

theorem unknownOpus (provider : String) : opus provider "unknown" = false := by
  simp [opus, unknownClaudeKey]

theorem gptForReportedClaude {ap am vm : String} (ha : acceptedClaude ap am = true)
    (hv : knownGpt "openai" vm = true) : acceptedVerifier ap (.reported am) "openai" vm = true := by
  simp [acceptedVerifier, gptVerifier, gptForClaude, ha, hv]

theorem openAiVerifier_iff (ap : String) (am : AuthorModel) (vm : String) :
    acceptedVerifier ap am "openai" vm = true ↔
      knownGpt "openai" vm = true ∧ ∃ actual, am = .reported actual ∧
        (acceptedClaude ap actual = true ∨ (knownGpt ap actual = true ∧ actual ≠ vm)) := by
  cases am <;> simp [acceptedVerifier, gptVerifier, gptForClaude, acceptedClaude] <;> grind

theorem gptOnGptVerifier_iff (am vm : String) :
    acceptedVerifier "openai" (.reported am) "openai" vm = true ↔
      knownGpt "openai" am = true ∧ knownGpt "openai" vm = true ∧ am ≠ vm := by
  rw [openAiVerifier_iff]
  simp [acceptedClaude]
  grind

theorem acceptedForAbsent (ap vp vm : String) :
    acceptedVerifier ap .absent vp vm = acceptedClaude vp vm := by
  simp [acceptedVerifier, gptVerifier, gptForClaude]

theorem unknownAcceptedVerifier (ap : String) (am : AuthorModel) (vp : String) :
    acceptedVerifier ap am vp "unknown" = false := by
  have h : knownGpt vp "unknown" = false := by simp [knownGpt, knownGptModels, topTierGptModels]
  cases am <;> simp [acceptedVerifier, gptVerifier, gptForClaude, unknownAcceptedClaude, h]

theorem criticalForAbsent (ap vp vm : String) :
    criticalVerifier ap .absent vp vm = opus vp vm := by simp [criticalVerifier, gptVerifier, gptForClaude]

theorem openAiTopTier_iff (ap : String) (am : AuthorModel) (vm : String) :
    criticalVerifier ap am "openai" vm = true ↔
      acceptedVerifier ap am "openai" vm = true ∧ vm ∈ topTierGptModels := by
  simp [criticalVerifier, acceptedVerifier, opus, acceptedClaude]

theorem canonicalOutsideNotClaude {p : String} (h : canonicalOutside p = true) : p ≠ "claude" := by
  intro he
  subst p
  cases h

theorem absentDifferentNeedsKnown {ap vp vm : String}
    (h : different ap .absent vp vm = true) :
    canonicalOutside ap = true ∧ ap ≠ vp ∧ (key vp vm).isSome = true := by
  simpa only [different, Bool.and_eq_true, bne_iff_ne, and_assoc] using h

theorem legacyOpusIsFullOpus : key "claude" "opus" = key "claude" "claude-opus-4-6" := by
  decide +kernel

theorem fullSonnetIsNotAnotherFamily :
    different "claude" (.reported "sonnet") "claude" "claude-sonnet-4-6" = false := by decide +kernel

theorem providerCannotBeInferred : acceptedClaude "openai" "claude-opus-4-6" = false := by
  decide +kernel

theorem unknownIsNotDifferent : different "openai" (.reported "inherited") "claude" "opus" = false := by
  decide +kernel

theorem futureVersionKeepsItsFamily :
    acceptedClaude "claude" "claude-sonnet-5-5" = true := by decide +kernel

theorem placeholderSuffixIsUnknown :
    acceptedClaude "claude" "claude-opus-4-6-latest" = false := by decide +kernel

theorem malformedClaudeAuthorIsUnknownAcrossSystems :
    key "grok" "claude-sonnet-5-5-inherited" = none := by decide +kernel

theorem bareFamilyAliasIsNotAnOpaqueAuthor : key "grok" "sonnet4.5" = none := by decide +kernel

theorem caseVariantAliasIsNotAnOpaqueAuthor : key "openai" "Opus-xhigh" = none := by decide +kernel

theorem underscoreAliasIsNotAnOpaqueAuthor : key "grok" "claude_sonnet_5_5" = none := by
  decide +kernel

theorem fableIdIsAcceptedClaude : acceptedClaude "claude" "claude-fable-5-2" = true := by
  decide +kernel

theorem fableIdKeepsItsFamily : key "claude" "claude-fable-5-2" = some .fable := by decide +kernel

theorem legacyFableIsFullFable : key "claude" "fable" = key "claude" "claude-fable-5-2" := by
  decide +kernel

theorem fableKeyIsNeverOpus {p m : String} (h : claudeKey m = some .fable) : opus p m = false := by
  simp [opus, h]

theorem fableIdIsNotOpus : opus "claude" "claude-fable-5-2" = false :=
  fableKeyIsNeverOpus (by decide +kernel)

theorem fableAndOtherFamiliesDiffer :
    ["claude-opus-5-5", "claude-sonnet-5-5", "claude-haiku-4-5", "opus", "sonnet"].all (fun m =>
      different "claude" (.reported "claude-fable-5-2") "claude" m &&
        different "claude" (.reported m) "claude" "claude-fable-5-2") = true := by decide +kernel

theorem fableKeyOrUnknown {p m : String} (h : claudeKey m = some .fable) :
    key p m = none ∨ key p m = some .fable := by
  unfold key
  rw [h]
  split <;> simp

theorem fableKeysAreOneFamily {ap am vp vm : String} (ha : claudeKey am = some .fable)
    (hv : claudeKey vm = some .fable) : different ap (.reported am) vp vm = false := by
  rcases fableKeyOrUnknown (p := ap) ha with h1 | h1 <;>
    rcases fableKeyOrUnknown (p := vp) hv with h2 | h2 <;> simp [different, h1, h2]

theorem fableDoesNotVerifyFable :
    different "claude" (.reported "claude-fable-5-2") "claude" "claude-fable-5-3" = false :=
  fableKeysAreOneFamily (by decide +kernel) (by decide +kernel)

theorem malformedFableIsUnknown :
    acceptedClaude "claude" "claude-fable-5-2-latest" = false ∧
      key "grok" "claude-fable-5-2-inherited" = none := by decide +kernel

theorem fableProviderCannotBeInferred : acceptedClaude "openai" "claude-fable-5-2" = false := by
  decide +kernel

theorem compactFableAliasIsNotAnOpaqueAuthor : key "grok" "fable5.2" = none := by decide +kernel

theorem claudeJudgeKeyIsNotReported {vm : String} {v : Key} (h : key "claude" vm = some v)
    (p q : String) : v ≠ .reported p q := by
  unfold key at h
  split at h
  · cases h
  · split at h
    · rename_i f hf
      cases h
      exact claudeKeyIsNotReported hf p q
    · simp at h

theorem outsideModelDiffersFromEveryClaudeJudge {p m vm : String} (h : outsideModel p m = true)
    (hv : (key "claude" vm).isSome = true) : different p (.reported m) "claude" vm = true := by
  rw [reportedDifferent_eq, outsideModel_key h]
  cases hk : key "claude" vm with
  | none => simp [hk] at hv
  | some v =>
    have hne := claudeJudgeKeyIsNotReported hk p m
    simpa [bne_iff_ne] using Ne.symm hne

theorem knownGptKey {m : String} (h : knownGpt "openai" m = true) :
    key "openai" m = some (.reported "openai" m) := by
  have hall : knownGptModels.all (outsideModel "openai") = true := by decide +kernel
  have hm : m ∈ knownGptModels := by simpa [knownGpt] using h
  exact outsideModel_key (List.all_eq_true.mp hall m hm)

theorem knownGptFamiliesDiffer_iff {am vm : String}
    (ha : knownGpt "openai" am = true) (hv : knownGpt "openai" vm = true) :
    different "openai" (.reported am) "openai" vm = true ↔ am ≠ vm := by
  simp [reportedDifferent_eq, knownGptKey ha, knownGptKey hv, bne_iff_ne]

theorem knownGptIndependentOfClaude {am vm : String}
    (ha : (key "claude" am).isSome = true) (hv : knownGpt "openai" vm = true) :
    different "claude" (.reported am) "openai" vm = true := by
  cases he : key "claude" am with
  | none => simp [he] at ha
  | some k =>
    simpa [reportedDifferent_eq, he, knownGptKey hv] using claudeJudgeKeyIsNotReported he "openai" vm

theorem reportedOutsideModels :
    [("cursor", "grok-4.7"), ("openai", "gpt-6.2-sol"), ("google", "gemini-3.5-pro"),
      ("cursor", "composer-1"), ("google", "gpt-oss-120b")].all
      (fun (p, m) => outsideModel p m) = true := by decide +kernel

theorem claudeIdsAreNotOutsideModels :
    [("cursor", "claude-opus-5-5"), ("google", "claude-sonnet-5-5"), ("openai", "claude-fable-5-2"),
      ("cursor", "claude-haiku-4-5"), ("google", "claude-opus-4-6-thinking")].all
      (fun (p, m) => !outsideModel p m) = true := by decide +kernel

theorem aliasesPlaceholdersAndModesAreNotOutsideModels :
    [("openai", "Opus-xhigh"), ("cursor", "sonnet4.5"), ("openai", "inherited"), ("google", "unknown"),
      ("cursor", "claude_sonnet_5_5"), ("claude", "gpt-6.2-sol"), ("cursor", "auto"),
      ("cursor", "cursor"), ("google", "antigravity"), ("google", "gemini"), ("openai", "codex"),
      ("cursor", "claude-code-2")].all
      (fun (p, m) => !outsideModel p m) = true := by decide +kernel

end MitosGate.ModelIdentity
