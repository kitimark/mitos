import MitosGate.Apps
import MitosGate.Provenance.Decode
import MitosGate.Speech.Comment

/-!
# Who authored a pull request, from the app that opened it

GitHub names the app that opened a pull request (`performed_via_github_app.slug` on its issue
route), and the app that posted each issue comment. No agent can set either for another agent.

* A pull request that the `claude` app opened takes its author from the root's record, whose
  provider must be `claude`.
* A pull request that an outside app opened takes its author from that app's newest claim: an
  unedited comment through the same app, from the owner's login or the app's own bot, holding one
  `mitos-protocol` record `{"v":1,"kind":"author","task":<this pull>,"head":<sha>,"model":<id>}`.
  The provider is the app's row and the actor its slug, so the agent chooses only the head and the
  model. A record author beside it holds. A bot app's head must be a push by that bot.
* Any other opener holds: an unread read, a hand-opened pull request, another login's pull request,
  an app outside the list.

`authorOf` then checks, as for every author, that the head carries to the current head, so a
push by anyone but the updater after the claim leaves no author until the agent claims again.
-/

namespace MitosGate.Provenance.Outside

open Land (Sha Pr)

/-- What the pull request's issue route says opened it. -/
inductive Opener
  /-- The owner's pull request, opened through this app. -/
  | app (slug : String)
  /-- The owner's pull request, with `performed_via_github_app: null`: a token that is no app's. -/
  | hand
  /-- Another login's pull request. -/
  | stranger
  /-- The read failed or is not of its route's shape. -/
  | unread
  deriving DecidableEq, Repr

/-- Everything `resolve` reads besides the record entry. -/
structure Seen where
  owner : String
  opener : Opener
  comments : List Speech.Comment
  pushes : List Carry.Push

/-- Why a pull request has no author fact. Each one holds. -/
inductive Why
  | openerUnread | hand | stranger | unknownApp
  | unrecorded | notClaude
  | recordBesideClaims | unclaimed | modelMissing | modelRefused | unwitnessed
  deriving DecidableEq, Repr

/-- The reason the hook and the snapshot print, which fits the hook's `^[a-z][a-z0-9-]{0,39}$`. -/
def Why.name : Why → String
  | .openerUnread => "opener-unread"
  | .hand => "opener-without-app"
  | .stranger => "opener-not-the-owner"
  | .unknownApp => "opener-app-unknown"
  | .unrecorded => "author-unrecorded"
  | .notClaude => "record-not-claude"
  | .recordBesideClaims => "record-beside-claims"
  | .unclaimed => "author-unclaimed"
  | .modelMissing => "claim-without-model"
  | .modelRefused => "claim-model-refused"
  | .unwitnessed => "claim-head-not-the-bots"

/-- One author claim: the comment that made it, its head, and its model as written. -/
structure Claim where
  said : Nat
  head : Sha
  model : Option String
  deriving DecidableEq, Repr

def keys : List (List Char) := ["v", "kind", "task", "head", "model"].map String.toList

/-- The author record in a fence body, for this pull request. A missing `model` is `none`. -/
def record? (pr : Pr) (cs : List Char) : Option Claim :=
  match Speech.fields? cs with
  | none => none
  | some kvs =>
    if !kvs.all (fun kv => keys.contains kv.1) then none
    else
      match Speech.get kvs "v", Speech.get kvs "kind", Speech.get kvs "task",
          Speech.sha? (Speech.get kvs "head"), Speech.get kvs "model" with
      | some (.num 1), some (.str k), some (.num t), some h, none =>
        if k == "author".toList && t == pr then some ⟨0, h, none⟩ else none
      | some (.num 1), some (.str k), some (.num t), some h, some (.str m) =>
        if k == "author".toList && t == pr then some ⟨0, h, some (String.ofList m)⟩ else none
      | _, _, _, _, _ => none

/-- A comment that is this app's claim on this pull request. -/
def claim? (owner : String) (pr : Pr) (a : Apps.App) (c : Speech.Comment) : Option Claim :=
  if c.slug != some a.slug || !a.speaksAs owner c.login || c.updated != c.created then none
  else
    match (Speech.scan (Speech.unbom c.body.toList)).protocol with
    | [(true, body)] =>
      if (Speech.scan (Speech.unbom c.body.toList)).top.any Speech.nested then none
      else (record? pr (Speech.joinLines body)).map fun cl => { cl with said := c.id }
    | _ => none

def claims (owner : String) (pr : Pr) (a : Apps.App) (cs : List Speech.Comment) : List Claim :=
  cs.filterMap (claim? owner pr a)

/-- The claim with the greatest comment id. -/
def newest : List Claim → Option Claim
  | [] => none
  | c :: cs =>
    match newest cs with
    | none => some c
    | some d => if d.said < c.said then some c else some d

/-- The claim's identity: the app's provider, its slug as actor, the claimed model. -/
def identity (a : Apps.App) (c : Claim) : Except Why Identity :=
  match c.model, a.models with
  | none, .vendor => .ok ⟨a.provider, a.slug, none, none⟩
  | none, .harness => .error .modelMissing
  | some m, _ =>
    if actualOk a.provider m && ModelIdentity.outsideModel a.provider m then
      .ok ⟨a.provider, a.slug, some m, none⟩
    else .error .modelRefused

/-- A bot app's head is the commit one of its own pushes left. An owner-account app's pushes
are the owner's on GitHub, so they witness nothing. -/
def witnessed (a : Apps.App) (pushes : List Carry.Push) (h : Sha) : Bool :=
  match a.account with
  | .owner => true
  | .bot b => pushes.any fun p => p.after == h && p.actor == b && Speech.pushLike p.kind

def claimed (s : Seen) (pr : Pr) (a : Apps.App) : Except Why AuthorFact :=
  match newest (claims s.owner pr a s.comments) with
  | none => .error .unclaimed
  | some c =>
    match identity a c with
    | .error w => .error w
    | .ok i => if witnessed a s.pushes c.head then .ok ⟨c.head, i⟩ else .error .unwitnessed

def resolve (s : Seen) (r : PullRecord) : Except Why PullFact :=
  match s.opener with
  | .unread => .error .openerUnread
  | .hand => .error .hand
  | .stranger => .error .stranger
  | .app slug =>
    if slug == Apps.claude then
      match r.author with
      | none => .error .unrecorded
      | some f => if f.identity.provider == "claude" then .ok ⟨r.number, f, r.verdicts⟩
        else .error .notClaude
    else
      match Apps.find? slug with
      | none => .error .unknownApp
      | some a =>
        if r.author.isSome then .error .recordBesideClaims
        else (claimed s r.number a).map fun f => ⟨r.number, f, r.verdicts⟩

/-! ## Statements -/

theorem mem_claims {owner : String} {pr : Pr} {a : Apps.App} {cs : List Speech.Comment} {cl : Claim} :
    cl ∈ claims owner pr a cs ↔ ∃ c ∈ cs, claim? owner pr a c = some cl := by
  simp [claims, List.mem_filterMap]

theorem newest_mem : ∀ {cs : List Claim} {c : Claim}, newest cs = some c → c ∈ cs
  | [], _, h => by cases h
  | x :: xs, c, h => by
    simp only [newest] at h
    cases hn : newest xs with
    | none => rw [hn] at h; cases h; exact List.mem_cons_self
    | some d =>
      rw [hn] at h
      simp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem _ (newest_mem hn)

theorem claim?_spec {owner : String} {pr : Pr} {a : Apps.App} {c : Speech.Comment} {cl : Claim}
    (h : claim? owner pr a c = some cl) :
    c.slug = some a.slug ∧ a.speaksAs owner c.login = true ∧ c.updated = c.created ∧
      cl.said = c.id := by
  unfold claim? at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine ⟨h1, h2, h3, ?_⟩
    split at h
    · split at h
      · cases h
      · obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
    · cases h

theorem identity_ok {a : Apps.App} {c : Claim} {i : Identity} (h : identity a c = .ok i) :
    i = ⟨a.provider, a.slug, c.model, none⟩ ∧
      (a.models = .harness → c.model.isSome = true) ∧
      ∀ m, c.model = some m → actualOk a.provider m = true ∧
        ModelIdentity.outsideModel a.provider m = true := by
  unfold identity at h
  split at h
  · rename_i hm hv
    cases h
    refine ⟨by rw [hm], fun hh => ?_, fun m hm' => ?_⟩
    · rw [hv] at hh; cases hh
    · rw [hm] at hm'; cases hm'
  · cases h
  · rename_i m hm
    split at h
    · rename_i hok
      cases h
      simp only [Bool.and_eq_true] at hok
      exact ⟨by rw [hm], fun _ => by rw [hm]; rfl, fun m' hm' => by
        rw [hm] at hm'; cases hm'; exact hok⟩
    · cases h

theorem claimed_ok {s : Seen} {pr : Pr} {a : Apps.App} {f : AuthorFact}
    (h : claimed s pr a = .ok f) :
    ∃ cl ∈ claims s.owner pr a s.comments, f.head = cl.head ∧
      f.identity = ⟨a.provider, a.slug, cl.model, none⟩ ∧
      (a.models = .harness → cl.model.isSome = true) ∧
      (∀ m, cl.model = some m → actualOk a.provider m = true ∧
        ModelIdentity.outsideModel a.provider m = true) ∧
      witnessed a s.pushes cl.head = true := by
  unfold claimed at h
  split at h
  · cases h
  · rename_i cl hn
    split at h
    · cases h
    · rename_i i hi
      split at h
      · rename_i hw
        cases h
        obtain ⟨hid, hh, hm⟩ := identity_ok hi
        exact ⟨cl, newest_mem hn, rfl, hid, hh, hm, hw⟩
      · cases h

/-- The resolved provider is the opener's: `claude` for the `claude` app, the row's otherwise. -/
theorem providerIsTheOpener {s : Seen} {r : PullRecord} {f : PullFact} (h : resolve s r = .ok f) :
    (s.opener = .app Apps.claude ∧ f.author.identity.provider = "claude") ∨
      ∃ a ∈ Apps.outside, s.opener = .app a.slug ∧ f.author.identity.provider = a.provider := by
  unfold resolve at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i slug hs
    split at h
    · rename_i hc
      split at h
      · cases h
      · split at h
        · rename_i hp
          cases h
          exact .inl ⟨by rw [hs, eq_of_beq hc], by simpa using hp⟩
        · cases h
    · split at h
      · cases h
      · rename_i a ha
        split at h
        · cases h
        · cases hcl : claimed s r.number a with
          | error e => rw [hcl] at h; cases h
          | ok af =>
            rw [hcl] at h
            cases h
            obtain ⟨cl, -, -, hid, -⟩ := claimed_ok hcl
            have hm := Apps.find?_spec ha
            exact .inr ⟨a, hm.1, by rw [hs, hm.2], by simp [hid]⟩

theorem claudeOnlyFromTheClaudeApp {s : Seen} {r : PullRecord} {f : PullFact}
    (h : resolve s r = .ok f) (hp : f.author.identity.provider = "claude") :
    s.opener = .app Apps.claude := by
  rcases providerIsTheOpener h with ⟨ho, -⟩ | ⟨a, ha, -, hpa⟩
  · exact ho
  · exact absurd (hpa.symm.trans hp) (Apps.notClaude_of_mem ha).2

/-- A non-Claude author is exactly the opener app's newest claim. The record names no author, the
claim is an unedited comment through that app from a login that speaks for it, the head and the
model are the claim's, and the provider and actor are the app's. -/
theorem outsideAuthorIsAClaim {s : Seen} {r : PullRecord} {f : PullFact}
    (h : resolve s r = .ok f) (hp : f.author.identity.provider ≠ "claude") :
    ∃ a ∈ Apps.outside, s.opener = .app a.slug ∧ r.author = none ∧ f.number = r.number ∧
      f.verdicts = r.verdicts ∧
      ∃ c ∈ s.comments, c.slug = some a.slug ∧ a.speaksAs s.owner c.login = true ∧
        c.updated = c.created ∧ ∃ cl, claim? s.owner r.number a c = some cl ∧
          f.author.head = cl.head ∧ f.author.identity = ⟨a.provider, a.slug, cl.model, none⟩ ∧
          witnessed a s.pushes cl.head = true := by
  unfold resolve at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i slug hs
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i hpc
          cases h
          exact absurd (by simpa using hpc) hp
        · cases h
    · split at h
      · cases h
      · rename_i a ha
        split at h
        · cases h
        · rename_i hr
          cases hcl : claimed s r.number a with
          | error e => rw [hcl] at h; cases h
          | ok af =>
            rw [hcl] at h
            cases h
            obtain ⟨cl, hmem, hh, hid, -, -, hw⟩ := claimed_ok hcl
            obtain ⟨c, hc, hcc⟩ := mem_claims.mp hmem
            obtain ⟨h1, h2, h3, -⟩ := claim?_spec hcc
            have hm := Apps.find?_spec ha
            refine ⟨a, hm.1, by rw [hs, hm.2], by simpa using hr, rfl, rfl, c, hc, h1, h2, h3, cl, hcc,
              hh, hid, hw⟩

/-- A non-Claude author's model, when it has one, is an outside model: never a Claude key. -/
theorem outsideModelIsNeverClaude {s : Seen} {r : PullRecord} {f : PullFact} {m : String}
    (h : resolve s r = .ok f) (hp : f.author.identity.provider ≠ "claude")
    (hm : f.author.identity.actualModel = some m) :
    ModelIdentity.outsideModel f.author.identity.provider m = true ∧
      ModelIdentity.claudeKey m = none := by
  unfold resolve at h
  split at h
  · cases h
  · cases h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · rename_i hpc
          cases h
          exact absurd (by simpa using hpc) hp
        · cases h
    · split at h
      · cases h
      · rename_i a _
        split at h
        · cases h
        · cases hcl : claimed s r.number a with
          | error e => rw [hcl] at h; cases h
          | ok af =>
            rw [hcl] at h
            cases h
            obtain ⟨cl, -, -, hid, -, hmodel, -⟩ := claimed_ok hcl
            have hcm : cl.model = some m := by simpa [hid] using hm
            have ho := (hmodel m hcm).2
            have hpv : af.identity.provider = a.provider := by simp [hid]
            exact ⟨by rw [hpv]; exact ho, ModelIdentity.outsideModelIsNotClaude ho⟩

/-- A harness app's author always names its model. -/
theorem harnessNamesItsModel {s : Seen} {r : PullRecord} {f : PullFact} {a : Apps.App}
    (h : resolve s r = .ok f) (ha : a ∈ Apps.outside) (hs : s.opener = .app a.slug)
    (hh : a.models = .harness) : f.author.identity.actualModel.isSome = true := by
  have hne : (a.slug == Apps.claude) = false := by simpa using (Apps.notClaude_of_mem ha).1
  simp only [resolve, hs, hne, Apps.find?_self a ha, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · cases hcl : claimed s r.number a with
    | error e => rw [hcl] at h; cases h
    | ok af =>
      rw [hcl] at h
      cases h
      obtain ⟨cl, -, -, hid, hmod, -⟩ := claimed_ok hcl
      simpa [hid] using hmod hh

/-- A bot app's author head is the commit one of that bot's pushes left. -/
theorem botHeadWasPushedByTheBot {s : Seen} {r : PullRecord} {f : PullFact} {a : Apps.App}
    {b : String} (h : resolve s r = .ok f) (ha : a ∈ Apps.outside) (hs : s.opener = .app a.slug)
    (hb : a.account = .bot b) :
    ∃ p ∈ s.pushes, p.after = f.author.head ∧ p.actor = b ∧ Speech.pushLike p.kind = true := by
  have hne : (a.slug == Apps.claude) = false := by simpa using (Apps.notClaude_of_mem ha).1
  simp only [resolve, hs, hne, Apps.find?_self a ha, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · cases hcl : claimed s r.number a with
    | error e => rw [hcl] at h; cases h
    | ok af =>
      rw [hcl] at h
      cases h
      obtain ⟨cl, -, hh, -, -, -, hw⟩ := claimed_ok hcl
      simp only [witnessed, hb, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := hw
      exact ⟨p, hp, by rw [h1, hh], h2, h3⟩

/-- On an outside app's pull request, a record that names an author holds, whatever the claims. -/
theorem recordBesideClaimsHolds {s : Seen} {r : PullRecord} {a : Apps.App}
    (ha : a ∈ Apps.outside) (hs : s.opener = .app a.slug) (hr : r.author.isSome = true) :
    resolve s r = .error .recordBesideClaims := by
  have hne : (a.slug == Apps.claude) = false := by simpa using (Apps.notClaude_of_mem ha).1
  simp [resolve, hs, hne, Apps.find?_self a ha, hr]

/-- Without the owner's pull request opened through a known app, nothing is an author. -/
theorem withoutAnAppNothingIsAnAuthor (s : Seen) (r : PullRecord)
    (hs : s.opener = .unread ∨ s.opener = .hand ∨ s.opener = .stranger) :
    (resolve s r).toOption = none := by
  rcases hs with hs | hs | hs <;> simp [resolve, hs, Except.toOption]

theorem unknownAppHolds (s : Seen) (r : PullRecord) {slug : String} (hs : s.opener = .app slug)
    (hc : slug ≠ Apps.claude) (hf : Apps.find? slug = none) : resolve s r = .error .unknownApp := by
  have hne : (slug == Apps.claude) = false := by simpa using hc
  simp [resolve, hs, hne, hf]

theorem claim?_otherApp {owner : String} {pr : Pr} {a : Apps.App} {c : Speech.Comment}
    (h : c.slug ≠ some a.slug) : claim? owner pr a c = none := by
  simp [claim?, h]

theorem claim?_edited {owner : String} {pr : Pr} {a : Apps.App} {c : Speech.Comment}
    (h : c.updated ≠ c.created) : claim? owner pr a c = none := by
  simp [claim?, h]

/-- Comments through any other app, or through none, are no input. -/
theorem otherAppsCannotClaim (owner : String) (pr : Pr) (a : Apps.App) (cs : List Speech.Comment) :
    claims owner pr a (cs.filter (·.slug == some a.slug)) = claims owner pr a cs := by
  unfold claims
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c.slug = some a.slug
    · rw [List.filter_cons_of_pos (by simpa using hc), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using hc), List.filterMap_cons (a := c),
        claim?_otherApp hc]
      exact ih

/-- Edited comments are no input. -/
theorem editsCannotClaim (owner : String) (pr : Pr) (a : Apps.App) (cs : List Speech.Comment) :
    claims owner pr a (cs.filter fun c => c.updated == c.created) = claims owner pr a cs := by
  unfold claims
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c.updated = c.created
    · rw [List.filter_cons_of_pos (by simpa using hc), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using hc), List.filterMap_cons (a := c),
        claim?_edited hc]
      exact ih

theorem reasonsFitTheHook :
    ([.openerUnread, .hand, .stranger, .unknownApp, .unrecorded, .notClaude, .recordBesideClaims,
      .unclaimed, .modelMissing, .modelRefused, .unwitnessed] : List Why).all (fun w =>
      0 < w.name.length && w.name.length ≤ 40 && w.name.toList.all fun c =>
        c.isLower || c.isDigit || c == '-') = true := by decide +kernel

end MitosGate.Provenance.Outside
