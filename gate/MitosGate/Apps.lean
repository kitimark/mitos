import MitosGate.ModelIdentity
import MitosGate.Provenance

/-!
GitHub sets `performed_via_github_app.slug` on a pull request (its issue route) and on each issue
comment from the token that made the request. Every agent here acts as the owner's login, so the
slug is the only identity GitHub gives.
-/

namespace MitosGate.Apps

def claude : String := "claude"

inductive Account
  /-- The owner's login, as every agent here uses. GitHub then records the owner as the pusher. -/
  | owner
  /-- The app's own bot account, which GitHub also records as the pusher. -/
  | bot (login : String)
  deriving DecidableEq, Repr

inductive ModelInClaim
  | optional
  | required
  deriving DecidableEq, Repr

structure App where
  slug : String
  provider : String
  account : Account
  modelInClaim : ModelInClaim
  deriving DecidableEq, Repr

def codex : App := ⟨"chatgpt-codex-connector", "openai", .owner, .optional⟩
def cursor : App := ⟨"cursor", "cursor", .bot "cursor[bot]", .required⟩
def antigravity : App := ⟨"antigravity-for-github", "google", .owner, .required⟩

def outside : List App := [codex, cursor, antigravity]

def find? (slug : String) : Option App := outside.find? (·.slug == slug)

def App.speaksAs (a : App) (owner login : String) : Bool :=
  login == owner ||
    match a.account with
    | .bot b => login == b
    | .owner => false

def App.sound (a : App) : Bool :=
  a.slug != claude && a.provider != "claude" &&
    match a.modelInClaim with
    | .optional => ModelIdentity.canonicalOutside a.provider
    | .required => true

theorem outsideIsSound : outside.all App.sound = true := by decide +kernel

theorem slugsDistinct : (claude :: outside.map (·.slug)).Nodup := by decide +kernel

theorem find?_spec {s : String} {a : App} (h : find? s = some a) : a ∈ outside ∧ a.slug = s := by
  unfold find? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem sound_of_mem {a : App} (h : a ∈ outside) : a.sound = true :=
  List.all_eq_true.mp outsideIsSound a h

theorem notClaude_of_mem {a : App} (h : a ∈ outside) : a.slug ≠ claude ∧ a.provider ≠ "claude" := by
  have hs := sound_of_mem h
  simp only [App.sound, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  exact ⟨hs.1.1, hs.1.2⟩

theorem find?_claude : find? claude = none := by decide +kernel

theorem find?_self : ∀ a ∈ outside, find? a.slug = some a := by decide +kernel

theorem vendorIsCanonical {a : App} (h : a ∈ outside) (hv : a.modelInClaim = .optional) :
    ModelIdentity.canonicalOutside a.provider = true := by
  have hs := sound_of_mem h
  simp only [App.sound, hv, Bool.and_eq_true] at hs
  exact hs.2

theorem omittedModelIsAnAbsentAuthor {a : App} (h : a ∈ outside) (hv : a.modelInClaim = .optional)
    {o : Land.Obs} {f : Provenance.PullFact} (hp : f.author.identity.provider = a.provider)
    (hm : f.author.identity.actualModel = none) (hc : o.carries f.author.head = true) :
    Provenance.authorOf o f = some ⟨f.author.identity.who, .absent⟩ := by
  rw [Provenance.absentAuthorOf hm, hc, hp, vendorIsCanonical h hv]
  rfl

end MitosGate.Apps
