import MitosGate.ModelIdentity

/-!
# The GitHub Apps that open pull requests here

GitHub sets `performed_via_github_app.slug` on a pull request (its issue route) and on each issue
comment from the token that made the request, so an agent cannot set it for another agent. Every
agent here acts as the owner's login, so the slug is the only identity GitHub gives.

`claude` is the root's own app. Its pull requests take their author from the root's record, as
before. Each app in `outside` is an outside agent's: its pull requests take their author from that
app's own claim (`Provenance.Outside`). Onboarding an agent is one row in `outside`, with fixtures.
-/

namespace MitosGate.Apps

/-- The root's own app, which the root, its PR owners and its verifiers share. -/
def claude : String := "claude"

/-- The account an app posts and pushes through here. -/
inductive Account
  /-- The owner's login, as every agent here uses. GitHub then records the owner as the pusher. -/
  | owner
  /-- The app's own bot account, which GitHub also records as the pusher. -/
  | bot (login : String)
  deriving DecidableEq, Repr

/-- Which models an app's author may run, and so whether its claim may leave the model out. -/
inductive Models
  /-- Only its provider's models. A claim may leave the model out, and the author is then the
  provider's unknown model, which only a canonical outside provider admits. -/
  | vendor
  /-- Several vendors' models, Claude's among them. A claim names the model. -/
  | harness
  deriving DecidableEq, Repr

structure App where
  slug : String
  provider : String
  account : Account
  models : Models
  deriving DecidableEq, Repr

def codex : App := ⟨"chatgpt-codex-connector", "openai", .owner, .vendor⟩
def cursor : App := ⟨"cursor", "cursor", .bot "cursor[bot]", .harness⟩
def antigravity : App := ⟨"antigravity-for-github", "google", .owner, .harness⟩

def outside : List App := [codex, cursor, antigravity]

def find? (slug : String) : Option App := outside.find? (·.slug == slug)

/-- A login that speaks for the app: the owner's, or the app's own bot. -/
def App.speaksAs (a : App) (owner login : String) : Bool :=
  login == owner ||
    match a.account with
    | .bot b => login == b
    | .owner => false

/-- The row rules: distinct slugs, none of them `claude`; no outside provider is `claude`; a vendor
app's provider is canonical, so `authorOf` admits its unknown model. -/
def App.sound (a : App) : Bool :=
  a.slug != claude && a.provider != "claude" &&
    match a.models with
    | .vendor => ModelIdentity.canonicalOutside a.provider
    | .harness => true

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

theorem vendorIsCanonical {a : App} (h : a ∈ outside) (hv : a.models = .vendor) :
    ModelIdentity.canonicalOutside a.provider = true := by
  have hs := sound_of_mem h
  simp only [App.sound, hv, Bool.and_eq_true] at hs
  exact hs.2

end MitosGate.Apps
