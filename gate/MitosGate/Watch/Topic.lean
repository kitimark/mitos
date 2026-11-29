import MitosGate.Land

namespace MitosGate.Watch

open Land (Pr)

inductive Scope
  | repo
  | items (ns : List Pr)
  deriving DecidableEq, Repr

def Scope.covers : Scope → Pr → Bool
  | .repo, _ => true
  | .items ns, p => ns.contains p

def Scope.meets : Scope → Scope → Bool
  | .repo, _ => true
  | _, .repo => true
  | .items ns, .items ms => ns.any ms.contains

inductive Kind
  | words
  | agents
  | peers
  | passed
  | failed
  | pulls
  | outside
  | alarms
  deriving DecidableEq, Repr

def Kind.every : List Kind :=
  [.words, .agents, .peers, .passed, .failed, .pulls, .outside, .alarms]

def Kind.name : Kind → String
  | .words => "words"
  | .agents => "agents"
  | .peers => "peers"
  | .passed => "passed"
  | .failed => "failed"
  | .pulls => "pulls"
  | .outside => "outside"
  | .alarms => "alarms"

def Kind.ofName? (s : String) : Option Kind := Kind.every.find? (·.name == s)

structure Kinds where
  words : Bool := false
  agents : Bool := false
  peers : Bool := false
  passed : Bool := false
  failed : Bool := false
  pulls : Bool := false
  outside : Bool := false
  alarms : Bool := false
  deriving DecidableEq, Repr

def Kinds.has (ks : Kinds) : Kind → Bool
  | .words => ks.words
  | .agents => ks.agents
  | .peers => ks.peers
  | .passed => ks.passed
  | .failed => ks.failed
  | .pulls => ks.pulls
  | .outside => ks.outside
  | .alarms => ks.alarms

def Kinds.add (ks : Kinds) : Kind → Kinds
  | .words => { ks with words := true }
  | .agents => { ks with agents := true }
  | .peers => { ks with peers := true }
  | .passed => { ks with passed := true }
  | .failed => { ks with failed := true }
  | .pulls => { ks with pulls := true }
  | .outside => { ks with outside := true }
  | .alarms => { ks with alarms := true }

def Kinds.ofList (ks : List Kind) : Kinds := ks.foldl Kinds.add {}

def Kinds.items (ks : Kinds) : List Kind := Kind.every.filter ks.has

def Kinds.everyButPeers : Kinds :=
  { words := true, agents := true, passed := true, failed := true, pulls := true, outside := true,
    alarms := true }

structure Rides where
  passed : Bool := false
  failed : Bool := false
  outside : Bool := false
  alarms : Bool := false
  deriving DecidableEq, Repr

def Rides.has (r : Rides) : Kind → Bool
  | .passed => r.passed
  | .failed => r.failed
  | .outside => r.outside
  | .alarms => r.alarms
  | .words | .agents | .peers | .pulls => false

def Rides.add? (r : Rides) : Kind → Option Rides
  | .passed => some { r with passed := true }
  | .failed => some { r with failed := true }
  | .outside => some { r with outside := true }
  | .alarms => some { r with alarms := true }
  | .words | .agents | .peers | .pulls => none

def Rides.ofKinds? (ks : List Kind) : Option Rides := ks.foldlM Rides.add? {}

def Rides.items (r : Rides) : List Kind := Kind.every.filter r.has

def Rides.byDefault : Rides := { outside := true }

structure Topic where
  hears : Kinds := Kinds.everyButPeers
  on : Scope := .repo
  deriving DecidableEq, Repr

def Topic.catchAll (t : Topic) : Bool :=
  t.on == .repo && Kind.every.all fun k => k == .peers || t.hears.has k

structure Subscription where
  topic : Topic := {}
  rides : Rides := Rides.byDefault
  deriving DecidableEq, Repr

inductive Flag
  | topics (ks : List Kind)
  | on (ns : List Pr)
  | ride (ks : List Kind)
  deriving DecidableEq, Repr

def Subscription.flags (sub : Subscription) : List Flag :=
  (if sub.topic.hears = Kinds.everyButPeers then [] else [.topics sub.topic.hears.items]) ++
  (match sub.topic.on with
    | .repo => []
    | .items ns => [.on ns]) ++
  (if sub.rides = Rides.byDefault then [] else [.ride sub.rides.items])

def Subscription.add? (sub : Subscription) : Flag → Option Subscription
  | .topics ks =>
    if ks.isEmpty then none
    else some { sub with topic := { sub.topic with hears := Kinds.ofList ks } }
  | .on ns =>
    if ns.isEmpty || !decide (ns.Pairwise (· < ·)) then none
    else some { sub with topic := { sub.topic with on := .items ns } }
  | .ride ks => (Rides.ofKinds? ks).map fun r => { sub with rides := r }

def Subscription.ofFlags? (fs : List Flag) : Option Subscription :=
  fs.foldlM Subscription.add? {}

def Subscription.canonical (sub : Subscription) : Bool :=
  sub.topic.hears != ({} : Kinds) && match sub.topic.on with
    | .repo => true
    | .items ns => !ns.isEmpty && decide (ns.Pairwise (· < ·))

def Topic.overlap (app app' : String) (t t' : Topic) : List Kind :=
  if t.on.meets t'.on && !t.catchAll && !t'.catchAll then
    Kind.every.filter fun k => t.hears.has k && t'.hears.has k &&
      (app == app' || !(k == .agents || k == .peers))
  else []

theorem Kind.mem_every (k : Kind) : k ∈ Kind.every := by
  cases k <;> simp [Kind.every]

theorem Kinds.mem_items {ks : Kinds} {k : Kind} : k ∈ ks.items ↔ ks.has k = true := by
  simp [Kinds.items, List.mem_filter, Kind.mem_every]

theorem Rides.mem_items {r : Rides} {k : Kind} : k ∈ r.items ↔ r.has k = true := by
  simp [Rides.items, List.mem_filter, Kind.mem_every]

theorem Kinds.ofList_items (ks : Kinds) : Kinds.ofList ks.items = ks := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := ks
  revert a b c d e f g h
  decide +kernel

theorem Kinds.items_ne_nil {ks : Kinds} (h : ks ≠ {}) : ks.items ≠ [] := by
  obtain ⟨a, b, c, d, e, f, g, h'⟩ := ks
  revert a b c d e f g h'
  decide +kernel

theorem Rides.ofKinds?_items (r : Rides) : Rides.ofKinds? r.items = some r := by
  obtain ⟨a, b, c, d⟩ := r
  revert a b c d
  decide +kernel

theorem Topic.catchAll_iff (t : Topic) :
    t.catchAll = true ↔ t.on = .repo ∧ ∀ k : Kind, k ≠ .peers → t.hears.has k = true := by
  simp only [Topic.catchAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true]
  refine and_congr_right fun _ => ⟨fun h k hk => (h k (Kind.mem_every k)).resolve_left hk,
    fun h k _ => ?_⟩
  by_cases hk : k = .peers
  · exact .inl hk
  · exact .inr (h k hk)

def KindNamesReadBack : Prop :=
  ∀ k : Kind, k ∈ Kind.every ∧ Kind.ofName? k.name = some k

def ACatchAllHearsEveryKindButPeers : Prop :=
  ∀ t : Topic, t.catchAll = true → t.on = .repo ∧ ∀ k : Kind, k ≠ .peers → t.hears.has k = true

def OnlyChecksAlarmsAndOutsideRide : Prop :=
  ∀ (r : Rides) (k : Kind), r.has k = true →
    k = .passed ∨ k = .failed ∨ k = .outside ∨ k = .alarms

def TheTrailerFlagsReadBack : Prop :=
  ∀ sub : Subscription, sub.canonical = true → Subscription.ofFlags? sub.flags = some sub

theorem kindNamesReadBack : KindNamesReadBack := by
  intro k
  exact ⟨Kind.mem_every k, by cases k <;> decide +kernel⟩

theorem aCatchAllHearsEveryKindButPeers : ACatchAllHearsEveryKindButPeers :=
  fun t h => (Topic.catchAll_iff t).mp h

theorem onlyChecksAlarmsAndOutsideRide : OnlyChecksAlarmsAndOutsideRide := by
  intro r k h
  cases k <;> simp_all [Rides.has]

theorem theTrailerFlagsReadBack : TheTrailerFlagsReadBack := by
  rintro ⟨⟨hears, on⟩, rides⟩ hc
  have hne : hears ≠ {} := by
    intro e
    simp [Subscription.canonical, e] at hc
  have hi : hears.items.isEmpty = false := by
    cases e : hears.items with
    | nil => exact absurd e (Kinds.items_ne_nil hne)
    | cons _ _ => rfl
  have hk := Kinds.ofList_items hears
  have hr := Rides.ofKinds?_items rides
  cases on with
  | repo =>
    by_cases h1 : hears = Kinds.everyButPeers <;> by_cases h3 : rides = Rides.byDefault <;>
      simp [Subscription.ofFlags?, Subscription.flags, Subscription.add?, h1, h3, hi, hk, hr]
  | items ns =>
    have hns : ns.isEmpty = false ∧ ns.Pairwise (· < ·) := by
      simp only [Subscription.canonical, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_true_eq] at hc
      exact hc.2
    by_cases h1 : hears = Kinds.everyButPeers <;> by_cases h3 : rides = Rides.byDefault <;>
      simp [Subscription.ofFlags?, Subscription.flags, Subscription.add?, h1, h3, hi, hk, hr, hns]

namespace Fixture

theorem theDefaultIsACatchAll :
    ({} : Subscription).topic.catchAll = true ∧ ({} : Subscription).rides = { outside := true } ∧
      ({} : Subscription).flags = [] ∧ ({} : Subscription).topic.hears.has .peers = false ∧
      ({} : Subscription).rides.has .outside = true ∧
      ({} : Subscription).rides.items = [.outside] := by
  decide +kernel

theorem wordsAndPullsCannotRide :
    Rides.ofKinds? [.failed, .words] = none ∧ Rides.ofKinds? [.pulls] = none := by
  decide +kernel

theorem rideNoneLetsNothingRide :
    (Subscription.ofFlags? [.ride []]).map (fun s => Kind.every.filter s.rides.has) = some [] ∧
      (({ rides := {} } : Subscription).flags = [.ride []]) ∧
      (Subscription.ofFlags? [.ride [.failed, .outside, .alarms]]).map (·.rides.items) =
        some [.failed, .outside, .alarms] := by
  decide +kernel

theorem aFailuresAgentsFlagsReadBack :
    ({ topic := { hears := { failed := true, alarms := true } } } : Subscription).flags =
        [.topics [.failed, .alarms]] ∧
      Subscription.ofFlags?
        ({ topic := { hears := { failed := true, alarms := true } } } : Subscription).flags =
      some { topic := { hears := { failed := true, alarms := true } } } := by
  decide +kernel

theorem aPrOwnersFlagsReadBack :
    ({ topic := { on := .items [512] } } : Subscription).flags = [.on [512]] ∧
      Subscription.ofFlags? [.on [512]] = some { topic := { on := .items [512] } } ∧
      Subscription.flags ⟨⟨{ failed := true }, .items [7]⟩, {}⟩ =
        [.topics [.failed], .on [7], .ride []] := by
  decide +kernel

theorem parsedFlagsAreCanonical :
    (Subscription.ofFlags? [.topics [.failed], .on [502, 571], .ride []]).map (·.canonical) =
        some true ∧
      Subscription.ofFlags? [.topics []] = none ∧ Subscription.ofFlags? [.on [571, 502]] = none ∧
      Subscription.ofFlags? [.on []] = none ∧ Subscription.ofFlags? [.on [502, 502]] = none ∧
      Subscription.ofFlags? [.ride [.pulls]] = none := by
  decide +kernel

theorem aWordsAgentAndAPrOwnerOverlapOnWords :
    Topic.overlap "claude" "claude" ⟨{ words := true }, .repo⟩ { on := .items [512] } = [.words] ∧
      Topic.overlap "claude" "claude" {} { hears := { words := true } } = [] ∧
      Topic.overlap "claude" "chatgpt-codex-connector" { hears := { words := true, agents := true } }
        { on := .items [512] } = [.words] ∧
      Topic.overlap "claude" "claude" { on := .items [512] } ⟨{ words := true }, .repo⟩ = [.words] ∧
      Topic.overlap "claude" "claude" { on := .items [7] } ⟨{ words := true }, .items [8]⟩ = [] ∧
      Topic.overlap "claude" "claude" { on := .items [7, 8] } ⟨{ words := true }, .items [8]⟩ =
        [.words] := by
  decide +kernel

theorem kindsAreEightWithDistinctNames :
    Kind.every.length = 8 ∧ (Kind.every.map Kind.name).Nodup ∧
      Kind.every.map Kind.name =
        ["words", "agents", "peers", "passed", "failed", "pulls", "outside", "alarms"] ∧
      Kind.ofName? "Words" = none ∧ Kind.ofName? "" = none := by
  decide +kernel

end Fixture

end MitosGate.Watch
