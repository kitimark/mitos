import Lean.CoreM
import Lean.Util.CollectAxioms
import MitosGate.Carry
import MitosGate.ModelIdentity

/-!
What is proved is the decision over a snapshot. That the snapshot says what GitHub says is the
reader's, and is not proved here.
-/

namespace MitosGate.Land

abbrev Sha := String
abbrev Pr := Nat

structure Teammate where
  provider : String
  name : String
  deriving DecidableEq

structure Push where
  byUpdater : Bool
  before : Sha
  after : Sha

inductive Result
  | pass | fail | hold | wordingOnly
  deriving DecidableEq

structure Verdict where
  said : Nat
  head : Sha
  judge : Teammate
  model : String
  result : Result

structure Author where
  who : Teammate
  model : ModelIdentity.AuthorModel

structure Mark where
  said : Nat
  about : Sha
  approves : Bool
  deriving DecidableEq

inductive Word
  | ownerLand (m : Mark)
  | ownerHold (said : Nat)
  | ownerSpoke (said : Nat)
  | agentLand (who : Teammate) (m : Mark)
  deriving DecidableEq

def Word.said : Word → Nat
  | .ownerLand m => m.said
  | .ownerHold s => s
  | .ownerSpoke s => s
  | .agentLand _ m => m.said

inductive Base
  | current | clean (replay : Sha) | conflict | mergedMain | unread
  deriving DecidableEq

inductive Gate
  | success | failure | cancelled | skipped | pending | missing
  deriving DecidableEq

structure Obs where
  pr : Pr
  updatable : Bool
  enforced : Bool
  head : Sha
  pushes : List Push
  ids : List (Sha × String)
  paths : Option (List String)
  base : Base
  gate : Gate
  author : Option Author
  verdicts : List Verdict
  delegates : List Teammate
  words : List Word
  rest : Bool

def Push.toCarry (p : Push) : Carry.Push :=
  if p.byUpdater then ⟨"", "force_push", Carry.updater, p.before, p.after⟩
  else ⟨"", "push", "", p.before, p.after⟩

def Obs.id? (o : Obs) (s : Sha) : Option String := (o.ids.find? (·.1 == s)).map (·.2)

def Obs.carries (o : Obs) (v : Sha) : Bool :=
  Carry.walk v o.head (o.pushes.map Push.toCarry) && (o.id? v).isSome && o.id? v == o.id? o.head

def rulePath (p : String) : Bool :=
  [".claude/", ".cursor/", "plan/"].any (·.isPrefixOf p) ||
  ["CLAUDE.md", "docs/process.md"].contains p

def criticalPath (p : String) : Bool :=
  ["gate/", "eval/cheats/", ".github/", "core/Mitos/Core/", "core/Challenge/"].any
    (·.isPrefixOf p) ||
  ["lean-toolchain", "lakefile.toml", "core/lakefile.toml", "lake-manifest.json",
    "core/lake-manifest.json", "core/Mitos/Core.lean",
    "core/comparator.json", "statements.lock", "models.lock"].contains p ||
  p.endsWith "/statements.lock" || p.endsWith "/models.lock"

def keptPath (p : String) : Bool := criticalPath p || rulePath p

def Obs.kept (o : Obs) : Bool := (o.paths.map (·.any keptPath)).getD true
def Obs.critical (o : Obs) : Bool := (o.paths.map (·.any criticalPath)).getD true

def Obs.stands (o : Obs) (v : Verdict) : Prop :=
  o.carries v.head = true ∧
    ∀ w ∈ o.verdicts, o.carries w.head = true → w.judge = v.judge → w.said ≤ v.said

instance (o : Obs) (v : Verdict) : Decidable (o.stands v) := by unfold Obs.stands; infer_instance

def Obs.Covered (o : Obs) : Prop :=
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

theorem reportedCovered_iff (o : Obs) (who : Teammate) (actual : String) :
    let x := { o with author := some ⟨who, .reported actual⟩ }
    x.Covered ↔
      (ModelIdentity.key who.provider actual).isSome = true ∧
      (∀ v ∈ x.verdicts, x.stands v → v.result ≠ .fail ∧ v.result ≠ .hold) ∧
      ((∃ v ∈ x.verdicts, x.stands v ∧ v.result = .wordingOnly ∧ v.judge ≠ who) ∨
        ((∃ v ∈ x.verdicts, x.stands v ∧ v.result = .pass ∧ v.judge ≠ who ∧
          ModelIdentity.acceptedClaude v.judge.provider v.model = true ∧
          (match ModelIdentity.key who.provider actual, ModelIdentity.key v.judge.provider v.model with
           | some a, some b => a != b
           | _, _ => false) = true) ∧
          (x.critical = true → ∃ v ∈ x.verdicts, x.stands v ∧ v.result = .pass ∧
            v.judge ≠ who ∧ ModelIdentity.opus v.judge.provider v.model = true))) := by
  dsimp only [Obs.Covered, ModelIdentity.different]
  constructor
  · rintro ⟨hk, hv, hw | hp⟩
    · exact ⟨hk, hv, Or.inl hw.2⟩
    · exact ⟨hk, hv, Or.inr hp⟩
  · rintro ⟨hk, hv, hw | hp⟩
    · exact ⟨hk, hv, Or.inl ⟨(by intro h; cases h), hw⟩⟩
    · exact ⟨hk, hv, Or.inr hp⟩

instance (o : Obs) : Decidable o.Covered := by unfold Obs.Covered; split <;> infer_instance

def Obs.covered (o : Obs) : Bool := decide o.Covered

def Obs.keeps (o : Obs) (r : Sha) : Bool := (o.id? r).isSome && o.id? r == o.id? o.head

def Obs.eligibleBeforeRebase (o : Obs) : Bool :=
  o.updatable && o.enforced && o.covered && o.rest

def Obs.mayMerge (o : Obs) (t : Teammate) : Bool := !o.kept && o.delegates.contains t

def Word.byOwner : Word → Bool
  | .agentLand _ _ => false
  | _ => true

def Word.decides : Word → Bool
  | .ownerLand _ | .ownerHold _ => true
  | _ => false

def newestOwner : List Word → Option Word
  | [] => none
  | w :: ws =>
    match newestOwner ws with
    | some x => if w.decides && x.said < w.said then some w else some x
    | none => if w.decides then some w else none

def spokeSince (ws : List Word) (n : Nat) : Bool :=
  ws.any fun
    | .ownerSpoke s => decide (n < s)
    | _ => false

inductive Lander
  | owner
  | agent (t : Teammate)
  deriving DecidableEq

def Lander.isOwner : Lander → Bool
  | .owner => true
  | .agent _ => false

structure Entry where
  pr : Pr
  mark : Mark
  lander : Lander
  deriving DecidableEq

def Obs.entries (o : Obs) : List Entry :=
  let agents := o.words.filterMap fun
    | .agentLand t m => if o.mayMerge t then some ⟨o.pr, m, .agent t⟩ else none
    | _ => none
  match newestOwner o.words with
  | some (.ownerHold _) => []
  | some (.ownerLand m) =>
    if (!o.kept || m.approves) && !spokeSince o.words m.said then ⟨o.pr, m, .owner⟩ :: agents
    else agents
  | _ => agents

inductive OwnerWord
  | none | held | unnamed | spoke | stale | stands
  deriving DecidableEq

def Obs.word (o : Obs) : OwnerWord :=
  match newestOwner o.words with
  | some (.ownerHold _) => .held
  | some (.ownerLand m) =>
    if o.kept && !m.approves then .unnamed
    else if spokeSince o.words m.said then .spoke
    else if !o.carries m.about then .stale
    else .stands
  | _ => .none

def Entry.valid (e : Entry) (o : Obs) : Bool :=
  o.entries.contains e && o.eligibleBeforeRebase && o.carries e.mark.about

inductive Stuck
  | conflict | contentChanged | red | historyError | unread
  deriving DecidableEq

def Obs.stuck? (o : Obs) : Option Stuck :=
  if o.gate == .failure then some .red
  else
    match o.base with
    | .conflict => some .conflict
    | .clean r => if o.keeps r then none else some .contentChanged
    | .mergedMain => some .historyError
    | .unread => some .unread
    | _ => none

abbrev Queue := List (Entry × Obs)

def queueOf (os : List Obs) : Queue := os.flatMap fun o => o.entries.map fun e => (e, o)

def landable (x : Entry × Obs) : Bool := x.1.valid x.2 && x.2.stuck?.isNone

/-! ## The place in line -/

def breaks (o : Obs) : Word → Option Nat
  | .ownerHold s => some s
  | .ownerSpoke s => some s
  | .ownerLand m => if o.carries m.about && (!o.kept || m.approves) then none else some m.said
  | .agentLand _ _ => none

def inRun (o : Obs) : Word → Option Nat
  | .ownerLand w =>
    if o.carries w.about && (!o.kept || w.approves) &&
      (o.words.filterMap (breaks o)).all (· < w.said) then some w.said else none
  | _ => none

def place (o : Obs) (m : Mark) : Nat := (o.words.filterMap (inRun o)).foldl min m.said

def placeOf (e : Entry) (o : Obs) : Nat := if e.lander.isOwner then place o e.mark else e.mark.said

def rank (e : Entry) (o : Obs) : Nat × Nat × Nat :=
  (if e.lander.isOwner then 0 else 1, if o.base == .current then 0 else 1, placeOf e o)

def before (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 < b.1) ||
    (a.1 == b.1 && (decide (a.2.1 < b.2.1) || (a.2.1 == b.2.1 && decide (a.2.2 ≤ b.2.2))))

def next : Queue → Option (Entry × Obs)
  | [] => none
  | x :: rest =>
    match next rest with
    | none => if landable x then some x else none
    | some y => if landable x && before (rank x.1 x.2) (rank y.1 y.2) then some x else some y

inductive Plan
  /-- Push the replay with `--force-with-lease=<ref>:<expect>`, if it has the tree of `replay`. -/
  | push (pr : Pr) (expect replay : Sha)
  | idle
  /-- Rebase-merge `pr` pinned to `head` (`PUT …/pulls/<pr>/merge` with `sha=<head>`): `land.yml`'s
  `apply` job makes this one call with the updater app's token, after it reads the pull request and
  its conversation again. -/
  | merge (pr : Pr) (head : Sha)
  deriving DecidableEq

/-- The one write a run of `land` makes, pinned to what the run read. `onto` is the `main` the
snapshot read, `none` when it named none, and `apply` makes no write it cannot pin. Until the agent
lane joins the plan, `land.sh` merges and re-runs for an agent's entry, so only an owner's entry is
merged or re-run here. -/
inductive Write
  /-- `git push --force-with-lease=refs/heads/<ref>:<expect> origin <replay>:refs/heads/<ref>`,
  only while `main` is `onto`. -/
  | push (pr : Pr) (expect replay : Sha) (onto : Option Sha)
  /-- `PUT …/pulls/<pr>/merge` with `merge_method=rebase` and `sha=<head>`; strict protection
  refuses a head that is no longer on `onto`'s tip. -/
  | merge (pr : Pr) (head : Sha) (onto : Option Sha)
  /-- `POST …/actions/runs/<run>/rerun-failed-jobs` for the cancelled `gate` at `head`. -/
  | rerun (pr : Pr) (head : Sha)
  | idle
  deriving DecidableEq

def write (main : Option Sha) (q : Queue) : Write :=
  match next q with
  | some (e, o) =>
    match o.base with
    | .clean r => .push o.pr o.head r main
    | .current =>
      if e.lander.isOwner then
        match o.gate with
        | .success => .merge o.pr o.head main
        | .cancelled => .rerun o.pr o.head
        | _ => .idle
      else .idle
    | _ => .idle
  | none => .idle

def Write.plan : Write → Plan
  | .push p s r _ => .push p s r
  | .merge p h _ => .merge p h
  | .rerun _ _ | .idle => .idle

def Write.pr? : Write → Option Pr
  | .push p _ _ _ | .merge p _ _ | .rerun p _ => some p
  | .idle => none

/-- The write without its pin and without a re-run, as the readers of a push or a merge name it. -/
def plan (q : Queue) : Plan := (write none q).plan

def pushed (r : Sha) (o : Obs) : Obs :=
  { o with head := r, base := .current, gate := .pending, pushes := ⟨true, o.head, r⟩ :: o.pushes }

inductive Stop
  | held | unenforced | notEligible | stuck (why : Stuck) | noEntry
  deriving DecidableEq

inductive Step
  | enter (about : Sha)
  | wait (ahead : Pr)
  | awaitPush (head : Sha)
  | awaitGate (head : Sha)   -- the one `gate`, re-run if it was cancelled
  | merge (head : Sha)       -- rebase-merge pinned to `head`
  | present (head : Sha)
  | stop (why : Stop)
  deriving DecidableEq

def step (me : Teammate) (q : Queue) (o : Obs) : Step :=
  match newestOwner o.words with
  | some (.ownerHold _) => .stop .held
  | _ =>
    if !o.enforced then .stop .unenforced
    else if !o.eligibleBeforeRebase then .stop .notEligible
    else
      match o.stuck? with
      | some why => .stop (.stuck why)
      | none =>
        if !q.any (fun x => x.2.pr == o.pr && x.1.valid o) then
          if o.mayMerge me then .enter o.head else .stop .noEntry
        else
          match next q with
          | none => .stop .notEligible
          | some (n, _) =>
            if n.pr != o.pr then .wait n.pr
            else
              match o.base, o.gate with
              | .current, .success => if o.mayMerge me then .merge o.head else .present o.head
              | .current, _ => .awaitGate o.head
              | _, _ => .awaitPush o.head

inductive Event
  | mainMoved
  | updaterPushed (pr : Pr)
  | gateDone (pr : Pr) (g : Gate)
  | botReviewed (pr : Pr)
  | conflictFound (pr : Pr)
  | landWord (pr : Pr)
  | ownerSpoke (pr : Pr)
  deriving DecidableEq

inductive Wake
  | nobody
  | lander (pr : Pr)
  | holder (pr : Pr)
  | orchestrator
  deriving DecidableEq

def wake (agentInLine ownerInLine covered : Pr → Bool) : Event → Wake
  | .mainMoved | .updaterPushed _ => .nobody
  | .gateDone p g =>
    if g == .failure then .holder p
    else if agentInLine p then .lander p
    else if ownerInLine p then (if g == .success then .nobody else .orchestrator)
    else if covered p then .nobody
    else .holder p
  | .botReviewed p => if covered p then .nobody else .holder p
  | .conflictFound p => if covered p then .holder p else .nobody
  | .landWord p => if agentInLine p || ownerInLine p then .nobody else .orchestrator
  | .ownerSpoke _ => .orchestrator

def wakeOf (os : List Obs) (e : Event) : Wake :=
  let inLine (byOwner : Bool) (p : Pr) := (queueOf os).any fun x =>
    x.2.pr == p && landable x && x.1.lander.isOwner == byOwner
  wake (inLine false) (inLine true) (fun p => os.any fun o => o.pr == p && o.covered) e

def PushOnlyNext : Prop :=
  ∀ q p s r, plan q = .push p s r →
    ∃ e o, next q = some (e, o) ∧ landable (e, o) = true ∧ o.pr = p ∧ s = o.head ∧
      o.base = .clean r ∧ o.keeps r = true

def NoEntryNoPush : Prop :=
  ∀ q p, (∀ x ∈ q, x.2.pr = p → x.1.valid x.2 = false) → ∀ s r, plan q ≠ .push p s r

def OneLandingAtATime : Prop :=
  ∀ q x, x ∈ q → landable x = true → x.2.base = .current →
    ∀ e o, next q = some (e, o) → o.base ≠ .current →
      e.lander = .owner ∧ x.1.lander ≠ .owner

def PushKeepsCover : Prop :=
  ∀ (o : Obs) (v r : Sha), o.carries v = true → o.keeps r = true → (pushed r o).carries v = true

def PushIsNotRepeated : Prop :=
  ∀ (e : Entry) (o : Obs) (r : Sha), landable (e, o) = true → o.base = .clean r →
    (∀ v ∈ o.verdicts, v.head ≠ r) →
    landable (e, pushed r o) = true ∧ (pushed r o).base = .current

def MergeIsGated : Prop :=
  ∀ me q o h, step me q o = .merge h →
    h = o.head ∧ o.base = .current ∧ o.gate = .success ∧ o.enforced = true ∧
      o.kept = false ∧ me ∈ o.delegates ∧ o.Covered

def PlannedMergeIsGated : Prop :=
  ∀ q p h, plan q = .merge p h →
    ∃ e o, next q = some (e, o) ∧ o.pr = p ∧ h = o.head ∧ o.base = .current ∧ o.gate = .success ∧
      o.enforced = true ∧ o.updatable = true ∧ o.Covered ∧ o.rest = true ∧
      e.lander = .owner ∧ newestOwner o.words = some (.ownerLand e.mark) ∧
      (∀ s, Word.ownerSpoke s ∈ o.words → s ≤ e.mark.said) ∧
      o.carries e.mark.about = true ∧ (o.kept = true → e.mark.approves = true)

def OwnerEntryIsTheirLastWord : Prop :=
  ∀ (o : Obs) (e : Entry), e ∈ o.entries → e.lander = .owner →
    e.pr = o.pr ∧ newestOwner o.words = some (.ownerLand e.mark) ∧
      (∀ s, Word.ownerSpoke s ∈ o.words → s ≤ e.mark.said) ∧
      (o.kept = true → e.mark.approves = true)

def KeptEntryIsTheOwners : Prop :=
  ∀ (o : Obs) (e : Entry), e ∈ o.entries → o.kept = true → e.lander = .owner

def OnlyLandOrHoldChangesTheWord : Prop :=
  ∀ ws : List Word, newestOwner ws = newestOwner (ws.filter (·.decides))

def WordStandsIsTheEntry : Prop :=
  ∀ o : Obs, o.word = .stands ↔ ∃ e ∈ o.entries, e.lander = .owner ∧ o.carries e.mark.about = true

def UnenforcedLandsNothing : Prop :=
  ∀ (o : Obs), o.enforced = false →
    (∀ e : Entry, e.valid o = false) ∧
      ∀ me q h, step me q o ≠ .merge h ∧ step me q o ≠ .present h

def HoldWins : Prop :=
  ∀ (o : Obs) c, newestOwner o.words = some (.ownerHold c) →
    (∀ e : Entry, e.valid o = false) ∧ ∀ me q, step me q o = .stop .held

def AgentKeepsOwnerWord : Prop :=
  ∀ ws : List Word, newestOwner ws = newestOwner (ws.filter (·.byOwner))

def OnlyMergersQueue : Prop :=
  ∀ (o : Obs) (e : Entry) (t : Teammate), e ∈ o.entries → e.lander = .agent t →
    o.kept = false ∧ t ∈ o.delegates

def StuckDoesNotBlock : Prop :=
  ∀ q : Queue, (∃ x ∈ q, landable x = true) → ∃ y, next q = some y

def NextNeverWaits : Prop :=
  ∀ me q o e g ahead, next q = some (e, g) → e.pr = o.pr → step me q o ≠ .wait ahead

/-- The order a reader lists the queue in never chooses the next pull request, while no two entries
share a place. The place is the rank's last field, so two entries that share one are a tie that
only the listing could break (`Fixture.distinctMarksDoNotOrderEqualPlaces`). Every snapshot that
`LandCli` accepts has distinct places (`DistinctIdsGiveDistinctPlaces`). -/
def NextIgnoresListingOrder : Prop :=
  ∀ q q' : Queue, q.Perm q' → (q.map fun x => placeOf x.1 x.2).Nodup → next q = next q'

/-- No two words of a snapshot share a comment id, which `LandCli` checks: then no two entries of
its queue share a place, and `NextIgnoresListingOrder` holds of it. -/
def DistinctIdsGiveDistinctPlaces : Prop :=
  ∀ os : List Obs, (os.flatMap fun o => o.words.map Word.said).Nodup →
    ((queueOf os).map fun x => placeOf x.1 x.2).Nodup

/-- R1. A repeat `/land` keeps the place: the owner's newer `/land` of the same content, added to a
pull request whose owner entry stands, leaves the place of its owner entry where it was. -/
def RepeatLandKeepsPlace : Prop :=
  ∀ (o : Obs) (e : Entry) (m : Mark), (o.words.map Word.said).Nodup →
    e ∈ o.entries → e.lander = .owner → e.valid o = true →
    o.carries m.about = true → (o.kept = true → m.approves = true) →
    (∀ w ∈ o.words, w.said < m.said) →
    ∃ e' ∈ ({ o with words := o.words ++ [.ownerLand m] } : Obs).entries,
      e'.lander = .owner ∧
        place { o with words := o.words ++ [.ownerLand m] } e'.mark = place o e.mark

/-- R1b. So, with every other pull request as it was, a repeat `/land` does not change which pull
request is next. -/
def RepeatLandKeepsNext : Prop :=
  ∀ (rest : List Obs) (o : Obs) (m : Mark), (o.words.map Word.said).Nodup →
    (∃ e ∈ o.entries, e.lander = .owner ∧ e.valid o = true) →
    o.carries m.about = true → (o.kept = true → m.approves = true) →
    (∀ w ∈ o.words, w.said < m.said) →
    (next (queueOf ({ o with words := o.words ++ [.ownerLand m] } :: rest))).map (·.2.pr) =
      (next (queueOf (o :: rest))).map (·.2.pr)

/-- R1c. First in, first out among the owner's entries on the same side of `main`'s tip: an older
place is never overtaken. -/
def NoOvertaking : Prop :=
  ∀ q (x y : Entry × Obs), x ∈ q → y ∈ q → landable x = true → landable y = true →
    x.1.lander = .owner → y.1.lander = .owner →
    (x.2.base == .current) = (y.2.base == .current) →
    placeOf x.1 x.2 < placeOf y.1 y.2 → next q ≠ some y

def QuietAfterRebase : Prop :=
  ∀ (agentInLine ownerInLine covered : Pr → Bool) (p : Pr) (g : Gate), g ≠ .failure →
    wake agentInLine ownerInLine covered .mainMoved = .nobody ∧
      wake agentInLine ownerInLine covered (.updaterPushed p) = .nobody ∧
      (covered p = true → wake agentInLine ownerInLine covered (.botReviewed p) = .nobody) ∧
      (wake agentInLine ownerInLine covered (.gateDone p g) = .lander p ↔
        agentInLine p = true) ∧
      (agentInLine p = false → ownerInLine p = false →
        (wake agentInLine ownerInLine covered (.gateDone p g) = .nobody ↔ covered p = true)) ∧
      (agentInLine p = false → ownerInLine p = true →
        (wake agentInLine ownerInLine covered (.gateDone p g) = .nobody ↔ g = .success)) ∧
      (agentInLine p = false → ownerInLine p = true → g ≠ .success →
        wake agentInLine ownerInLine covered (.gateDone p g) = .orchestrator)

def UnknownAuthorCoversNothing : Prop :=
  ∀ o : Obs, o.author = none → ¬o.Covered

def StandingFailOrHoldCoversNothing : Prop :=
  ∀ (o : Obs) (v : Verdict), v ∈ o.verdicts → o.stands v →
    (v.result = .fail ∨ v.result = .hold) → ¬o.Covered

def CoverIsAnotherJudgesWord : Prop :=
  ∀ o : Obs, o.Covered → ∃ a, o.author = some a ∧ ∃ v ∈ o.verdicts, o.stands v ∧
    v.judge ≠ a.who ∧ (v.result = .wordingOnly ∨ (v.result = .pass ∧ ModelIdentity.acceptedClaude v.judge.provider v.model = true ∧
      ModelIdentity.different a.who.provider a.model v.judge.provider v.model = true))

def CriticalCoverIsAnOpusPassOrWordingOnly : Prop :=
  ∀ o : Obs, o.Covered → o.critical = true → ∃ a, o.author = some a ∧
    ∃ v ∈ o.verdicts, o.stands v ∧ v.judge ≠ a.who ∧
      (v.result = .wordingOnly ∨ (v.result = .pass ∧ ModelIdentity.opus v.judge.provider v.model = true))

/-! ### The write: one a run, pinned, and every landable front of the owner's lane has one -/

/-- What `gate` still owes the line: a run GitHub will finish, whose end starts `land` again. -/
def owed : Gate → Bool
  | .pending | .missing => true
  | _ => false

/-- R2, for the owner's lane. If an owner's entry can land, the run writes, or the next entry is on
`main`'s tip and waits for a `gate` run that GitHub owes. A skipped `gate` is the one exception:
it stays in line (`Fixture.aSkippedGateAtTheFrontWritesNothing`), and its end wakes an agent
(`SkippedGateWakesAnAgent`). -/
def Progress : Prop :=
  ∀ main q, (∃ x ∈ q, landable x = true ∧ x.1.lander = .owner) →
    write main q ≠ .idle ∨
      ∃ e o, next q = some (e, o) ∧ e.lander = .owner ∧ o.base = .current ∧
        (owed o.gate = true ∨ o.gate = .skipped)

def SkippedGateWakesAnAgent : Prop :=
  ∀ os e o, next (queueOf os) = some (e, o) → e.lander = .owner → o.gate = .skipped →
    wakeOf os (.gateDone o.pr .skipped) = .orchestrator ∨
      wakeOf os (.gateDone o.pr .skipped) = .lander o.pr

/-- R3, and `PushOnlyNext` for the write. Every push names the `main` the run read, the head it read
and a replay that keeps the content, so the lease and the base check compare something exact. -/
def PushIsPinned : Prop :=
  ∀ main q p s r m, write main q = .push p s r m →
    m = main ∧ ∃ e o, next q = some (e, o) ∧ landable (e, o) = true ∧ o.pr = p ∧ s = o.head ∧
      o.base = .clean r ∧ o.keeps r = true

/-- `NoEntryNoPush` for the write: no push, merge or re-run names a pull request with no entry. -/
def NoEntryNoWrite : Prop :=
  ∀ main q p, (∀ x ∈ q, x.2.pr = p → x.1.valid x.2 = false) → (write main q).pr? ≠ some p

/-- `OneLandingAtATime` for the write: while an entry is on `main`'s tip, a push is written only for
an owner's entry ahead of an agent's landing. -/
def OnePushAtATime : Prop :=
  ∀ main q x, x ∈ q → landable x = true → x.2.base = .current →
    ∀ p s r m, write main q = .push p s r m →
      ∃ e o, next q = some (e, o) ∧ e.lander = .owner ∧ x.1.lander ≠ .owner

/-- `PushIsNotRepeated` for the write: once its replay is pushed, an entry is still landable, and no
write pushes it again. -/
def WrittenPushIsNotRepeated : Prop :=
  ∀ main q (e : Entry) (o : Obs) (r : Sha), landable (e, o) = true → o.base = .clean r →
    (∀ v ∈ o.verdicts, v.head ≠ r) → landable (e, pushed r o) = true ∧
      ∀ p s r' m, write main q = .push p s r' m → next q ≠ some (e, pushed r o)

/-- `PlannedMergeIsGated` for the write, pinned to the `main` the run read. -/
def WrittenMergeIsGated : Prop :=
  ∀ main q p h m, write main q = .merge p h m →
    m = main ∧ ∃ e o, next q = some (e, o) ∧ o.pr = p ∧ h = o.head ∧ o.base = .current ∧
      o.gate = .success ∧ o.enforced = true ∧ o.updatable = true ∧ o.Covered ∧ o.rest = true ∧
      e.lander = .owner ∧ newestOwner o.words = some (.ownerLand e.mark) ∧
      (∀ s, Word.ownerSpoke s ∈ o.words → s ≤ e.mark.said) ∧
      o.carries e.mark.about = true ∧ (o.kept = true → e.mark.approves = true)

def RerunIsTheFrontsCancelledGate : Prop :=
  ∀ main q p h, write main q = .rerun p h →
    ∃ e o, next q = some (e, o) ∧ landable (e, o) = true ∧ e.lander = .owner ∧ o.pr = p ∧
      h = o.head ∧ o.base = .current ∧ o.gate = .cancelled

/-- `NextIgnoresListingOrder` for the write. -/
def WriteIgnoresListingOrder : Prop :=
  ∀ main (q q' : Queue), q.Perm q' → (q.map fun x => placeOf x.1 x.2).Nodup →
    write main q = write main q'

/-- R4. A conflicting replay leaves the line and does not block it. -/
def ConflictLeavesTheLine : Prop :=
  ∀ q (x : Entry × Obs), x ∈ q → x.2.base = .conflict →
    next q ≠ some x ∧ ((∃ y ∈ q, landable y = true) → ∃ z, next q = some z ∧ z.2.base ≠ .conflict)

/-- R5. No wait cycle: in one snapshot every waiting pull request waits on the same one, and that
one waits on no pull request. -/
def NoWaitCycle : Prop :=
  ∀ me q (o o' : Obs) a b, step me q o = .wait a → o'.pr = a → step me q o' ≠ .wait b

/-- The one assumption about a push: GitHub's compare-and-swap on a ref. -/
def leasePush (live expect new : Sha) : Option Sha := if live = expect then some new else none

/-- R6. A leased push never drops a push it did not read, and of two pushes from one read only the
first lands. It is the model the executor's test pins; Lean does not prove GitHub keeps it. -/
def LeaseSerializes : Prop :=
  (∀ live expect new r, leasePush live expect new = some r → live = expect ∧ r = new) ∧
    ∀ h r1 r2, r1 ≠ h → leasePush h h r1 = some r1 ∧ leasePush r1 h r2 = none

/-- R7. Once its merge is observed, no write names that pull request: a merged pull request is
closed, so not `updatable`, or its head is already on `main`. -/
def MergeIsNotRepeated : Prop :=
  ∀ main q p, (∀ x ∈ q, x.2.pr = p → x.2.updatable = false ∨ x.2.base = .mergedMain) →
    (write main q).pr? ≠ some p

theorem next_landable {q : Queue} {x : Entry × Obs} (h : next q = some x) : landable x = true := by
  induction q generalizing x with
  | nil => simp [next] at h
  | cons y rest ih =>
    simp only [next] at h
    split at h
    · split at h
      · next hv => cases h; exact hv
      · cases h
    · next y' hr =>
      split at h
      · next hv =>
        cases h
        simp only [Bool.and_eq_true] at hv
        exact hv.1
      · cases h; exact ih hr

theorem next_mem {q : Queue} {x : Entry × Obs} (h : next q = some x) : x ∈ q := by
  induction q generalizing x with
  | nil => simp [next] at h
  | cons y rest ih =>
    simp only [next] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self
      · cases h
    · next y' hr =>
      split at h
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem _ (ih hr)

theorem stuckDoesNotBlock : StuckDoesNotBlock := by
  intro q h
  induction q with
  | nil => obtain ⟨x, hx, _⟩ := h; cases hx
  | cons y rest ih =>
    obtain ⟨x, hx, hv⟩ := h
    simp only [next]
    cases hr : next rest with
    | some y' =>
      simp only
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    | none =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, by simp [hv]⟩
      · obtain ⟨y', hy⟩ := ih ⟨x, hx, hv⟩
        rw [hr] at hy
        cases hy

theorem before_refl (a : Nat × Nat × Nat) : before a a = true := by
  simp [before]

theorem before_total (a b : Nat × Nat × Nat) : before a b = true ∨ before b a = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem before_trans {a b c : Nat × Nat × Nat} (h1 : before a b = true) (h2 : before b c = true) :
    before a c = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem next_le {q : Queue} {y : Entry × Obs} (h : next q = some y) :
    ∀ x ∈ q, landable x = true → before (rank y.1 y.2) (rank x.1 x.2) = true := by
  induction q generalizing y with
  | nil => simp [next] at h
  | cons z rest ih =>
    intro x hx hl
    simp only [next] at h
    cases hr : next rest with
    | none =>
      rw [hr] at h
      simp only at h
      split at h
      · cases h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact before_refl _
        · obtain ⟨y', hy⟩ := stuckDoesNotBlock rest ⟨x, hx, hl⟩
          rw [hr] at hy; cases hy
      · cases h
    | some y' =>
      rw [hr] at h
      simp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        rcases List.mem_cons.1 hx with rfl | hx
        · exact before_refl _
        · exact before_trans hc.2 (ih hr x hx hl)
      · next hc =>
        cases h
        rcases List.mem_cons.1 hx with rfl | hx
        · rcases before_total (rank y.1 y.2) (rank x.1 x.2) with hb | hb
          · exact hb
          · exfalso; apply hc; simp [hl, hb]
        · exact ih hr x hx hl

theorem landable_base {x : Entry × Obs} (h : landable x = true) :
    x.2.base = .current ∨ ∃ r, x.2.base = .clean r ∧ x.2.keeps r = true := by
  simp only [landable, Bool.and_eq_true, Option.isNone_iff_eq_none, Obs.stuck?] at h
  obtain ⟨_, h⟩ := h
  split at h
  · cases h
  · revert h
    cases hb : x.2.base with
    | current => intro; exact .inl rfl
    | clean r =>
      simp only
      split
      · next hk => intro; exact .inr ⟨r, rfl, hk⟩
      · intro h; cases h
    | conflict => simp
    | mergedMain => simp
    | unread => simp

theorem landable_gate {x : Entry × Obs} (h : landable x = true) : x.2.gate ≠ .failure := by
  simp only [landable, Bool.and_eq_true, Option.isNone_iff_eq_none, Obs.stuck?] at h
  intro hg
  simp [hg] at h

theorem write_cases (main : Option Sha) (q : Queue) :
    write main q = .idle ∨
      ∃ e o, next q = some (e, o) ∧ landable (e, o) = true ∧
        ((∃ r, o.base = .clean r ∧ o.keeps r = true ∧ write main q = .push o.pr o.head r main) ∨
          (o.base = .current ∧ e.lander = .owner ∧ o.gate = .success ∧
            write main q = .merge o.pr o.head main) ∨
          (o.base = .current ∧ e.lander = .owner ∧ o.gate = .cancelled ∧
            write main q = .rerun o.pr o.head)) := by
  cases hn : next q with
  | none => exact .inl (by simp [write, hn])
  | some x =>
    obtain ⟨e, o⟩ := x
    have hl := next_landable hn
    rcases landable_base hl with hb | ⟨r, hb, hk⟩
    · simp only at hb
      cases hlo : e.lander with
      | agent t => exact .inl (by simp [write, hn, hb, hlo, Lander.isOwner])
      | owner =>
        cases hg : o.gate with
        | success =>
          exact .inr ⟨e, o, rfl, hl, .inr (.inl ⟨hb, hlo, hg,
            by simp [write, hn, hb, hlo, hg, Lander.isOwner]⟩)⟩
        | cancelled =>
          exact .inr ⟨e, o, rfl, hl, .inr (.inr ⟨hb, hlo, hg,
            by simp [write, hn, hb, hlo, hg, Lander.isOwner]⟩)⟩
        | failure => exact .inl (by simp [write, hn, hb, hlo, hg, Lander.isOwner])
        | skipped => exact .inl (by simp [write, hn, hb, hlo, hg, Lander.isOwner])
        | pending => exact .inl (by simp [write, hn, hb, hlo, hg, Lander.isOwner])
        | missing => exact .inl (by simp [write, hn, hb, hlo, hg, Lander.isOwner])
    · simp only at hb hk
      exact .inr ⟨e, o, rfl, hl, .inl ⟨r, hb, hk, by simp [write, hn, hb]⟩⟩

theorem write_names {main : Option Sha} {q : Queue} {p : Pr} (h : (write main q).pr? = some p) :
    ∃ e o, next q = some (e, o) ∧ landable (e, o) = true ∧ o.pr = p := by
  rcases write_cases main q with hw | ⟨e, o, hn, hl, ⟨_, _, _, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, _, hw⟩⟩ <;>
    rw [hw] at h <;> simp only [Write.pr?, Option.some.injEq, reduceCtorEq] at h
  all_goals exact ⟨e, o, hn, hl, h⟩

theorem Write.plan_eq_push {w : Write} {p : Pr} {s r : Sha} (h : w.plan = .push p s r) :
    ∃ m, w = .push p s r m := by
  cases w with
  | push p' s' r' m =>
    simp only [Write.plan, Plan.push.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨m, rfl⟩
  | merge _ _ _ => cases h
  | rerun _ _ => cases h
  | idle => cases h

theorem Write.plan_eq_merge {w : Write} {p : Pr} {h : Sha} (hw : w.plan = .merge p h) :
    ∃ m, w = .merge p h m := by
  cases w with
  | merge p' h' m =>
    simp only [Write.plan, Plan.merge.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨m, rfl⟩
  | push _ _ _ _ => cases hw
  | rerun _ _ => cases hw
  | idle => cases hw

theorem write_of_next (main : Option Sha) {q : Queue} {e : Entry} {o : Obs}
    (hn : next q = some (e, o)) : write main q =
      match o.base with
      | .clean r => .push o.pr o.head r main
      | .current =>
        if e.lander.isOwner then
          match o.gate with
          | .success => .merge o.pr o.head main
          | .cancelled => .rerun o.pr o.head
          | _ => .idle
        else .idle
      | _ => .idle := by
  simp only [write, hn]

theorem write_of_none (main : Option Sha) {q : Queue} (hn : next q = none) :
    write main q = .idle := by
  simp only [write, hn]

/-- One decision: `main` changes only the pin, and `plan` reads the same write. -/
theorem plan_eq (main : Option Sha) (q : Queue) : plan q = (write main q).plan := by
  show (write none q).plan = (write main q).plan
  cases hn : next q with
  | none => rw [write_of_none none hn, write_of_none main hn]
  | some x =>
    obtain ⟨e, o⟩ := x
    rw [write_of_next none hn, write_of_next main hn]
    cases o.base <;> cases e.lander <;> cases o.gate <;> rfl

theorem pushIsPinned : PushIsPinned := by
  intro main q p s r m h
  rcases write_cases main q with hw | ⟨e, o, hn, hl, ⟨r', hb, hk, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, _, hw⟩⟩ <;>
    rw [hw] at h <;> cases h
  exact ⟨rfl, e, o, hn, hl, rfl, rfl, hb, hk⟩

theorem pushOnlyNext : PushOnlyNext := by
  intro q p s r h
  obtain ⟨m, hm⟩ := Write.plan_eq_push (w := write none q) h
  exact (pushIsPinned none q p s r m hm).2

theorem noEntryNoPush : NoEntryNoPush := by
  intro q p hq s r h
  obtain ⟨e, o, hn, hl, hp, _, _⟩ := pushOnlyNext q p s r h
  have := hq (e, o) (next_mem hn) hp
  simp only [landable, Bool.and_eq_true] at hl
  rw [hl.1] at this
  cases this

theorem oneLandingAtATime : OneLandingAtATime := by
  intro q x hx hl hc e o hn hb
  have h := next_le hn x hx hl
  have h1 : (rank x.1 x.2).2.1 = 0 := by simp [rank, hc]
  have h2 : (rank e o).2.1 = 1 := by simp [rank, hb]
  have h3 : (rank e o).1 = if e.lander.isOwner then 0 else 1 := rfl
  have h4 : (rank x.1 x.2).1 = if x.1.lander.isOwner then 0 else 1 := rfl
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  cases he : e.lander <;> cases hxl : x.1.lander <;>
    simp [he, hxl, Lander.isOwner] at h3 h4 ⊢ <;> omega

theorem pushed_id (r v : Sha) (o : Obs) : (pushed r o).id? v = o.id? v := rfl

theorem pushKeepsCover : PushKeepsCover := by
  intro o v r hc hk
  simp only [Obs.carries, Obs.keeps, Bool.and_eq_true, beq_iff_eq] at hc hk
  obtain ⟨⟨hw, hs⟩, he⟩ := hc
  simp only [Obs.carries, Bool.and_eq_true, beq_iff_eq, pushed_id]
  refine ⟨⟨?_, hs⟩, ?_⟩
  · show Carry.walk v r (Push.toCarry ⟨true, o.head, r⟩ :: o.pushes.map Push.toCarry) = true
    simp [Carry.walk, Push.toCarry, Carry.Push.updaterForcePush, hw]
  · show o.id? v = o.id? r
    rw [he, hk.2]

theorem pushed_carries_iff {o : Obs} {r v : Sha} (hk : o.keeps r = true) (hv : v ≠ r) :
    (pushed r o).carries v = o.carries v := by
  simp only [Obs.keeps, Bool.and_eq_true, beq_iff_eq] at hk
  have hne : (r == v) = false := by simpa using fun h : r = v => hv h.symm
  have e2 : Carry.walk v (pushed r o).head ((pushed r o).pushes.map Push.toCarry) =
      Carry.walk v o.head (o.pushes.map Push.toCarry) := by
    show Carry.walk v r (Push.toCarry ⟨true, o.head, r⟩ :: o.pushes.map Push.toCarry) = _
    simp [Carry.walk, Push.toCarry, Carry.Push.updaterForcePush, hne]
  simp only [Obs.carries, pushed_id, e2]
  show (Carry.walk v o.head (o.pushes.map Push.toCarry) && (o.id? v).isSome &&
    o.id? v == o.id? r) = _
  rw [hk.2]

theorem pushed_entries (r : Sha) (o : Obs) : (pushed r o).entries = o.entries := rfl

theorem covered_congr {o o' : Obs} (hv : o'.verdicts = o.verdicts) (ha : o'.author = o.author)
    (hp : o'.critical = o.critical)
    (hc : ∀ v ∈ o.verdicts, o'.carries v.head = o.carries v.head) : o'.Covered ↔ o.Covered := by
  have hs : ∀ v ∈ o.verdicts, (o'.stands v ↔ o.stands v) := by
    intro v hvm
    simp only [Obs.stands, hv, hc v hvm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun w hw hcw => h2 w hw (by rw [hc w hw]; exact hcw)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun w hw hcw => h2 w hw (by rw [← hc w hw]; exact hcw)⟩
  unfold Obs.Covered
  rw [ha, hv, hp]
  cases o.author with
  | none => exact Iff.rfl
  | some a =>
    constructor
    · rintro ⟨hk, h1, h2⟩
      refine ⟨hk, fun v hm h => h1 v hm ((hs v hm).2 h), ?_⟩
      rcases h2 with ⟨hreported, v, hm, h, hr⟩ | ⟨⟨v, hm, h, hr⟩, h3⟩
      · exact Or.inl ⟨hreported, v, hm, (hs v hm).1 h, hr⟩
      · refine Or.inr ⟨⟨v, hm, (hs v hm).1 h, hr⟩, fun hcr => ?_⟩
        obtain ⟨w, hwm, hw, hwr⟩ := h3 hcr
        exact ⟨w, hwm, (hs w hwm).1 hw, hwr⟩
    · rintro ⟨hk, h1, h2⟩
      refine ⟨hk, fun v hm h => h1 v hm ((hs v hm).1 h), ?_⟩
      rcases h2 with ⟨hreported, v, hm, h, hr⟩ | ⟨⟨v, hm, h, hr⟩, h3⟩
      · exact Or.inl ⟨hreported, v, hm, (hs v hm).2 h, hr⟩
      · refine Or.inr ⟨⟨v, hm, (hs v hm).2 h, hr⟩, fun hcr => ?_⟩
        obtain ⟨w, hwm, hw, hwr⟩ := h3 hcr
        exact ⟨w, hwm, (hs w hwm).2 hw, hwr⟩

theorem pushIsNotRepeated : PushIsNotRepeated := by
  intro e o r hl hb hfresh
  refine ⟨?_, rfl⟩
  have hk : o.keeps r = true := by
    have h2 := hl
    simp only [landable, Bool.and_eq_true, Option.isNone_iff_eq_none, Obs.stuck?, hb] at h2
    have h3 := h2.2
    split at h3
    · cases h3
    · split at h3
      · next hk => exact hk
      · cases h3
  simp only [landable, Bool.and_eq_true, Entry.valid, Obs.eligibleBeforeRebase,
    Option.isNone_iff_eq_none] at hl ⊢
  obtain ⟨⟨⟨hin, ⟨⟨⟨hu, hen⟩, hcov⟩, hrest⟩⟩, habout⟩, _⟩ := hl
  have hcar : ∀ v ∈ o.verdicts, (pushed r o).carries v.head = o.carries v.head :=
    fun v hv => pushed_carries_iff hk (hfresh v hv)
  refine ⟨⟨⟨by rw [pushed_entries]; exact hin, ⟨⟨⟨hu, hen⟩, ?_⟩, hrest⟩⟩, ?_⟩, ?_⟩
  · exact decide_eq_true
      ((covered_congr (o := o) (o' := pushed r o) rfl rfl rfl hcar).2 (of_decide_eq_true hcov))
  · exact pushKeepsCover o _ r habout hk
  · simp [Obs.stuck?, pushed]

theorem step_cases (me : Teammate) (q : Queue) (o : Obs) :
    (∃ c, newestOwner o.words = some (.ownerHold c) ∧ step me q o = .stop .held) ∨
    ((∀ c, newestOwner o.words ≠ some (.ownerHold c)) ∧
      ((o.enforced = false ∧ step me q o = .stop .unenforced) ∨
       (o.enforced = true ∧ o.eligibleBeforeRebase = false ∧
         step me q o = .stop .notEligible) ∨
       (o.enforced = true ∧ o.eligibleBeforeRebase = true ∧
         ∃ why, step me q o = .stop (.stuck why)) ∨
       (o.enforced = true ∧ o.eligibleBeforeRebase = true ∧ o.stuck? = none ∧
         q.any (fun x => x.2.pr == o.pr && x.1.valid o) = false ∧
         (step me q o = .enter o.head ∨ step me q o = .stop .noEntry)) ∨
       (o.enforced = true ∧ o.eligibleBeforeRebase = true ∧ o.stuck? = none ∧
         q.any (fun x => x.2.pr == o.pr && x.1.valid o) = true ∧
         (step me q o = .stop .notEligible ∨
          (∃ n g, next q = some (n, g) ∧ n.pr ≠ o.pr ∧ step me q o = .wait n.pr) ∨
          (∃ n g, next q = some (n, g) ∧ n.pr = o.pr ∧
            ((o.base = .current ∧ o.gate = .success ∧ o.mayMerge me = true ∧
                step me q o = .merge o.head) ∨
             (o.base = .current ∧ o.gate = .success ∧ o.mayMerge me = false ∧
                step me q o = .present o.head) ∨
             step me q o = .awaitGate o.head ∨ step me q o = .awaitPush o.head)))))) := by
  unfold step
  split
  · next c hc => exact Or.inl ⟨c, hc, rfl⟩
  · next hno =>
    refine Or.inr ⟨fun c hc => hno c hc, ?_⟩
    by_cases hen : o.enforced = true
    · by_cases hel : o.eligibleBeforeRebase = true
      · cases hst : o.stuck? with
        | some why => simp [hen, hel]
        | none =>
          by_cases hany : q.any (fun x => x.2.pr == o.pr && x.1.valid o) = true
          · right; right; right; right
            refine ⟨hen, hel, rfl, hany, ?_⟩
            simp only [hen, hel, hany]
            cases hn : next q with
            | none => simp
            | some y =>
              obtain ⟨n, g⟩ := y
              by_cases hpr : n.pr = o.pr
              · right; right
                refine ⟨n, g, rfl, hpr, ?_⟩
                cases hb : o.base <;> cases hg : o.gate <;>
                  by_cases hm : o.mayMerge me = true <;> simp [hpr, hm]
              · right; left
                exact ⟨n, g, rfl, hpr, by simp [hpr]⟩
          · right; right; right; left
            have hany' : q.any (fun x => x.2.pr == o.pr && x.1.valid o) = false := by
              simpa using hany
            refine ⟨hen, hel, rfl, hany', ?_⟩
            simp only [hen, hel, hany']
            by_cases hm : o.mayMerge me = true <;> simp [hm]
      · have hel' : o.eligibleBeforeRebase = false := by simpa using hel
        right; left
        exact ⟨hen, hel', by simp [hen, hel']⟩
    · have hen' : o.enforced = false := by simpa using hen
      left
      exact ⟨hen', by simp [hen']⟩

theorem entries_agent {o : Obs} {e : Entry}
    (he : e ∈ o.words.filterMap (fun
      | .agentLand t m => if o.mayMerge t then some (⟨o.pr, m, .agent t⟩ : Entry) else none
      | _ => none)) : ∃ t, e.lander = .agent t ∧ o.mayMerge t = true := by
  simp only [List.mem_filterMap] at he
  obtain ⟨w, _, hw⟩ := he
  cases w with
  | agentLand t m =>
    simp only at hw
    split at hw
    · next hm => cases hw; exact ⟨t, rfl, hm⟩
    · cases hw
  | ownerLand m => cases hw
  | ownerHold c => cases hw
  | ownerSpoke c => cases hw

theorem spokeSince_false {ws : List Word} {n : Nat} (h : spokeSince ws n = false) :
    ∀ s, Word.ownerSpoke s ∈ ws → s ≤ n := by
  intro s hs
  simp only [spokeSince, List.any_eq_false] at h
  simpa using h _ hs

theorem entries_cases {o : Obs} {e : Entry} (he : e ∈ o.entries) :
    (∃ t, e.lander = .agent t ∧ o.mayMerge t = true) ∨
      (e.lander = .owner ∧ e.pr = o.pr ∧ newestOwner o.words = some (.ownerLand e.mark) ∧
        spokeSince o.words e.mark.said = false ∧ (o.kept = true → e.mark.approves = true)) := by
  simp only [Obs.entries] at he
  split at he
  · cases he
  · next m hm =>
    split at he
    · next hk =>
      rcases List.mem_cons.1 he with rfl | he
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
        refine .inr ⟨rfl, rfl, hm, hk.2, fun hkept => ?_⟩
        rcases hk.1 with hk1 | hk1
        · rw [hkept] at hk1; cases hk1
        · exact hk1
      · exact .inl (entries_agent he)
    · exact .inl (entries_agent he)
  · exact .inl (entries_agent he)

theorem ownerEntryIsTheirLastWord : OwnerEntryIsTheirLastWord := by
  intro o e he hl
  rcases entries_cases he with ⟨t, ht, _⟩ | ⟨_, hp, hw, hs, ha⟩
  · rw [hl] at ht; cases ht
  · exact ⟨hp, hw, spokeSince_false hs, ha⟩

theorem keptEntryIsTheOwners : KeptEntryIsTheOwners := by
  intro o e he hk
  rcases entries_cases he with ⟨t, _, hm⟩ | ⟨hl, _⟩
  · simp only [Obs.mayMerge, Bool.and_eq_true, Bool.not_eq_true'] at hm
    rw [hk] at hm; cases hm.1
  · exact hl

theorem writtenMergeIsGated : WrittenMergeIsGated := by
  intro main q p h m hw
  rcases write_cases main q with hw' | ⟨e, o, hn, hl, ⟨_, _, _, hw'⟩ | ⟨hb, hlan, hg, hw'⟩ | ⟨_, _, _, hw'⟩⟩ <;>
    rw [hw'] at hw <;> cases hw
  refine ⟨rfl, ?_⟩
  simp only [landable, Entry.valid, Obs.eligibleBeforeRebase, Bool.and_eq_true,
    List.contains_iff_mem] at hl
  obtain ⟨⟨⟨hmem, hel⟩, hcar⟩, _⟩ := hl
  obtain ⟨_, hwo, hs, ha⟩ := ownerEntryIsTheirLastWord o e hmem hlan
  exact ⟨e, o, hn, rfl, rfl, hb, hg, hel.1.1.2, hel.1.1.1, of_decide_eq_true hel.1.2,
    hel.2, hlan, hwo, hs, hcar, ha⟩

theorem plannedMergeIsGated : PlannedMergeIsGated := by
  intro q p h hp
  obtain ⟨m, hm⟩ := Write.plan_eq_merge (w := write none q) hp
  exact (writtenMergeIsGated none q p h m hm).2

theorem onlyLandOrHoldChangesTheWord : OnlyLandOrHoldChangesTheWord := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w.decides = true
    · simp only [List.filter, hw, newestOwner, ← ih]
    · have hw' : w.decides = false := by simpa using hw
      simp only [List.filter, hw', newestOwner, ← ih]
      cases newestOwner ws <;> simp

theorem wordStandsIsTheEntry : WordStandsIsTheEntry := by
  intro o
  constructor
  · intro h
    simp only [Obs.word] at h
    split at h
    · cases h
    · next m hm =>
      split at h
      · cases h
      · next hk =>
        split at h
        · cases h
        · next hs =>
          split at h
          · cases h
          · next hc =>
            refine ⟨⟨o.pr, m, .owner⟩, ?_, rfl, by simpa using hc⟩
            simp only [Obs.entries, hm]
            have : ((!o.kept || m.approves) && !spokeSince o.words m.said) = true := by
              cases hko : o.kept <;> cases ha : m.approves <;> simp_all
            simp [this]
    · cases h
  · rintro ⟨e, he, hl, hc⟩
    rcases entries_cases he with ⟨t, ht, _⟩ | ⟨_, _, hw, hs, ha⟩
    · rw [hl] at ht; cases ht
    · simp only [Obs.word, hw]
      have hk : (o.kept && !e.mark.approves) = false := by
        cases hko : o.kept
        · rfl
        · simp [ha hko]
      simp [hk, hs, hc]

theorem mergeIsGated : MergeIsGated := by
  intro me q o h hs
  rcases step_cases me q o with ⟨c, _, h1⟩ | ⟨_, h1⟩
  · rw [h1] at hs; cases hs
  · rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, why, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨hen, hel, _, _, h1⟩
    · rw [h1] at hs; cases hs
    · rw [h1] at hs; cases hs
    · rw [h1] at hs; cases hs
    · rcases h1 with h1 | h1 <;> rw [h1] at hs <;> cases hs
    · rcases h1 with h1 | ⟨n, g, _, _, h1⟩ | ⟨n, g, _, _, h1⟩
      · rw [h1] at hs; cases hs
      · rw [h1] at hs; cases hs
      · rcases h1 with ⟨hb, hg, hm, h1⟩ | ⟨_, _, _, h1⟩ | h1 | h1
        · rw [h1] at hs; cases hs
          simp only [Obs.mayMerge, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
            at hm
          simp only [Obs.eligibleBeforeRebase, Bool.and_eq_true] at hel
          exact ⟨rfl, hb, hg, hen, hm.1, hm.2, of_decide_eq_true hel.1.2⟩
        · rw [h1] at hs; cases hs
        · rw [h1] at hs; cases hs
        · rw [h1] at hs; cases hs

theorem unenforcedLandsNothing : UnenforcedLandsNothing := by
  intro o hen
  refine ⟨fun e => by simp [Entry.valid, Obs.eligibleBeforeRebase, hen], ?_⟩
  intro me q h
  rcases step_cases me q o with ⟨c, _, h1⟩ | ⟨_, h1⟩
  · rw [h1]; exact ⟨(fun x => by cases x), (fun x => by cases x)⟩
  · rcases h1 with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h1]; exact ⟨(fun x => by cases x), (fun x => by cases x)⟩
    all_goals (rw [hen] at h2; cases h2)

theorem holdWins : HoldWins := by
  intro o c hc
  refine ⟨fun e => by simp [Entry.valid, Obs.entries, hc], ?_⟩
  intro me q
  simp [step, hc]

theorem agentKeepsOwnerWord : AgentKeepsOwnerWord := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w.byOwner = true
    · simp only [List.filter, hw, newestOwner, ← ih]
    · have hw' : w.byOwner = false := by simpa using hw
      have hd : w.decides = false := by cases w <;> simp_all [Word.decides, Word.byOwner]
      simp only [List.filter, hw', newestOwner, ← ih, hd]
      cases newestOwner ws <;> simp

theorem newestOwner_none {ws : List Word} (h : newestOwner ws = none) :
    ∀ x ∈ ws, x.decides = false := by
  induction ws with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [newestOwner] at h
    cases hr : newestOwner ys with
    | some z =>
      rw [hr] at h
      simp only at h
      split at h <;> cases h
    | none =>
      rw [hr] at h
      simp only at h
      intro x hx
      rcases List.mem_cons.1 hx with hxy | hx
      · subst hxy
        by_cases hb : x.decides = true
        · simp [hb] at h
        · simpa using hb
      · exact ih hr x hx

theorem newestOwner_max {ws : List Word} {w : Word} (h : newestOwner ws = some w) :
    w ∈ ws ∧ w.decides = true ∧ ∀ x ∈ ws, x.decides = true → x.said ≤ w.said := by
  induction ws generalizing w with
  | nil => simp [newestOwner] at h
  | cons y ys ih =>
    simp only [newestOwner] at h
    cases hr : newestOwner ys with
    | some z =>
      rw [hr] at h
      simp only at h
      obtain ⟨hm, hb, hx⟩ := ih hr
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨List.mem_cons_self, hc.1, fun x hxm hxb => ?_⟩
        rcases List.mem_cons.1 hxm with hxy | hxm
        · subst hxy; exact Nat.le_refl _
        · exact Nat.le_trans (hx x hxm hxb) (Nat.le_of_lt hc.2)
      · next hc =>
        cases h
        refine ⟨List.mem_cons_of_mem _ hm, hb, fun x hxm hxb => ?_⟩
        rcases List.mem_cons.1 hxm with hxy | hxm
        · subst hxy
          rcases Nat.lt_or_ge w.said x.said with hlt | hle
          · exact absurd (by simp [hxb, hlt]) hc
          · exact hle
        · exact hx x hxm hxb
    | none =>
      rw [hr] at h
      simp only at h
      split at h
      · next hb =>
        cases h
        refine ⟨List.mem_cons_self, hb, fun x hxm hxb => ?_⟩
        rcases List.mem_cons.1 hxm with hxy | hxm
        · subst hxy; exact Nat.le_refl _
        · have := newestOwner_none hr x hxm
          rw [this] at hxb
          cases hxb
      · cases h

theorem eq_of_said_eq : ∀ {ws : List Word}, (ws.map Word.said).Nodup → ∀ {a b : Word},
    a ∈ ws → b ∈ ws → a.said = b.said → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | y :: ys, hn, a, b, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 ha with hay | hay <;> rcases List.mem_cons.1 hb with hby | hby
    · rw [hay, hby]
    · exact absurd ⟨b, hby, by rw [← h, hay]⟩ hn.1
    · exact absurd ⟨a, hay, by rw [h, hby]⟩ hn.1
    · exact eq_of_said_eq hn.2 hay hby h

theorem newestOwner_eq_some {ws : List Word} {w : Word} (hn : (ws.map Word.said).Nodup) :
    newestOwner ws = some w ↔
      w ∈ ws ∧ w.decides = true ∧ ∀ x ∈ ws, x.decides = true → x.said ≤ w.said := by
  constructor
  · exact newestOwner_max
  · rintro ⟨hm, hb, hx⟩
    cases h : newestOwner ws with
    | none =>
      have := newestOwner_none h w hm
      rw [this] at hb
      cases hb
    | some w' =>
      obtain ⟨hm', hb', hx'⟩ := newestOwner_max h
      rw [eq_of_said_eq hn hm' hm (Nat.le_antisymm (hx w' hm' hb') (hx' w hm hb))]

theorem newestOwner_perm {ws ws' : List Word} (hp : ws.Perm ws')
    (hn : (ws.map Word.said).Nodup) : newestOwner ws = newestOwner ws' := by
  have hn' : (ws'.map Word.said).Nodup := (hp.map _).nodup_iff.1 hn
  have key : ∀ w, newestOwner ws = some w ↔ newestOwner ws' = some w := by
    intro w
    rw [newestOwner_eq_some hn, newestOwner_eq_some hn']
    simp only [hp.mem_iff]
  cases h : newestOwner ws with
  | some w => exact ((key w).1 h).symm
  | none =>
    cases h' : newestOwner ws' with
    | none => rfl
    | some w' =>
      have := (key w').2 h'
      rw [h] at this
      cases this

theorem toCarry_updaterForcePush (p : Push) : p.toCarry.updaterForcePush = p.byUpdater := by
  cases h : p.byUpdater <;> simp [Push.toCarry, Carry.Push.updaterForcePush, h]

theorem onlyMergersQueue : OnlyMergersQueue := by
  intro o e t he hl
  rcases entries_cases he with ⟨t', ht, hm⟩ | ⟨ho, _⟩
  · rw [hl] at ht
    cases ht
    simpa [Obs.mayMerge] using hm
  · rw [hl] at ho; cases ho

theorem nextNeverWaits : NextNeverWaits := by
  intro me q o e g ahead hn hpr hs
  rcases step_cases me q o with ⟨c, _, h1⟩ | ⟨_, h1⟩
  · rw [h1] at hs; cases hs
  · rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, why, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩
    · rw [h1] at hs; cases hs
    · rw [h1] at hs; cases hs
    · rw [h1] at hs; cases hs
    · rcases h1 with h1 | h1 <;> rw [h1] at hs <;> cases hs
    · rcases h1 with h1 | ⟨n, g', hn', hne, _⟩ | ⟨n, g', _, _, h1⟩
      · rw [h1] at hs; cases hs
      · rw [hn] at hn'; cases hn'; exact hne hpr
      · rcases h1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | h1 | h1 <;> rw [h1] at hs <;> cases hs

def pick (x : Entry × Obs) : Option (Entry × Obs) → Option (Entry × Obs)
  | none => if landable x then some x else none
  | some y => if landable x && before (rank x.1 x.2) (rank y.1 y.2) then some x else some y

theorem next_cons (x : Entry × Obs) (l : Queue) : next (x :: l) = pick x (next l) := by
  simp only [next, pick]

theorem place_ne {x y : Entry × Obs} (h : placeOf x.1 x.2 ≠ placeOf y.1 y.2) :
    (rank x.1 x.2).2.2 ≠ (rank y.1 y.2).2.2 := h

theorem before_asymm {r s : Nat × Nat × Nat} (h : r.2.2 ≠ s.2.2) :
    before s r = true ↔ ¬before r s = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

def best (x y : Entry × Obs) : Entry × Obs :=
  if before (rank x.1 x.2) (rank y.1 y.2) then x else y

theorem pick_some (x y : Entry × Obs) :
    pick x (some y) = some (if landable x then best x y else y) := by
  simp only [pick, best]
  by_cases l : landable x = true <;>
    by_cases h : before (rank x.1 x.2) (rank y.1 y.2) = true <;> simp [l, h]

theorem best_comm {x y : Entry × Obs} (h : placeOf x.1 x.2 ≠ placeOf y.1 y.2) :
    best x y = best y x := by
  have hb := before_asymm (place_ne h)
  simp only [best]
  by_cases h1 : before (rank x.1 x.2) (rank y.1 y.2) = true
  · have h2 : ¬before (rank y.1 y.2) (rank x.1 x.2) = true := fun hh => hb.1 hh h1
    simp [h1, h2]
  · have h2 : before (rank y.1 y.2) (rank x.1 x.2) = true := hb.2 h1
    simp [h1, h2]

theorem best_assoc {x y z : Entry × Obs} (hxy : placeOf x.1 x.2 ≠ placeOf y.1 y.2)
    (hyz : placeOf y.1 y.2 ≠ placeOf z.1 z.2) (hxz : placeOf x.1 x.2 ≠ placeOf z.1 z.2) :
    best x (best y z) = best y (best x z) := by
  have nxy := place_ne hxy
  have nyz := place_ne hyz
  have nxz := place_ne hxz
  have a1 := before_asymm nxy
  simp only [best]
  by_cases h1 : before (rank x.1 x.2) (rank y.1 y.2) = true <;>
    by_cases h2 : before (rank y.1 y.2) (rank z.1 z.2) = true <;>
    by_cases h3 : before (rank x.1 x.2) (rank z.1 z.2) = true <;>
    first
      | (simp [h1, h2, h3, a1]; done)
      | (exfalso
         simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
           at h1 h2 h3
         omega)

theorem pick_swap {a b : Entry × Obs} {o : Option (Entry × Obs)}
    (hab : placeOf a.1 a.2 ≠ placeOf b.1 b.2)
    (ho : ∀ y, o = some y →
      placeOf a.1 a.2 ≠ placeOf y.1 y.2 ∧ placeOf b.1 b.2 ≠ placeOf y.1 y.2) :
    pick a (pick b o) = pick b (pick a o) := by
  cases o with
  | none =>
    by_cases la : landable a = true <;> by_cases lb : landable b = true
    · have h1 : pick b none = some b := by simp [pick, lb]
      have h2 : pick a none = some a := by simp [pick, la]
      rw [h1, h2, pick_some, pick_some]
      simp only [la, lb, ite_true]
      exact congrArg some (best_comm hab)
    · simp [pick, la, lb]
    · simp [pick, la, lb]
    · simp [pick, la, lb]
  | some y =>
    obtain ⟨nay, nby⟩ := ho y rfl
    rw [pick_some, pick_some, pick_some, pick_some]
    by_cases la : landable a = true <;> by_cases lb : landable b = true <;>
      simp only [la, lb, ite_true]
    · exact congrArg some (best_assoc hab nby nay)
    all_goals simp

theorem nextIgnoresListingOrder : NextIgnoresListingOrder := by
  intro q q' hp
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hn
    rw [next_cons, next_cons, ih (List.nodup_cons.1 hn).2]
  | swap x y l =>
    intro hn
    rw [next_cons, next_cons, next_cons, next_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or] at hn
    obtain ⟨⟨hyx, hyl⟩, hxl, _⟩ := hn
    apply pick_swap
    · exact hyx
    · intro z hz
      have hm := next_mem hz
      exact ⟨fun h => hyl ⟨z, hm, h.symm⟩, fun h => hxl ⟨z, hm, h.symm⟩⟩
  | trans h1 _ ih1 ih2 =>
    intro hn
    rw [ih1 hn]
    exact ih2 ((h1.map _).nodup_iff.1 hn)

theorem quietAfterRebase : QuietAfterRebase := by
  intro agentInLine ownerInLine covered p g hg
  refine ⟨rfl, rfl, fun hc => by simp [wake, hc], ?_, ?_, ?_, ?_⟩ <;>
    cases hi : agentInLine p <;> cases ho : ownerInLine p <;> cases hc : covered p <;>
    cases g <;> simp_all [wake]

theorem unknownAuthorCoversNothing : UnknownAuthorCoversNothing := by
  intro o ha hc
  unfold Obs.Covered at hc
  rw [ha] at hc
  exact hc

theorem standingFailOrHoldCoversNothing : StandingFailOrHoldCoversNothing := by
  intro o v hv hs hr hc
  unfold Obs.Covered at hc
  split at hc
  · exact hc
  · obtain ⟨hf, hh⟩ := hc.2.1 v hv hs
    rcases hr with hr | hr
    · exact hf hr
    · exact hh hr

theorem coverIsAnotherJudgesWord : CoverIsAnotherJudgesWord := by
  intro o hc
  unfold Obs.Covered at hc
  split at hc
  · exact hc.elim
  · next a ha =>
    refine ⟨a, ha, ?_⟩
    rcases hc.2.2 with ⟨_, v, hm, hs, hr, hj⟩ | ⟨⟨v, hm, hs, hr, hj, hac, hmod⟩, _⟩
    · exact ⟨v, hm, hs, hj, .inl hr⟩
    · exact ⟨v, hm, hs, hj, .inr ⟨hr, hac, hmod⟩⟩

theorem criticalCoverIsAnOpusPassOrWordingOnly : CriticalCoverIsAnOpusPassOrWordingOnly := by
  intro o hc hcr
  unfold Obs.Covered at hc
  split at hc
  · exact hc.elim
  · next a ha =>
    refine ⟨a, ha, ?_⟩
    rcases hc.2.2 with ⟨_, v, hm, hs, hr, hj⟩ | ⟨_, h3⟩
    · exact ⟨v, hm, hs, hj, .inl hr⟩
    · obtain ⟨v, hm, hs, hr, hj, hn⟩ := h3 hcr
      exact ⟨v, hm, hs, hj, .inr ⟨hr, hn⟩⟩

theorem mem_queueOf {os : List Obs} {x : Entry × Obs} :
    x ∈ queueOf os ↔ ∃ o ∈ os, x.2 = o ∧ x.1 ∈ o.entries := by
  obtain ⟨e, o'⟩ := x
  simp only [queueOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    exact ⟨a, ha, h2.symm, h1 ▸ hb⟩
  · rintro ⟨a, ha, h2, hb⟩
    exact ⟨a, ha, e, hb, rfl, h2.symm⟩

/-! ### The place in line, proved -/

theorem foldl_min_le_init : ∀ (l : List Nat) (a : Nat), l.foldl min a ≤ a
  | [], _ => Nat.le_refl _
  | x :: l, a => Nat.le_trans (foldl_min_le_init l (min a x)) (Nat.min_le_left a x)

theorem foldl_min_le_mem : ∀ (l : List Nat) (a : Nat), ∀ x ∈ l, l.foldl min a ≤ x
  | [], _, _, h => by cases h
  | y :: l, a, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (foldl_min_le_init l (min a x)) (Nat.min_le_right a x)
    · exact foldl_min_le_mem l (min a y) x h

theorem foldl_min_mem : ∀ (l : List Nat) (a : Nat), l.foldl min a = a ∨ l.foldl min a ∈ l
  | [], _ => .inl rfl
  | y :: l, a => by
    rcases foldl_min_mem l (min a y) with h | h
    · show l.foldl min (min a y) = a ∨ l.foldl min (min a y) ∈ y :: l
      rw [h]
      rcases Nat.le_total a y with hle | hle
      · exact .inl (Nat.min_eq_left hle)
      · rw [Nat.min_eq_right hle]; exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h)

theorem foldl_min_of_mem {l : List Nat} {a b : Nat} (hb : b ∈ l) (hab : b ≤ a) :
    l.foldl min a = l.foldl min b := by
  have h3 := foldl_min_le_mem l a b hb
  rcases foldl_min_mem l a with ha | ha
  · have : a = b := by omega
    subst this; rfl
  · apply Nat.le_antisymm
    · rcases foldl_min_mem l b with hv | hv
      · omega
      · exact foldl_min_le_mem l a _ hv
    · exact foldl_min_le_mem l b _ ha

def agentsOf (o : Obs) : List Entry := o.words.filterMap fun
  | .agentLand t m => if o.mayMerge t then some ⟨o.pr, m, .agent t⟩ else none
  | _ => none

theorem entries_eq (o : Obs) : o.entries =
    match newestOwner o.words with
    | some (.ownerHold _) => []
    | some (.ownerLand m) =>
      if (!o.kept || m.approves) && !spokeSince o.words m.said then
        ⟨o.pr, m, .owner⟩ :: agentsOf o
      else agentsOf o
    | _ => agentsOf o := rfl

theorem entries_owner {o : Obs} {m : Mark} (hw : newestOwner o.words = some (.ownerLand m))
    (hk : (!o.kept || m.approves) = true) (hs : spokeSince o.words m.said = false) :
    o.entries = ⟨o.pr, m, .owner⟩ :: agentsOf o := by
  rw [entries_eq, hw]
  simp [hk, hs]

theorem agentsOf_agent {o : Obs} {a : Entry} (h : a ∈ agentsOf o) :
    ∃ t m, a.lander = .agent t ∧ a.mark = m ∧ Word.agentLand t m ∈ o.words := by
  obtain ⟨w, hw, he⟩ := List.mem_filterMap.1 h
  cases w with
  | agentLand t m =>
    simp only at he
    split at he
    · cases he; exact ⟨t, m, rfl, rfl, hw⟩
    · cases he
  | ownerLand m => cases he
  | ownerHold c => cases he
  | ownerSpoke c => cases he

theorem kept_iff {o : Obs} {m : Mark} : (o.kept = true → m.approves = true) ↔
    (!o.kept || m.approves) = true := by
  cases o.kept <;> cases m.approves <;> simp

theorem newestOwner_append_newest {ws : List Word} {x : Word} (hx : x.decides = true)
    (h : ∀ w ∈ ws, w.said < x.said) : newestOwner (ws ++ [x]) = some x := by
  induction ws with
  | nil => simp [newestOwner, hx]
  | cons w ws ih =>
    simp only [List.cons_append, newestOwner]
    rw [ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have := h w List.mem_cons_self
    simp only
    have hn : (w.decides && decide (x.said < w.said)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    simp [hn]

theorem spokeSince_append_land {ws : List Word} {m : Mark} (h : ∀ w ∈ ws, w.said < m.said) :
    spokeSince (ws ++ [.ownerLand m]) m.said = false := by
  simp only [spokeSince, List.any_eq_false]
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · cases w with
    | ownerSpoke s => have := h _ hw; simp only [Word.said] at this; simp; omega
    | _ => simp
  · simp only [List.mem_singleton] at hw; subst hw; simp

theorem breaks_said {o : Obs} {w : Word} {s : Nat} (h : breaks o w = some s) : s = w.said := by
  cases w with
  | ownerHold c => simp only [breaks, Option.some.injEq] at h; exact h.symm
  | ownerSpoke c => simp only [breaks, Option.some.injEq] at h; exact h.symm
  | ownerLand m =>
    simp only [breaks] at h
    split at h
    · cases h
    · cases h; rfl
  | agentLand t m => cases h

theorem inRun_said {o : Obs} {w : Word} {s : Nat} (h : inRun o w = some s) :
    ∃ m, w = .ownerLand m ∧ s = m.said := by
  cases w with
  | ownerLand m =>
    simp only [inRun] at h
    split at h
    · cases h; exact ⟨m, rfl, rfl⟩
    · cases h
  | ownerHold c => cases h
  | ownerSpoke c => cases h
  | agentLand t m => cases h

theorem breaks_lt_mark {o : Obs} {m : Mark} (hn : (o.words.map Word.said).Nodup)
    (hw : newestOwner o.words = some (.ownerLand m)) (hs : spokeSince o.words m.said = false)
    (hc : o.carries m.about = true) (hk : (!o.kept || m.approves) = true) :
    ∀ s ∈ o.words.filterMap (breaks o), s < m.said := by
  intro s hsm
  obtain ⟨w, hwm, hb⟩ := List.mem_filterMap.1 hsm
  obtain ⟨hmm, _, hmax⟩ := newestOwner_max hw
  have hne : w ≠ .ownerLand m := by
    rintro rfl; simp [breaks, hc, hk] at hb
  have hsaid : w.said ≠ m.said := fun h => hne (eq_of_said_eq hn hwm hmm h)
  have hle : w.said ≤ m.said := by
    cases w with
    | ownerHold c => exact hmax _ hwm rfl
    | ownerSpoke c => exact spokeSince_false hs c hwm
    | ownerLand w' => exact hmax _ hwm rfl
    | agentLand t w' => simp [breaks] at hb
  rw [breaks_said hb]
  omega

theorem breaks_append_land {o : Obs} {m : Mark} (hc : o.carries m.about = true)
    (hk : (!o.kept || m.approves) = true) :
    (o.words ++ [Word.ownerLand m]).filterMap (breaks o) = o.words.filterMap (breaks o) := by
  simp [breaks, hc, hk]

theorem inRun_append_land {o : Obs} {m : Mark} (hc : o.carries m.about = true)
    (hk : (!o.kept || m.approves) = true) (w : Word) :
    inRun { o with words := o.words ++ [.ownerLand m] } w = inRun o w := by
  cases w with
  | ownerLand v =>
    show (if o.carries v.about && (!o.kept || v.approves) &&
      ((o.words ++ [Word.ownerLand m]).filterMap (breaks o)).all (· < v.said) then some v.said
      else none) = _
    rw [breaks_append_land hc hk]
    rfl
  | ownerHold c => rfl
  | ownerSpoke c => rfl
  | agentLand t v => rfl

theorem place_append_land {o : Obs} {e m : Mark} (hn : (o.words.map Word.said).Nodup)
    (hw : newestOwner o.words = some (.ownerLand e)) (hs : spokeSince o.words e.said = false)
    (hce : o.carries e.about = true) (hke : (!o.kept || e.approves) = true)
    (hc : o.carries m.about = true) (hk : (!o.kept || m.approves) = true)
    (hlt : ∀ w ∈ o.words, w.said < m.said) :
    place { o with words := o.words ++ [.ownerLand m] } m = place o e := by
  have hm : inRun o (.ownerLand m) = some m.said := by
    have hall : (o.words.filterMap (breaks o)).all (· < m.said) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro s hsm
      obtain ⟨w, hwm, hb⟩ := List.mem_filterMap.1 hsm
      rw [breaks_said hb]; exact hlt w hwm
    simp [inRun, hc, hk, hall]
  have he : e.said ∈ o.words.filterMap (inRun o) := by
    refine List.mem_filterMap.2 ⟨.ownerLand e, (newestOwner_max hw).1, ?_⟩
    have hall : (o.words.filterMap (breaks o)).all (· < e.said) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact breaks_lt_mark hn hw hs hce hke
    simp [inRun, hce, hke, hall]
  have hle : e.said ≤ m.said := Nat.le_of_lt (hlt _ (newestOwner_max hw).1)
  show ((o.words ++ [Word.ownerLand m]).filterMap
    (inRun { o with words := o.words ++ [.ownerLand m] })).foldl min m.said = _
  rw [show inRun { o with words := o.words ++ [Word.ownerLand m] } = inRun o from
    funext (inRun_append_land hc hk), List.filterMap_append, List.foldl_append]
  simp only [List.filterMap_cons, hm, List.filterMap_nil, List.foldl_cons, List.foldl_nil]
  rw [Nat.min_eq_left (foldl_min_le_init _ _)]
  exact foldl_min_of_mem he hle

theorem entries_append_land {o : Obs} {m : Mark} (hk : (!o.kept || m.approves) = true)
    (hlt : ∀ w ∈ o.words, w.said < m.said) :
    ({ o with words := o.words ++ [.ownerLand m] } : Obs).entries =
      ⟨o.pr, m, .owner⟩ :: agentsOf o := by
  have h1 := entries_owner (o := { o with words := o.words ++ [.ownerLand m] }) (m := m)
    (newestOwner_append_newest rfl hlt) hk (spokeSince_append_land hlt)
  rw [h1]
  congr 1
  show (o.words ++ [Word.ownerLand m]).filterMap _ = _
  rw [List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, List.append_nil]
  rfl

/-- R1, proved. It rules out the flips of 29 Nov 2026: at 13:56:17 the owner's repeat `/land` on
#716 put it behind #714, and at 15:16:31 the repeat on #714 put it behind #716. Pinned by
`Fixture.the714RepeatKeepsItsPlace` and `Fixture.the716RepeatKeepsItsPlace`. -/
theorem repeatLandKeepsPlace : RepeatLandKeepsPlace := by
  intro o e m hn he hl hv hc ha hlt
  rcases entries_cases he with ⟨t, ht, _⟩ | ⟨_, _, hw, hs, hka⟩
  · rw [hl] at ht; cases ht
  · have hk := kept_iff.1 ha
    have hke := kept_iff.1 hka
    have hce : o.carries e.mark.about = true := by
      simp only [Entry.valid, Bool.and_eq_true] at hv; exact hv.2
    refine ⟨⟨o.pr, m, .owner⟩, ?_, rfl, place_append_land hn hw hs hce hke hc hk hlt⟩
    rw [entries_append_land hk hlt]
    exact List.mem_cons_self

def view (x : Entry × Obs) : Bool × (Nat × Nat × Nat) × Pr :=
  (landable x, rank x.1 x.2, x.2.pr)

theorem next_view : ∀ {q q' : Queue}, q.map view = q'.map view →
    (next q).map view = (next q').map view
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: q, y :: q', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hxy, hq⟩ := h
    have ih := next_view hq
    simp only [view, Prod.mk.injEq] at hxy
    obtain ⟨hl, hr, hp⟩ := hxy
    simp only [next]
    cases h1 : next q <;> cases h2 : next q' <;> rw [h1, h2] at ih <;> simp only [Option.map] at ih
    · simp only
      rw [hl]
      by_cases c : landable y = true <;> simp [c, view, hl, hr, hp]
    · cases ih
    · cases ih
    · next y1 y2 =>
      simp only [Option.some.injEq, view, Prod.mk.injEq] at ih
      obtain ⟨_, hr', _⟩ := ih
      simp only
      rw [hl, hr, hr']
      by_cases c : (landable y && before (rank y.1 y.2) (rank y2.1 y2.2)) = true <;>
        simp only [c, ite_true, ite_false, Bool.false_eq_true] <;> simp [view, *]

theorem next_pr_of_view {q q' : Queue} (h : q.map view = q'.map view) :
    (next q).map (·.2.pr) = (next q').map (·.2.pr) := by
  have := next_view h
  cases h1 : next q <;> cases h2 : next q' <;> rw [h1, h2] at this <;> simp_all [view]

/-- R1b, proved. It rules out a nudge reordering the line: typing `/land` again to move a pull
request that looks stuck no longer changes which pull request is next. Pinned by
`Fixture.placeRuleKeeps716NextAt1356` and `Fixture.today1517The714RepeatNoLongerFlipsTheFront`. -/
theorem repeatLandKeepsNext : RepeatLandKeepsNext := by
  intro rest o m hn ⟨e, he, hl, hv⟩ hc ha hlt
  rcases entries_cases he with ⟨t, ht, _⟩ | ⟨_, _, hw, hs, hka⟩
  · rw [hl] at ht; cases ht
  · have hk := kept_iff.1 ha
    have hke := kept_iff.1 hka
    simp only [Entry.valid, Bool.and_eq_true] at hv
    obtain ⟨⟨_, hel⟩, hce⟩ := hv
    have h1 := entries_append_land hk hlt
    have h0 := entries_owner hw hke hs
    have hel' : ({ o with words := o.words ++ [Word.ownerLand m] } : Obs).eligibleBeforeRebase =
      true := hel
    have hc' : ({ o with words := o.words ++ [Word.ownerLand m] } : Obs).carries m.about =
      true := hc
    have hst : ({ o with words := o.words ++ [Word.ownerLand m] } : Obs).stuck? = o.stuck? := rfl
    apply next_pr_of_view
    show (({ o with words := o.words ++ [Word.ownerLand m] } : Obs).entries.map _ ++
      queueOf rest).map view = (o.entries.map _ ++ queueOf rest).map view
    rw [h1, h0]
    simp only [List.map_cons, List.map_append, List.map_map, List.cons_append]
    congr 1
    · simp only [view, landable, Entry.valid, h1, h0, rank, placeOf, Lander.isOwner, ite_true,
        List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.true_and, hel, hel', hc', hce,
        hst, place_append_land hn hw hs hce hke hc hk hlt]
    · congr 1
      apply List.map_congr_left
      intro a ha
      obtain ⟨t, _, hat, _, _⟩ := agentsOf_agent ha
      have hmem : (agentsOf o).contains a = true := List.elem_iff.2 ha
      simp only [Function.comp, view, landable, Entry.valid, h1, h0, rank, placeOf, hat,
        Lander.isOwner, List.contains_cons, hmem, Bool.or_true, Bool.true_and, hst]
      rfl

/-- R1c, proved. It rules out an older entry starved by newer ones: among the owner's landable
entries on the same side of `main`'s tip, the oldest place goes first. Pinned by
`Fixture.placeRuleKeeps716NextAt1356` (#716's older place goes before #714) and
`Fixture.holdAndLandAgainGoesBehind` (after a real exit, #714's place is the older one). -/
theorem noOvertaking : NoOvertaking := by
  intro q x y hx _ hlx _ hxo hyo hb hp hn
  have h := next_le hn x hx hlx
  simp only [rank, hxo, hyo, Lander.isOwner, ite_true, ← hb] at h
  cases hc : (x.2.base == .current) <;>
    simp only [hc, before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      at h <;>
    omega

theorem nodup_filterMap_said : ∀ {ws : List Word} {f : Word → Option Nat},
    (∀ w s, f w = some s → s = w.said) → (ws.map Word.said).Nodup → (ws.filterMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | w :: ws, f, hf, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    obtain ⟨hw, hn⟩ := hn
    have ih := nodup_filterMap_said hf hn
    cases h : f w with
    | none => simp only [List.filterMap_cons, h]; exact ih
    | some s =>
      simp only [List.filterMap_cons, h]
      refine List.nodup_cons.2 ⟨fun hs => ?_, ih⟩
      obtain ⟨v, hv, hfv⟩ := List.mem_filterMap.1 hs
      exact hw v hv ((hf v s hfv).symm.trans (hf w s h))

theorem place_mem (o : Obs) (m : Mark) :
    place o m = m.said ∨ ∃ w, Word.ownerLand w ∈ o.words ∧ place o m = w.said := by
  rcases foldl_min_mem (o.words.filterMap (inRun o)) m.said with h | h
  · exact .inl h
  · obtain ⟨w, hw, hr⟩ := List.mem_filterMap.1 h
    obtain ⟨v, rfl, hs⟩ := inRun_said hr
    exact .inr ⟨v, hw, hs⟩

theorem mem_entries {o : Obs} {e : Entry} (he : e ∈ o.entries) :
    e ∈ agentsOf o ∨ (e.lander = .owner ∧ Word.ownerLand e.mark ∈ o.words) := by
  rcases entries_cases he with ⟨t, ht, _⟩ | ⟨hl, _, hw, _, _⟩
  · left
    rw [entries_eq] at he
    split at he
    · cases he
    · split at he
      · rcases List.mem_cons.1 he with rfl | he
        · cases ht
        · exact he
      · exact he
    · exact he
  · exact .inr ⟨hl, (newestOwner_max hw).1⟩

theorem placeOf_word {o : Obs} {e : Entry} (he : e ∈ o.entries) :
    (∃ w, Word.ownerLand w ∈ o.words ∧ placeOf e o = w.said) ∨
      ∃ t, e.lander = .agent t ∧ Word.agentLand t e.mark ∈ o.words ∧
        placeOf e o = e.mark.said := by
  rcases mem_entries he with ha | ⟨hl, hw⟩
  · obtain ⟨t, _, hat, rfl, hm⟩ := agentsOf_agent ha
    exact .inr ⟨t, hat, hm, by simp [placeOf, hat, Lander.isOwner]⟩
  · have hp : placeOf e o = place o e.mark := by simp [placeOf, hl, Lander.isOwner]
    rw [hp]
    rcases place_mem o e.mark with h | ⟨w, hw', h⟩
    · exact .inl ⟨e.mark, hw, h⟩
    · exact .inl ⟨w, hw', h⟩

theorem placeOf_said {o : Obs} {e : Entry} (he : e ∈ o.entries) :
    placeOf e o ∈ o.words.map Word.said := by
  rcases placeOf_word he with ⟨w, hw, h⟩ | ⟨t, _, hw, h⟩
  · exact List.mem_map.2 ⟨_, hw, h.symm⟩
  · exact List.mem_map.2 ⟨_, hw, h.symm⟩

theorem entries_places_nodup {o : Obs} (hn : (o.words.map Word.said).Nodup) :
    (o.entries.map fun e => placeOf e o).Nodup := by
  have hag : ((agentsOf o).map fun e => placeOf e o).Nodup := by
    rw [agentsOf, List.map_filterMap]
    apply nodup_filterMap_said _ hn
    intro w s h
    cases w with
    | agentLand t m =>
      simp only at h
      split at h
      · simp [placeOf, Lander.isOwner] at h
        simp [← h, Word.said]
      · cases h
    | ownerLand m => cases h
    | ownerHold c => cases h
    | ownerSpoke c => cases h
  rw [entries_eq]
  split
  · exact List.nodup_nil
  · next m hm =>
    split
    · next hc =>
      have hown : (⟨o.pr, m, .owner⟩ : Entry) ∈ o.entries := by
        rw [entries_owner hm (by simp_all) (by simp_all)]; exact List.mem_cons_self
      refine List.nodup_cons.2 ⟨fun hmem => ?_, hag⟩
      obtain ⟨a, ha, hpa⟩ := List.mem_map.1 hmem
      obtain ⟨t, _, hat, rfl, hwa⟩ := agentsOf_agent ha
      have hpa' : placeOf a o = a.mark.said := by simp [placeOf, hat, Lander.isOwner]
      rcases placeOf_word hown with ⟨w, hw, h⟩ | ⟨t', ht', _, _⟩
      · have := eq_of_said_eq hn hw hwa
          (by show w.said = a.mark.said; rw [← h, ← hpa']; exact hpa.symm)
        cases this
      · cases ht'
    · exact hag
  · exact hag

/-- Rules out a tie of places that the listing order would break, on every snapshot that `LandCli`
accepts. -/
theorem distinctIdsGiveDistinctPlaces : DistinctIdsGiveDistinctPlaces := by
  intro os h
  induction os with
  | nil => exact List.nodup_nil
  | cons o os ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    show (((o.entries.map fun e => (e, o)) ++ queueOf os).map fun x => placeOf x.1 x.2).Nodup
    rw [List.map_append, List.map_map, List.nodup_append]
    refine ⟨entries_places_nodup h1, ih h2, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨o', ho', hxo, hxe⟩ := mem_queueOf.1 hx
    have hb' : placeOf x.1 x.2 ∈ os.flatMap fun o => o.words.map Word.said := by
      rw [hxo]; exact List.mem_flatMap.2 ⟨o', ho', placeOf_said hxe⟩
    exact h3 _ (placeOf_said he) _ hb' hab

/-! ### The write, proved -/

theorem next_owner {q : Queue} {e : Entry} {o : Obs} (hn : next q = some (e, o))
    (h : ∃ x ∈ q, landable x = true ∧ x.1.lander = .owner) : e.lander = .owner := by
  obtain ⟨x, hx, hl, ho⟩ := h
  have hb : before (rank e o) (rank x.1 x.2) = true := next_le hn x hx hl
  have h1 : (rank x.1 x.2).1 = 0 := by simp [rank, ho, Lander.isOwner]
  cases he : e.lander with
  | owner => rfl
  | agent t =>
    have h2 : (rank e o).1 = 1 := by simp [rank, he, Lander.isOwner]
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    omega

/-- R2, proved. It rules out a landable front with no actor: on 29 Nov 2026 the front waited for a
replay push from 10:49 to 19:02 that nobody made (`Fixture.placeRulePlansThe716Push`). -/
theorem progress : Progress := by
  intro main q h
  obtain ⟨⟨e, o⟩, hn⟩ := stuckDoesNotBlock q (by
    obtain ⟨x, hx, hl, _⟩ := h
    exact ⟨x, hx, hl⟩)
  have he := next_owner hn h
  have hl := next_landable hn
  have hg : o.gate ≠ .failure := landable_gate hl
  rcases landable_base hl with hb | ⟨r, hb, _⟩
  · simp only at hb
    cases hgo : o.gate with
    | success => exact .inl (by simp [write, hn, hb, he, hgo, Lander.isOwner])
    | cancelled => exact .inl (by simp [write, hn, hb, he, hgo, Lander.isOwner])
    | pending => exact .inr ⟨e, o, hn, he, hb, .inl (by simp [owed, hgo])⟩
    | missing => exact .inr ⟨e, o, hn, he, hb, .inl (by simp [owed, hgo])⟩
    | skipped => exact .inr ⟨e, o, hn, he, hb, .inr hgo⟩
    | failure => exact absurd hgo hg
  · simp only at hb
    exact .inl (by simp [write, hn, hb])

theorem wake_skipped (agentInLine ownerInLine covered : Pr → Bool) (p : Pr)
    (h : ownerInLine p = true) :
    wake agentInLine ownerInLine covered (.gateDone p .skipped) = .orchestrator ∨
      wake agentInLine ownerInLine covered (.gateDone p .skipped) = .lander p := by
  cases ha : agentInLine p <;> simp [wake, ha, h]

theorem skippedGateWakesAnAgent : SkippedGateWakesAnAgent := by
  intro os e o hn he _
  have hin : (queueOf os).any (fun x =>
      x.2.pr == o.pr && landable x && x.1.lander.isOwner == true) = true :=
    List.any_eq_true.2 ⟨(e, o), next_mem hn, by simp [next_landable hn, he, Lander.isOwner]⟩
  exact wake_skipped
    (fun p => (queueOf os).any fun x => x.2.pr == p && landable x && x.1.lander.isOwner == false)
    (fun p => (queueOf os).any fun x => x.2.pr == p && landable x && x.1.lander.isOwner == true)
    (fun p => os.any fun o => o.pr == p && o.covered) o.pr hin

theorem noEntryNoWrite : NoEntryNoWrite := by
  intro main q p hq h
  obtain ⟨e, o, hn, hl, hp⟩ := write_names h
  have := hq (e, o) (next_mem hn) hp
  simp only [landable, Bool.and_eq_true] at hl
  rw [hl.1] at this
  cases this

theorem onePushAtATime : OnePushAtATime := by
  intro main q x hx hl hc p s r m h
  obtain ⟨_, e, o, hn, _, _, _, hb, _⟩ := pushIsPinned main q p s r m h
  obtain ⟨he, hxo⟩ := oneLandingAtATime q x hx hl hc e o hn (by rw [hb]; exact fun h => by cases h)
  exact ⟨e, o, hn, he, hxo⟩

theorem writtenPushIsNotRepeated : WrittenPushIsNotRepeated := by
  intro main q e o r hl hb hfresh
  refine ⟨(pushIsNotRepeated e o r hl hb hfresh).1, fun p s r' m h hn => ?_⟩
  obtain ⟨_, e', o', hn', _, _, _, hb', _⟩ := pushIsPinned main q p s r' m h
  rw [hn] at hn'
  cases hn'
  simp [pushed] at hb'

theorem rerunIsTheFrontsCancelledGate : RerunIsTheFrontsCancelledGate := by
  intro main q p h hw
  rcases write_cases main q with hw' | ⟨e, o, hn, hl, ⟨_, _, _, hw'⟩ | ⟨_, _, _, hw'⟩ | ⟨hb, he, hg, hw'⟩⟩ <;>
    rw [hw'] at hw <;> cases hw
  exact ⟨e, o, hn, hl, he, rfl, rfl, hb, hg⟩

theorem writeIgnoresListingOrder : WriteIgnoresListingOrder := by
  intro main q q' hp hn
  unfold write
  rw [nextIgnoresListingOrder q q' hp hn]

/-- R4, proved. Pinned by `Fixture.after716The714ConflictLeavesTheLine`, the state of 19:12:57 on
29 Nov 2026. -/
theorem conflictLeavesTheLine : ConflictLeavesTheLine := by
  intro q x _ hc
  refine ⟨fun hn => ?_, fun h => ?_⟩
  · rcases landable_base (next_landable hn) with hb | ⟨r, hb, _⟩ <;> rw [hc] at hb <;> cases hb
  · obtain ⟨z, hz⟩ := stuckDoesNotBlock q h
    refine ⟨z, hz, fun hzc => ?_⟩
    rcases landable_base (next_landable hz) with hb | ⟨r, hb, _⟩ <;> rw [hzc] at hb <;> cases hb

theorem step_wait {me : Teammate} {q : Queue} {o : Obs} {a : Pr} (h : step me q o = .wait a) :
    ∃ n g, next q = some (n, g) ∧ n.pr = a := by
  rcases step_cases me q o with ⟨_, _, h1⟩ | ⟨_, h1⟩
  · rw [h1] at h; cases h
  · rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rcases h1 with h1 | h1 <;> rw [h1] at h <;> cases h
    · rcases h1 with h1 | ⟨n, g, hn, _, h1⟩ | ⟨_, _, _, _, h1⟩
      · rw [h1] at h; cases h
      · rw [h1] at h; cases h; exact ⟨n, g, hn, rfl⟩
      · rcases h1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | h1 | h1 <;> rw [h1] at h <;> cases h

/-- R5, proved. It rules out the reading of 29 Nov 2026 that "#714 waits for #716 and #716 waits
for #714": in one snapshot that is never both true. -/
theorem noWaitCycle : NoWaitCycle := by
  intro me q o o' a b h ho'
  obtain ⟨n, g, hn, hp⟩ := step_wait h
  exact nextNeverWaits me q o' n g b hn (by rw [hp, ho'])

theorem leaseSerializes : LeaseSerializes := by
  refine ⟨fun live expect new r h => ?_, fun h r1 r2 hne => ?_⟩
  · simp only [leasePush] at h
    split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h
  · simp [leasePush, hne]

theorem mergeIsNotRepeated : MergeIsNotRepeated := by
  intro main q p hq h
  obtain ⟨e, o, hn, hl, hp⟩ := write_names h
  rcases hq (e, o) (next_mem hn) hp with hu | hm
  · simp only at hu
    simp [landable, Entry.valid, Obs.eligibleBeforeRebase, hu] at hl
  · simp only at hm
    rcases landable_base hl with hb | ⟨r, hb, _⟩ <;> simp only at hb <;> rw [hm] at hb <;> cases hb


namespace Fixture

def orchestrator : Teammate := ⟨"claude", "orchestrator"⟩
def undelegated : Teammate := ⟨"grok", "worker"⟩
def verifier : Teammate := ⟨"claude", "verifier"⟩
def verifierOpus : Teammate := ⟨"claude", "verifier-opus"⟩
def grokBuilder : Teammate := ⟨"grok", "builder"⟩
def ownerKeptMark : Mark := ⟨900, "aaa", true⟩
def agentMark : Mark := ⟨800, "bbb", false⟩
def agentPushedMark : Mark := ⟨700, "ccc", false⟩

def ownerKeptBehind : Obs :=
  { pr := 153, updatable := true, enforced := true, head := "aaa", pushes := [],
    ids := [("aaa", "id-a"), ("ar", "id-a")], paths := some [".github/workflows/ci.yml"],
    base := .clean "ar", gate := .success, author := some ⟨grokBuilder, .reported "grok"⟩,
    verdicts := [⟨850, "aaa", verifierOpus, "opus", .pass⟩,
      ⟨851, "aaa", verifier, "sonnet", .pass⟩],
    delegates := [orchestrator], words := [.ownerLand ownerKeptMark], rest := true }
def agentBehind : Obs :=
  { ownerKeptBehind with pr := 149, head := "bbb", ids := [("bbb", "id-b"), ("br", "id-b")],
                         paths := some ["core/Mitos/Chain.lean"], base := .clean "br",
                         verdicts := [⟨750, "bbb", verifier, "sonnet", .pass⟩],
                         words := [.agentLand orchestrator agentMark] }
def agentPushedGatePending : Obs :=
  { agentBehind with pr := 159, head := "cc2", pushes := [⟨true, "ccc", "cc2"⟩],
                     ids := [("ccc", "id-c"), ("cc2", "id-c")], base := .current,
                     gate := .pending, verdicts := [⟨650, "ccc", verifier, "sonnet", .pass⟩],
                     words := [.agentLand orchestrator agentPushedMark] }
def ownerKeptJustPushed : Obs := pushed "ar" ownerKeptBehind
def ownerKeptPushed : Obs := { ownerKeptJustPushed with gate := .success }
def agentOnMain : Obs := { agentBehind with base := .current }
def ownerKeptHeld : Obs :=
  { ownerKeptBehind with words := [.ownerLand ownerKeptMark, .ownerHold 950] }
def agentPushedRed : Obs := { pushed "br" agentBehind with gate := .failure }
def ownerKeptNewContent : Obs :=
  { ownerKeptBehind with head := "fff", pushes := [⟨false, "aaa", "fff"⟩],
                         ids := [("aaa", "id-a"), ("fff", "id-f")] }

theorem noWordsNoEntries : (queueOf [{ agentBehind with words := [] }]).isEmpty = true := by
  decide +kernel
theorem noWordsNoPush : plan (queueOf [{ agentBehind with words := [] }]) = .idle := by
  decide +kernel
theorem delegateEntersWhenNoWordStands :
    step orchestrator [] { agentBehind with words := [] } = .enter "bbb" := by decide +kernel
theorem agentCannotEnterOnKeptPath :
    step orchestrator [] { ownerKeptBehind with words := [] } = .stop .noEntry := by
  decide +kernel
theorem agentWordOnKeptPathIsNoEntry :
    ({ ownerKeptBehind with words := [.agentLand orchestrator ⟨910, "aaa", false⟩] } : Obs).entries =
      [] := by decide +kernel
theorem ownerLandPushesFirst :
    plan (queueOf [ownerKeptBehind, agentBehind, agentPushedGatePending]) =
      .push 153 "aaa" "ar" := by decide +kernel
theorem agentWaitsBehindOwnerLand :
    step orchestrator (queueOf [ownerKeptBehind, agentBehind, agentPushedGatePending])
      agentPushedGatePending = .wait 153 := by decide +kernel
theorem landingInFlightBlocksOtherPushes :
    plan (queueOf [agentBehind, agentPushedGatePending]) = .idle := by decide +kernel
theorem behindAgentWaitsForLandingInFlight :
    step orchestrator (queueOf [agentBehind, agentPushedGatePending]) agentBehind =
      .wait 159 := by decide +kernel
theorem landingInFlightAwaitsItsGate :
    step orchestrator (queueOf [agentBehind, agentPushedGatePending]) agentPushedGatePending =
      .awaitGate "cc2" := by decide +kernel
theorem afterPushTheApprovedLandingIsMergedNotPushedAgain :
    plan (queueOf [ownerKeptPushed, agentBehind]) = .merge 153 "ar" := by decide +kernel
theorem afterPushNothingIsPushedWhileTheGateRuns :
    plan (queueOf [ownerKeptJustPushed, agentBehind]) = .idle := by decide +kernel
theorem pushedHeadAwaitsItsGate :
    step orchestrator (queueOf [ownerKeptJustPushed, agentBehind]) ownerKeptJustPushed =
      .awaitGate "ar" := by decide +kernel
theorem keptPathGreenIsPresentedNotMerged :
    step orchestrator (queueOf [ownerKeptPushed, agentBehind]) ownerKeptPushed =
      .present "ar" := by decide +kernel
theorem agentWaitsBehindPresentedOwnerLand :
    step orchestrator (queueOf [ownerKeptPushed, agentBehind]) agentBehind = .wait 153 := by
  decide +kernel
theorem newOwnerLandNamesThePresentedHead :
    (⟨153, ⟨950, "ar", true⟩, .owner⟩ : Entry).valid
      { ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerLand ⟨950, "ar", true⟩] } =
      true := by decide +kernel
theorem ownerLandNamingAnUnknownCommitStandsForNothing :
    (⟨153, ⟨950, "zzz", true⟩, .owner⟩ : Entry).valid
      { ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerLand ⟨950, "zzz", true⟩] } =
      false := by decide +kernel
theorem delegateMergesOffKeptPathPinnedToHead :
    step orchestrator (queueOf [agentOnMain]) agentOnMain = .merge "bbb" := by decide +kernel
theorem undelegatedTeammateOnlyPresents :
    step undelegated (queueOf [agentOnMain]) agentOnMain = .present "bbb" := by decide +kernel
theorem holdStopsItsPullRequest :
    step orchestrator (queueOf [ownerKeptHeld, agentBehind]) ownerKeptHeld = .stop .held := by
  decide +kernel
theorem holdLetsTheLineMoveOn :
    plan (queueOf [ownerKeptHeld, agentBehind]) = .push 149 "bbb" "br" := by decide +kernel
theorem redGateStopsItsPullRequest :
    step orchestrator (queueOf [agentPushedRed]) agentPushedRed = .stop (.stuck .red) := by
  decide +kernel
theorem redGateYieldsToTheLandingInFlight :
    plan (queueOf [agentPushedRed, agentPushedGatePending]) = .idle := by decide +kernel
theorem rerunGateTurnsGreenAndMerges :
    step orchestrator (queueOf [{ agentPushedRed with gate := .success }])
      { agentPushedRed with gate := .success } = .merge "br" := by decide +kernel
theorem replayThatChangesContentIsStuck :
    step orchestrator (queueOf [{ ownerKeptBehind with base := .clean "xx" }, agentBehind])
      { ownerKeptBehind with base := .clean "xx" } = .stop (.stuck .contentChanged) := by
  decide +kernel
theorem replayThatChangesContentLetsTheLineMoveOn :
    plan (queueOf [{ ownerKeptBehind with base := .clean "xx" }, agentBehind]) =
      .push 149 "bbb" "br" := by decide +kernel
theorem conflictIsStuck :
    step orchestrator (queueOf [{ ownerKeptBehind with base := .conflict }])
      { ownerKeptBehind with base := .conflict } = .stop (.stuck .conflict) := by decide +kernel
theorem conflictPushesNothing :
    plan (queueOf [{ ownerKeptBehind with base := .conflict }]) = .idle := by decide +kernel
theorem unreadBaseLetsTheLineMoveOn :
    plan (queueOf [{ ownerKeptBehind with base := .unread }, agentBehind]) =
      .push 149 "bbb" "br" := by decide +kernel
theorem headAlreadyOnMainIsStuck :
    step orchestrator (queueOf [{ ownerKeptBehind with base := .mergedMain }])
      { ownerKeptBehind with base := .mergedMain } = .stop (.stuck .historyError) := by
  decide +kernel
theorem headAlreadyOnMainLetsTheLineMoveOn :
    plan (queueOf [{ ownerKeptBehind with base := .mergedMain }, agentBehind]) =
      .push 149 "bbb" "br" := by decide +kernel
def agentBehindNewer : Obs :=
  { agentBehind with pr := 147, head := "ddd", ids := [("ddd", "id-d"), ("dr", "id-d")],
                     base := .clean "dr", verdicts := [⟨760, "ddd", verifier, "sonnet", .pass⟩],
                     words := [.agentLand orchestrator ⟨820, "ddd", false⟩] }
theorem olderAgentEntryIsPushedFirst :
    plan (queueOf [agentBehindNewer, agentBehind]) = .push 149 "bbb" "br" := by decide +kernel
theorem newContentRetiresTheOwnerWord :
    plan (queueOf [ownerKeptNewContent, agentBehind]) = .push 149 "bbb" "br" := by
  decide +kernel
theorem unenforcedPushesNothing :
    plan (queueOf [{ ownerKeptBehind with enforced := false },
      { agentBehind with enforced := false }]) = .idle := by decide +kernel
theorem unenforcedStopsTheStep :
    step orchestrator [] { agentBehind with enforced := false } = .stop .unenforced := by
  decide +kernel
theorem unverifiedPushesNothing :
    plan (queueOf [{ agentBehind with verdicts := [] }]) = .idle := by decide +kernel
theorem unverifiedIsNotEligible :
    step orchestrator (queueOf [{ agentBehind with verdicts := [] }])
      { agentBehind with verdicts := [] } = .stop .notEligible := by decide +kernel
theorem undelegatedTeammateCannotQueue :
    ({ agentBehind with words := [.agentLand orchestrator agentMark,
        .agentLand undelegated ⟨810, "bbb", false⟩] } : Obs).entries =
      [⟨149, agentMark, .agent orchestrator⟩] := by decide +kernel
theorem unreadPathsAreKept : ({ agentBehind with paths := none } : Obs).kept = true := by
  decide +kernel
theorem keptPathsByName :
    [keptPath "plan/phase-2.md", keptPath "examples/acme/models.lock",
      keptPath "core/Mitos/Chain.lean", keptPath "lakefile.toml",
      keptPath "eval/score/lakefile.toml"] = [true, true, false, true, false] := by
  decide +kernel
theorem criticalPathsByName :
    [criticalPath "plan/phase-2.md", criticalPath ".claude/skills/x.md",
      criticalPath "gate/Main.lean"] = [false, false, true] := by decide +kernel
theorem ruleFilesAreKeptButNotCritical :
    [".claude/settings.json", ".cursor/rules/x.mdc", "plan/phase-2.md", "CLAUDE.md",
      "docs/process.md"].map (fun p => (keptPath p, criticalPath p)) =
      [(true, false), (true, false), (true, false), (true, false), (true, false)] := by
  decide +kernel
theorem trustTreesAreCritical :
    ["gate/Main.lean", "eval/cheats/sorry/expect", ".github/workflows/ci.yml",
      "core/Mitos/Core/Resolve.lean", "core/Challenge/Resolver.lean"].map
      (fun p => (keptPath p, criticalPath p)) =
      [(true, true), (true, true), (true, true), (true, true), (true, true)] := by
  decide +kernel
theorem trustFilesAreCritical :
    ["lean-toolchain", "lakefile.toml", "core/lakefile.toml", "lake-manifest.json",
      "core/lake-manifest.json", "core/Mitos/Core.lean",
      "core/comparator.json", "statements.lock", "models.lock", "examples/acme/statements.lock",
      "examples/acme/models.lock"].map (fun p => (keptPath p, criticalPath p)) =
      [(true, true), (true, true), (true, true), (true, true), (true, true), (true, true),
        (true, true), (true, true), (true, true), (true, true), (true, true)] := by
  decide +kernel
theorem nearMissesAreNotKept :
    ["gateway/x.lean", "eval/cheatsheet.md", "core/Mitos/CoreX.lean", "plans/x.md",
      "docs/process.md.orig", "xCLAUDE.md", "lean-toolchain.bak", "xstatements.lock",
      "xmodels.lock"].map keptPath =
      [false, false, false, false, false, false, false, false, false] := by
  decide +kernel
theorem nonJudgeManifestsAreNotKeptOrCritical :
    ["eval/score/lake-manifest.json", "eval/mutants/lake-manifest.json",
      "eval/diff/lake-manifest.json", "examples/acme/lake-manifest.json",
      "lake-manifest.json.bak", "core/lake-manifest.json.bak"].map
      (fun p => (keptPath p, criticalPath p)) =
      [(false, false), (false, false), (false, false), (false, false), (false, false),
        (false, false)] := by
  decide +kernel
theorem unreadPathsAreCritical : ({ agentBehind with paths := none } : Obs).critical = true := by
  decide +kernel
theorem unreadPathsNeedAnOpusPass : ({ agentBehind with paths := none } : Obs).covered = false := by
  decide +kernel

def verifierSonnet : Teammate := ⟨"claude", "verifier-sonnet"⟩
def reviewerOpus : Teammate := ⟨"claude", "reviewer-opus"⟩
def root : Teammate := ⟨"claude", "root"⟩
def holderOpus : Teammate := ⟨"claude", "worker-opus"⟩

def opusWrittenReady : Obs :=
  { pr := 201, updatable := true, enforced := true, head := "h", pushes := [],
    ids := [("h", "id-h"), ("g", "id-g")], paths := some ["core/Mitos/Chain.lean"],
    base := .current, gate := .success, author := some ⟨holderOpus, .reported "opus"⟩,
    verdicts := [⟨10, "h", verifierSonnet, "sonnet", .pass⟩],
    delegates := [orchestrator], words := [.agentLand orchestrator ⟨30, "h", false⟩], rest := true }
def onTrustPath (o : Obs) : Obs := { o with paths := some ["gate/Main.lean"] }
def behindMain (o : Obs) : Obs :=
  { o with base := .clean "h2", ids := [("h", "id-h"), ("h2", "id-h")] }

theorem sonnetPassCoversOpusWrittenWork : opusWrittenReady.covered = true := by decide +kernel
theorem coveredOnMainMerges :
    step orchestrator (queueOf [opusWrittenReady]) opusWrittenReady = .merge "h" := by
  decide +kernel
theorem coveredBehindMainIsPushed :
    plan (queueOf [behindMain opusWrittenReady]) = .push 201 "h" "h2" := by decide +kernel
theorem passAboutOtherContentCoversNothing :
    ({ opusWrittenReady with verdicts := [⟨10, "g", verifierSonnet, "sonnet", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem passStillCoversAfterTheUpdaterPush : agentPushedGatePending.covered = true := by
  decide +kernel
theorem aPushByAnyoneElseDoesNotCarryThePass :
    ({ agentPushedGatePending with pushes := [⟨false, "ccc", "cc2"⟩] } : Obs).covered =
      false := by decide +kernel
theorem aHeadWithoutAContentIdIsNotCovered :
    ({ opusWrittenReady with ids := [] } : Obs).covered = false := by decide +kernel
theorem authorsOwnPassCoversNothing :
    ({ opusWrittenReady with verdicts := [⟨10, "h", holderOpus, "sonnet", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem passOnTheAuthorsModelCoversNothing :
    ({ opusWrittenReady with verdicts := [⟨10, "h", reviewerOpus, "opus", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem builderOwnPassCoversNothing :
    ({ agentBehind with verdicts := [⟨750, "bbb", grokBuilder, "sonnet", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem passByAnotherJudgeOnTheAuthorsModelCoversNothing :
    ({ agentBehind with verdicts := [⟨750, "bbb", verifier, "grok", .pass⟩] } :
      Obs).covered = false := by decide +kernel
def passedThenFailed : Obs :=
  { opusWrittenReady with verdicts :=
    [⟨10, "h", verifierSonnet, "sonnet", .pass⟩, ⟨20, "h", reviewerOpus, "opus", .fail⟩] }
theorem failFromTheAuthorsModelBlocks : passedThenFailed.covered = false := by decide +kernel
theorem failStopsTheStep :
    step orchestrator (queueOf [passedThenFailed]) passedThenFailed = .stop .notEligible := by
  decide +kernel
theorem failedBehindMainIsNotPushed : plan (queueOf [behindMain passedThenFailed]) = .idle := by
  decide +kernel
theorem holdFromTheAuthorsModelBlocks :
    ({ opusWrittenReady with verdicts :=
      [⟨10, "h", verifierSonnet, "sonnet", .pass⟩,
        ⟨20, "h", reviewerOpus, "opus", .hold⟩] } : Obs).covered = false := by decide +kernel
theorem olderFailBlocksAnotherJudgesNewerPass :
    ({ opusWrittenReady with verdicts :=
      [⟨5, "h", reviewerOpus, "opus", .fail⟩,
        ⟨10, "h", verifierSonnet, "sonnet", .pass⟩] } : Obs).covered = false := by decide +kernel
theorem authorsOwnHoldBlocks :
    ({ opusWrittenReady with verdicts :=
      opusWrittenReady.verdicts ++ [⟨20, "h", holderOpus, "opus", .hold⟩] } : Obs).covered =
      false := by decide +kernel
theorem judgesNewerPassLiftsItsOwnFail :
    ({ passedThenFailed with verdicts :=
      passedThenFailed.verdicts ++ [⟨25, "h", reviewerOpus, "opus", .pass⟩] } : Obs).covered =
      true := by decide +kernel
theorem anotherJudgesNewerPassKeepsTheFail :
    ({ passedThenFailed with verdicts :=
      passedThenFailed.verdicts ++ [⟨25, "h", verifierSonnet, "sonnet", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem failAboutOtherContentIsIgnored :
    ({ opusWrittenReady with verdicts :=
      opusWrittenReady.verdicts ++ [⟨20, "g", reviewerOpus, "opus", .fail⟩] } : Obs).covered =
      true := by decide +kernel
def criticalTwoPasses : Obs :=
  onTrustPath { opusWrittenReady with verdicts :=
    [⟨10, "h", verifierSonnet, "sonnet", .pass⟩, ⟨11, "h", verifierOpus, "opus", .pass⟩] }
theorem criticalWithAnOpusPassIsCovered : criticalTwoPasses.covered = true := by decide +kernel
theorem criticalWithoutAnOpusPassIsNotCovered :
    (onTrustPath opusWrittenReady).covered = false := by decide +kernel
def criticalAuthoredByVerifierOpus : Obs :=
  onTrustPath { criticalTwoPasses with author := some ⟨verifierOpus, .reported "opus"⟩ }
theorem criticalAuthorsOwnOpusPassIsNotTheOpusPass :
    criticalAuthoredByVerifierOpus.covered = false := by decide +kernel
theorem criticalWithOnlyAnOpusPassOnTheAuthorsModelIsNotCovered :
    (onTrustPath { opusWrittenReady with verdicts :=
      [⟨11, "h", verifierOpus, "opus", .pass⟩] }).covered = false := by decide +kernel
def criticalSonnetAuthored : Obs :=
  onTrustPath { opusWrittenReady with author := some ⟨holderOpus, .reported "sonnet"⟩,
                                      verdicts := [⟨11, "h", verifierOpus, "opus", .pass⟩] }
theorem criticalSonnetAuthoredNeedsOnlyOneOpusPass :
    criticalSonnetAuthored.covered = true := by decide +kernel
theorem opusFailBlocks :
    ({ opusWrittenReady with verdicts :=
      opusWrittenReady.verdicts ++ [⟨11, "h", verifierOpus, "opus", .fail⟩] } : Obs).covered =
      false := by decide +kernel
theorem criticalOwnerLandIsPresentedNotMerged :
    step orchestrator (queueOf [{ criticalTwoPasses with words := [.ownerLand ⟨30, "h", true⟩] }])
      { criticalTwoPasses with words := [.ownerLand ⟨30, "h", true⟩] } = .present "h" := by
  decide +kernel
def wordingOnlyByRoot : Obs :=
  { opusWrittenReady with verdicts := [⟨10, "h", root, "opus", .wordingOnly⟩] }
theorem wordingOnlyCovers : wordingOnlyByRoot.covered = true := by decide +kernel
theorem wordingOnlyMerges :
    step orchestrator (queueOf [wordingOnlyByRoot]) wordingOnlyByRoot = .merge "h" := by
  decide +kernel
theorem wordingOnlyCoversATrustPath : (onTrustPath wordingOnlyByRoot).covered = true := by
  decide +kernel
def failBeforeWordingOnly : Obs :=
  { wordingOnlyByRoot with verdicts :=
    [⟨5, "h", verifierSonnet, "sonnet", .fail⟩, ⟨10, "h", root, "opus", .wordingOnly⟩] }
theorem failBeatsWordingOnly : failBeforeWordingOnly.covered = false := by decide +kernel
theorem holdBeatsWordingOnly :
    ({ wordingOnlyByRoot with verdicts :=
      wordingOnlyByRoot.verdicts ++ [⟨20, "h", verifierSonnet, "sonnet", .hold⟩] } :
      Obs).covered = false := by decide +kernel
theorem ownPassLiftsFailBesideWordingOnly :
    ({ wordingOnlyByRoot with verdicts :=
      [⟨5, "h", verifierSonnet, "sonnet", .fail⟩, ⟨8, "h", verifierSonnet, "sonnet", .pass⟩,
        ⟨10, "h", root, "opus", .wordingOnly⟩] } : Obs).covered = true := by decide +kernel
theorem authorsOwnWordingOnlyCoversNothing :
    ({ wordingOnlyByRoot with verdicts := [⟨10, "h", holderOpus, "opus", .wordingOnly⟩] } :
      Obs).covered = false := by decide +kernel
theorem wordingOnlyAboutOtherContentCoversNothing :
    ({ wordingOnlyByRoot with verdicts := [⟨10, "g", root, "opus", .wordingOnly⟩] } :
      Obs).covered = false := by decide +kernel
theorem newerPassFromTheSameJudgeRetiresItsWordingOnly :
    ({ wordingOnlyByRoot with verdicts :=
      wordingOnlyByRoot.verdicts ++ [⟨20, "h", root, "opus", .pass⟩] } : Obs).covered =
      false := by decide +kernel
def ownerLandedTwoPasses : Obs :=
  { criticalTwoPasses with paths := opusWrittenReady.paths, words := [.ownerLand ⟨30, "h", true⟩] }
def ownerLandedWithoutAuthor : Obs := { ownerLandedTwoPasses with author := none }
theorem ownerLandedTwoPassesAreCovered : ownerLandedTwoPasses.covered = true := by
  decide +kernel
theorem noKnownAuthorCoversNothingDespiteTwoPasses :
    ownerLandedWithoutAuthor.covered = false := by decide +kernel
theorem noKnownAuthorWordingOnlyCoversNothing :
    ({ wordingOnlyByRoot with author := none } : Obs).covered = false := by decide +kernel
theorem noKnownAuthorIsNotEligible :
    step orchestrator (queueOf [ownerLandedWithoutAuthor]) ownerLandedWithoutAuthor =
      .stop .notEligible := by decide +kernel
theorem ownerLandedBehindMainIsPushed :
    plan (queueOf [behindMain ownerLandedTwoPasses]) = .push 201 "h" "h2" := by decide +kernel
theorem noKnownAuthorBehindMainIsNotPushed :
    plan (queueOf [behindMain ownerLandedWithoutAuthor]) = .idle := by decide +kernel

theorem newestOwnerIsTheGreatestIdListedFirst :
    newestOwner [.ownerHold 950, .ownerLand ⟨900, "aaa", true⟩] = some (.ownerHold 950) := by
  decide +kernel
theorem newestOwnerIsTheGreatestIdListedLast :
    newestOwner [.ownerLand ⟨900, "aaa", true⟩, .ownerHold 950] = some (.ownerHold 950) := by
  decide +kernel
theorem holdListedFirstStillHolds :
    ({ ownerKeptBehind with words := [.ownerHold 950, .ownerLand ownerKeptMark] } :
      Obs).entries = [] := by decide +kernel
theorem newerLandListedFirstStillStands :
    ({ ownerKeptBehind with words := [.ownerLand ⟨960, "aaa", true⟩, .ownerHold 950] } :
      Obs).entries = [⟨153, ⟨960, "aaa", true⟩, .owner⟩] := by decide +kernel

theorem conflictOnCoveredWorkWakesTheHolder :
    wake (fun _ => false) (fun _ => false) (fun _ => true) (.conflictFound 126) =
      .holder 126 := by decide +kernel
theorem conflictOnUncoveredWorkWakesNobody :
    wake (fun _ => false) (fun _ => false) (fun _ => false) (.conflictFound 126) =
      .nobody := by decide +kernel
theorem landWordOutOfLineWakesTheOrchestrator :
    wake (fun _ => false) (fun _ => false) (fun _ => true) (.landWord 126) =
      .orchestrator := by decide +kernel
theorem landWordOnAnAgentEntryWakesNobody :
    wake (fun p => p == 126) (fun _ => false) (fun _ => true) (.landWord 126) = .nobody := by
  decide +kernel
theorem landWordOnTheOwnersWordAloneWakesNobody :
    wake (fun _ => false) (fun p => p == 126) (fun _ => true) (.landWord 126) = .nobody := by
  decide +kernel
theorem greenGateOnAnAgentEntryWakesItsLander :
    wake (fun p => p == 149) (fun _ => false) (fun _ => true) (.gateDone 149 .success) =
      .lander 149 := by decide +kernel
theorem greenGateOnTheOwnersWordAloneWakesNobody :
    wake (fun _ => false) (fun p => p == 153) (fun _ => true) (.gateDone 153 .success) =
      .nobody := by decide +kernel
theorem greenGateOnTheOwnersWordAloneWakesNobodyEvenUncovered :
    wake (fun _ => false) (fun p => p == 153) (fun _ => false) (.gateDone 153 .success) =
      .nobody := by decide +kernel
theorem agentEntryWinsOverTheOwnersWord :
    wake (fun p => p == 149) (fun p => p == 149) (fun _ => true) (.gateDone 149 .success) =
      .lander 149 := by decide +kernel
theorem greenGateOutOfLineWakesNobody :
    wake (fun p => p == 149) (fun _ => false) (fun _ => true) (.gateDone 153 .success) =
      .nobody := by decide +kernel
theorem redGateOnAnAgentEntryWakesTheHolder :
    wake (fun p => p == 149) (fun _ => false) (fun _ => true) (.gateDone 149 .failure) =
      .holder 149 := by decide +kernel
theorem redGateOnTheOwnersWordAloneWakesTheHolder :
    wake (fun _ => false) (fun p => p == 153) (fun _ => true) (.gateDone 153 .failure) =
      .holder 153 := by decide +kernel
theorem unfinishedGateOnTheOwnersWordAloneWakesTheOrchestrator :
    [Gate.cancelled, .skipped, .pending, .missing].map (fun g =>
      wake (fun _ => false) (fun p => p == 153) (fun _ => true) (.gateDone 153 g)) =
      [.orchestrator, .orchestrator, .orchestrator, .orchestrator] := by decide +kernel
theorem unfinishedGateOnTheOwnersWordAloneWakesTheOrchestratorEvenUncovered :
    [Gate.cancelled, .skipped, .pending, .missing].map (fun g =>
      wake (fun _ => false) (fun p => p == 153) (fun _ => false) (.gateDone 153 g)) =
      [.orchestrator, .orchestrator, .orchestrator, .orchestrator] := by decide +kernel
theorem botReviewOfUncoveredWorkWakesTheHolder :
    wake (fun _ => false) (fun _ => false) (fun _ => false) (.botReviewed 149) = .holder 149 := by
  decide +kernel
theorem unfinishedGateOnUncoveredWorkOutOfLineWakesTheHolder :
    wake (fun _ => false) (fun _ => false) (fun _ => false) (.gateDone 149 .cancelled) =
      .holder 149 := by decide +kernel
theorem otherOwnerSpeechWakesTheOrchestrator :
    wake (fun _ => false) (fun p => p == 153) (fun _ => true) (.ownerSpoke 153) =
      .orchestrator := by decide +kernel
theorem updaterPushWakesNobody :
    wake (fun p => p == 149) (fun _ => false) (fun _ => true) (.updaterPushed 149) =
      .nobody := by decide +kernel
theorem mainMovedWakesNobody :
    wake (fun _ => false) (fun _ => false) (fun _ => true) .mainMoved = .nobody := by
  decide +kernel

theorem snapshotGreenGateOnTheOwnersEntryWakesNobody :
    wakeOf [ownerKeptBehind, agentBehind, agentPushedGatePending] (.gateDone 153 .success) =
      .nobody := by decide +kernel
theorem snapshotGreenGateOnAnAgentEntryWakesItsLander :
    wakeOf [ownerKeptBehind, agentBehind, agentPushedGatePending] (.gateDone 149 .success) =
      .lander 149 := by decide +kernel
theorem snapshotRedGateOnTheOwnersEntryWakesTheHolder :
    wakeOf [ownerKeptBehind, agentBehind, agentPushedGatePending] (.gateDone 153 .failure) =
      .holder 153 := by decide +kernel
theorem snapshotCancelledGateOnTheOwnersEntryWakesTheOrchestrator :
    wakeOf [{ ownerKeptPushed with gate := .cancelled }, agentBehind] (.gateDone 153 .cancelled) =
      .orchestrator := by decide +kernel
theorem snapshotSkippedGateOnTheOwnersEntryWakesTheOrchestrator :
    wakeOf [{ ownerKeptPushed with gate := .skipped }, agentBehind] (.gateDone 153 .skipped) =
      .orchestrator := by decide +kernel
theorem cancelledGateOnTheOwnersEntryIsRerun :
    step orchestrator (queueOf [{ ownerKeptPushed with gate := .cancelled }, agentBehind])
      { ownerKeptPushed with gate := .cancelled } = .awaitGate "ar" := by decide +kernel
theorem snapshotGreenGateOnAStuckEntryWakesNobody :
    wakeOf [{ agentBehind with base := .conflict }] (.gateDone 149 .success) = .nobody := by
  decide +kernel
theorem snapshotOwnerAndAgentWordsWakeTheLander :
    wakeOf [{ agentBehind with words :=
      [.agentLand orchestrator agentMark, .ownerLand ⟨810, "bbb", true⟩] }] (.gateDone 149 .success) =
      .lander 149 := by decide +kernel

def bare : Mark := ⟨900, "aaa", false⟩
def bareKeptBehind : Obs := { ownerKeptBehind with words := [.ownerLand bare] }
def bareKeptOnMain : Obs := { ownerKeptPushed with words := [.ownerLand bare] }
def offKeptOwnerLanded : Obs := { agentOnMain with words := [.ownerLand ⟨810, "bbb", false⟩] }
def approvedThenNewContent : Obs :=
  { ownerKeptPushed with head := "fff", pushes := [⟨false, "ar", "fff"⟩, ⟨true, "aaa", "ar"⟩],
                         ids := [("aaa", "id-a"), ("ar", "id-a"), ("fff", "id-f")],
                         verdicts := [⟨870, "fff", verifierOpus, "opus", .pass⟩,
                           ⟨871, "fff", verifier, "sonnet", .pass⟩] }
def approvedJudgedOnTheAuthorsModel : Obs :=
  { ownerKeptPushed with paths := some ["core/Mitos/Chain.lean", "CLAUDE.md"],
                         author := some ⟨grokBuilder, .reported "sonnet"⟩,
                         verdicts := [⟨851, "aaa", verifier, "sonnet", .pass⟩] }
def secondApproved : Obs :=
  { ownerKeptBehind with pr := 154, words := [.ownerLand ⟨901, "aaa", true⟩] }

theorem bareLandOnAKeptPathIsNoEntry : bareKeptBehind.entries = [] := by decide +kernel
theorem bareLandOnAKeptPathIsNotPushed :
    plan (queueOf [bareKeptBehind, agentBehind]) = .push 149 "bbb" "br" := by decide +kernel
theorem bareLandOnAKeptPathIsNotMerged : plan (queueOf [bareKeptOnMain]) = .idle := by
  decide +kernel
theorem bareLandOnAKeptPathDoesNotHoldTheLine :
    plan (queueOf [bareKeptOnMain, secondApproved]) = .push 154 "aaa" "ar" := by decide +kernel
theorem bareLandOnUnreadPathsIsNotMerged :
    plan (queueOf [{ bareKeptOnMain with paths := none }]) = .idle := by decide +kernel
theorem bareLandOffEveryKeptPathIsMerged :
    plan (queueOf [offKeptOwnerLanded]) = .merge 149 "bbb" := by decide +kernel
theorem agentStepOnAnApprovedKeptPathIsStillPresent :
    step orchestrator (queueOf [ownerKeptPushed]) ownerKeptPushed = .present "ar" := by
  decide +kernel
theorem agentEntryIsNeverThePlannedMerge : plan (queueOf [agentOnMain]) = .idle := by
  decide +kernel
theorem agentWordOnAKeptPathMergesNothing :
    plan (queueOf [{ ownerKeptPushed with words := [.agentLand orchestrator ownerKeptMark] }]) =
      .idle := by decide +kernel
theorem approvalOfAnOlderCommitDoesNotReachNewContent :
    plan (queueOf [approvedThenNewContent]) = .idle := by decide +kernel
theorem approvalOfTheNewContentMerges :
    plan (queueOf [{ approvedThenNewContent with words := [.ownerLand ownerKeptMark,
      .ownerLand ⟨960, "fff", true⟩] }]) = .merge 153 "fff" := by decide +kernel
theorem approvalNamingAnUnknownCommitMergesNothing :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ⟨900, "zzz", true⟩] }]) =
      .idle := by decide +kernel
theorem holdAfterTheApprovalMergesNothing :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark,
      .ownerHold 950] }]) = .idle := by decide +kernel
theorem laterOwnerCommentRetiresTheApproval :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark,
      .ownerSpoke 950] }]) = .idle := by decide +kernel
theorem approvalTypedAgainAfterSpeakingMerges :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerSpoke 950,
      .ownerLand ⟨960, "ar", true⟩] }]) = .merge 153 "ar" := by decide +kernel
def heldThenSpoke : Obs :=
  { agentOnMain with words := [.agentLand orchestrator agentMark, .ownerHold 900,
      .ownerSpoke 950] }
theorem laterOwnerCommentDoesNotLiftAHold :
    step orchestrator (queueOf [heldThenSpoke]) heldThenSpoke = .stop .held := by decide +kernel
theorem laterOwnerCommentLeavesAHeldPullRequestWithNoEntry : heldThenSpoke.entries = [] := by
  decide +kernel
theorem laterOwnerCommentDoesNotLetAHeldBranchBePushed :
    plan (queueOf [{ agentBehind with words := [.agentLand orchestrator agentMark, .ownerHold 900,
      .ownerSpoke 950] }]) = .idle := by decide +kernel
theorem laterOwnerCommentDoesNotReviveAnOlderApproval :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark,
      .ownerLand ⟨940, "zzz", true⟩, .ownerSpoke 950] }]) = .idle := by decide +kernel
theorem ownerCommentBeforeTheApprovalDoesNotRetireIt :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerSpoke 850,
      .ownerLand ownerKeptMark] }]) = .merge 153 "ar" := by decide +kernel
theorem laterOwnerCommentRetiresABareLandOffKeptPathsToo :
    plan (queueOf [{ offKeptOwnerLanded with words := [.ownerLand ⟨810, "bbb", false⟩,
      .ownerSpoke 950] }]) = .idle := by decide +kernel
theorem bareLandAfterAnApprovalStandsForNothing :
    plan (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark,
      .ownerLand ⟨950, "ar", false⟩] }]) = .idle := by decide +kernel
theorem holdThenOwnerCommentStaysHeldOnAKeptPath :
    step orchestrator
      (queueOf [{ ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerHold 950,
        .ownerSpoke 960] }])
      { ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerHold 950,
        .ownerSpoke 960] } = .stop .held := by decide +kernel
theorem laterOwnerCommentLeavesAnAgentLandingAlone :
    step orchestrator
      (queueOf [{ agentOnMain with words := [.agentLand orchestrator agentMark,
        .ownerSpoke 950] }])
      { agentOnMain with words := [.agentLand orchestrator agentMark, .ownerSpoke 950] } =
        .merge "bbb" := by decide +kernel
theorem missingSpecLabelOrUnansweredCommentMergesNothing :
    plan (queueOf [{ ownerKeptPushed with rest := false }]) = .idle := by decide +kernel
theorem draftForkOrStackMergesNothing :
    plan (queueOf [{ ownerKeptPushed with updatable := false }]) = .idle := by decide +kernel
theorem aHeadWithoutAContentIdMergesNothing :
    plan (queueOf [{ ownerKeptPushed with ids := [] }]) = .idle := by decide +kernel
theorem redGateMergesNothing :
    plan (queueOf [{ ownerKeptPushed with gate := .failure }]) = .idle := by decide +kernel
theorem cancelledGateMergesNothing :
    plan (queueOf [{ ownerKeptPushed with gate := .cancelled }]) = .idle := by decide +kernel
theorem unenforcedProtectionMergesNothing :
    plan (queueOf [{ ownerKeptPushed with enforced := false }]) = .idle := by decide +kernel
theorem verdictFromTheAuthorsModelOnlyMergesNothing :
    plan (queueOf [approvedJudgedOnTheAuthorsModel]) = .idle := by decide +kernel
theorem verdictFromAnotherModelLetsTheRulePathMerge :
    plan (queueOf [{ approvedJudgedOnTheAuthorsModel with
      author := some ⟨grokBuilder, .reported "grok"⟩ }]) = .merge 153 "ar" := by decide +kernel
theorem trustPathWithoutAnOpusPassMergesNothing :
    plan (queueOf [{ ownerKeptPushed with
      verdicts := [⟨851, "aaa", verifier, "sonnet", .pass⟩] }]) = .idle := by decide +kernel
theorem laterFailMergesNothing :
    plan (queueOf [{ ownerKeptPushed with
      verdicts := ownerKeptPushed.verdicts ++ [⟨990, "ar", verifier, "sonnet", .fail⟩] }]) =
      .idle := by decide +kernel
theorem oneMergeAtATimeTheLandingOnMainFirst :
    plan (queueOf [secondApproved, ownerKeptPushed]) = .merge 153 "ar" := by decide +kernel

theorem aBareLandOnAKeptPathIsUnnamed : bareKeptOnMain.word = .unnamed := by decide +kernel
theorem aBareLandOffTheKeptPathsStands : offKeptOwnerLanded.word = .stands := by decide +kernel
theorem anApprovalStands : ownerKeptPushed.word = .stands := by decide +kernel
theorem aLaterCommentIsSpoke :
    ({ ownerKeptPushed with words := [.ownerLand ownerKeptMark, .ownerSpoke 950] } : Obs).word =
      .spoke := by decide +kernel
theorem anApprovalOfOlderContentIsStale : approvedThenNewContent.word = .stale := by decide +kernel
theorem aHoldIsHeld : ownerKeptHeld.word = .held := by decide +kernel
theorem noOwnerWordIsNone : agentBehind.word = .none := by decide +kernel


def gptAuthoredCritical : Obs :=
  { criticalSonnetAuthored with
    author := some ⟨⟨"openai", "builder"⟩, .reported "gpt-6.2-astra"⟩
    verdicts := [⟨11, "h", ⟨"claude", "independent-reviewer"⟩, "claude-opus-4-6", .pass⟩] }

theorem aTruthfulGptAuthorCanUseOneIndependentOpusPass :
    gptAuthoredCritical.covered = true := by decide +kernel

theorem anOpusNameCannotAdmitAnOpenAiVerifier :
    ({ gptAuthoredCritical with verdicts :=
      [⟨11, "h", ⟨"openai", "verifier-opus"⟩, "gpt-6.2-sol", .pass⟩] } : Obs).covered = false := by
  decide +kernel

theorem anInheritedAuthorIsUnknown :
    ({ gptAuthoredCritical with author := some ⟨⟨"openai", "builder"⟩, .reported "inherited"⟩ } : Obs).covered =
      false := by decide +kernel

theorem fullSonnetAcrossAuthorSystemsIsStillTheAuthorsModel :
    ({ approvedJudgedOnTheAuthorsModel with
      author := some ⟨grokBuilder, .reported "claude-sonnet-4-6"⟩ } : Obs).covered = false := by decide +kernel

def holderFable : Teammate := ⟨"claude", "worker-fable"⟩
def verifierFable : Teammate := ⟨"claude", "verifier-fable"⟩

def fableWrittenReady : Obs :=
  { opusWrittenReady with author := some ⟨holderFable, .reported "claude-fable-5-2"⟩,
                          verdicts := [⟨10, "h", verifierOpus, "claude-opus-5-5", .pass⟩] }
def criticalFableAuthored : Obs := onTrustPath fableWrittenReady

theorem anOpusPassCoversFableWrittenWork : fableWrittenReady.covered = true := by decide +kernel
theorem anOpusPassCoversCriticalFableWrittenWork : criticalFableAuthored.covered = true := by
  decide +kernel
theorem aFablePassCoversNoFableWrittenWork :
    ({ fableWrittenReady with verdicts := [⟨10, "h", verifierFable, "claude-fable-5-3", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem aFableFailBlocksFableWrittenWork :
    ({ criticalFableAuthored with verdicts :=
      criticalFableAuthored.verdicts ++ [⟨20, "h", verifierFable, "claude-fable-5-2", .fail⟩] } :
      Obs).covered = false := by decide +kernel
theorem aFablePassCoversOpusWrittenWork :
    ({ opusWrittenReady with verdicts := [⟨10, "h", verifierFable, "claude-fable-5-2", .pass⟩] } :
      Obs).covered = true := by decide +kernel
theorem aFablePassIsNotTheCriticalOpusPass :
    (onTrustPath { opusWrittenReady with verdicts :=
      [⟨10, "h", verifierFable, "claude-fable-5-2", .pass⟩] }).covered = false := by decide +kernel
theorem aFablePassIsNotTheCriticalOpusPassForASonnetAuthor :
    ({ criticalSonnetAuthored with verdicts := [⟨11, "h", verifierFable, "claude-fable-5-2", .pass⟩] } :
      Obs).covered = false := by decide +kernel
theorem criticalOpusWorkUsesAFablePassAndAnotherOpusPass :
    (onTrustPath { opusWrittenReady with verdicts :=
      [⟨10, "h", verifierFable, "claude-fable-5-2", .pass⟩,
        ⟨11, "h", verifierOpus, "claude-opus-5-5", .pass⟩] }).covered = true := by decide +kernel
theorem aBareFableNameIsTheFableFamily :
    ({ fableWrittenReady with verdicts := [⟨10, "h", verifierFable, "fable", .pass⟩] } :
      Obs).covered = false := by decide +kernel

/-! ### The place in line on 29 Nov 2026: #714 and #716, with their real comment ids and heads

A reader places a comment's word at twice its id. Both pull requests were behind `main` e49e025
all afternoon, and both were the owner's. -/

def prOwnerOpus : Teammate := ⟨"claude", "pr-owner-opus"⟩
def rulePaths : List String :=
  [".agents/scripts/agents-roster.tsv", ".agents/skills/kitimark-mode/SKILL.md",
    ".claude/skills/kitimark-mode/SKILL.md"]

def pr714 : Obs :=
  { pr := 714, updatable := true, enforced := true, head := "74ded2a", pushes := [],
    ids := [("74ded2a", "id-714"), ("e96650d", "id-714")], paths := some rulePaths,
    base := .clean "e96650d", gate := .success,
    author := some ⟨prOwnerOpus, .reported "opus"⟩,
    verdicts := [⟨2 * 7254635218, "74ded2a", verifierSonnet, "sonnet", .pass⟩],
    delegates := [orchestrator], words := [.ownerLand ⟨2 * 7256907970, "74ded2a", true⟩],
    rest := true }
def pr714again : Obs :=
  { pr714 with words := pr714.words ++ [.ownerLand ⟨2 * 7257959677, "74ded2a", true⟩] }
def pr716before : Obs :=
  { pr714 with
    pr := 716
    head := "c56dfc9"
    ids := [("c56dfc9", "id-716"), ("564a4ac", "id-716")]
    base := .clean "564a4ac"
    verdicts := [⟨2 * 7254608688, "c56dfc9", verifierSonnet, "sonnet", .pass⟩]
    words := [.ownerHold (2 * 7254622959), .ownerLand ⟨2 * 7254695188, "c56dfc9", true⟩] }
def pr716 : Obs :=
  { pr716before with
    words := pr716before.words ++ [.ownerLand ⟨2 * 7256915056, "c56dfc9", true⟩] }

def rankByNewestWord (e : Entry) (o : Obs) : Nat × Nat × Nat :=
  (if e.lander.isOwner then 0 else 1, if o.base == .current then 0 else 1, e.mark.said)

def nextByNewestWord : Queue → Option (Entry × Obs)
  | [] => none
  | x :: rest =>
    match nextByNewestWord rest with
    | none => if landable x then some x else none
    | some y =>
      if landable x && before (rankByNewestWord x.1 x.2) (rankByNewestWord y.1 y.2) then some x
      else some y

/-- The newest-word order reproduces both flips of the day. The repeat `/land` on #716 at 13:56:17
moved the front from #716 to #714 (run 46270008209 planned the push of #714 at 14:00:28). The
repeat on #714 at 15:16:31 moved it back to #716 (run 46277486385 planned the push of #716 at
15:17:17). -/
theorem todayTheNewestWordFlipsAtEachRepeat :
    (nextByNewestWord (queueOf [pr714, pr716before])).map (·.2.pr) = some 716 ∧
      (nextByNewestWord (queueOf [pr714, pr716])).map (·.2.pr) = some 714 ∧
      (nextByNewestWord (queueOf [pr714again, pr716])).map (·.2.pr) = some 716 := by
  decide +kernel
/-- The 13:56:17 repeat `/land` on #716 no longer flips the front: #716, in line since 10:49:40, is
next before it and after it. -/
theorem placeRuleKeeps716NextAt1356 :
    (next (queueOf [pr714, pr716before])).map (·.2.pr) = some 716 ∧
      (next (queueOf [pr714, pr716])).map (·.2.pr) = some 716 := by decide +kernel
/-- The 15:16:31 repeat `/land` on #714 no longer flips the front: the plan at 15:17 is the plan at
14:00, the push of #716's replay. -/
theorem today1517The714RepeatNoLongerFlipsTheFront :
    plan (queueOf [pr714again, pr716]) = plan (queueOf [pr714, pr716]) ∧
      plan (queueOf [pr714again, pr716]) = .push 716 "c56dfc9" "564a4ac" := by decide +kernel
theorem the714WaitsFor716BeforeAndAfterItsRepeat :
    step orchestrator (queueOf [pr714, pr716]) pr714 = .wait 716 ∧
      step orchestrator (queueOf [pr714again, pr716]) pr714again = .wait 716 := by decide +kernel
theorem the714RepeatKeepsItsPlace :
    place pr714again ⟨2 * 7257959677, "74ded2a", true⟩ =
        place pr714 ⟨2 * 7256907970, "74ded2a", true⟩ ∧
      place pr714 ⟨2 * 7256907970, "74ded2a", true⟩ = 2 * 7256907970 := by decide +kernel
theorem the716RepeatKeepsItsPlace :
    place pr716 ⟨2 * 7256915056, "c56dfc9", true⟩ =
        place pr716before ⟨2 * 7254695188, "c56dfc9", true⟩ ∧
      place pr716before ⟨2 * 7254695188, "c56dfc9", true⟩ = 2 * 7254695188 := by decide +kernel
theorem holdThenLandStartsANewPlace :
    place { pr714again with words := [.ownerLand ⟨2 * 7256907970, "74ded2a", true⟩,
      .ownerHold (2 * 7257000000), .ownerLand ⟨2 * 7257959677, "74ded2a", true⟩] }
      ⟨2 * 7257959677, "74ded2a", true⟩ = 2 * 7257959677 := by decide +kernel
theorem laterCommentThenLandStartsANewPlace :
    place { pr714again with words := [.ownerLand ⟨2 * 7256907970, "74ded2a", true⟩,
      .ownerSpoke (2 * 7257000000), .ownerLand ⟨2 * 7257959677, "74ded2a", true⟩] }
      ⟨2 * 7257959677, "74ded2a", true⟩ = 2 * 7257959677 := by decide +kernel
theorem newContentStartsANewPlace :
    place { pr714again with words := [.ownerLand ⟨2 * 7256907970, "old", true⟩,
      .ownerLand ⟨2 * 7257959677, "74ded2a", true⟩] } ⟨2 * 7257959677, "74ded2a", true⟩ =
      2 * 7257959677 := by decide +kernel
theorem agentWordKeepsThePlace :
    place { pr714again with words := [.ownerLand ⟨2 * 7256907970, "74ded2a", true⟩,
      .agentLand orchestrator ⟨2 * 7257000000, "74ded2a", false⟩,
      .ownerLand ⟨2 * 7257959677, "74ded2a", true⟩] }
      ⟨2 * 7257959677, "74ded2a", true⟩ = 2 * 7256907970 := by decide +kernel
theorem holdAndLandAgainGoesBehind :
    (next (queueOf [pr714, { pr716 with words := pr716.words ++
      [.ownerHold (2 * 7258000000), .ownerLand ⟨2 * 7258000001, "c56dfc9", true⟩] }])).map
      (·.2.pr) = some 714 := by decide +kernel
def pr714handRebased : Obs :=
  { pr714again with
    head := "r714"
    base := .current
    gate := .pending
    pushes := [⟨true, "74ded2a", "r714"⟩]
    ids := [("74ded2a", "id-714"), ("r714", "id-714")] }
theorem aHandRebaseJumpsTheLine :
    (next (queueOf [pr714handRebased, pr716])).map (·.2.pr) = some 714 := by decide +kernel

/-! ### The write on 29 Nov 2026 -/

/-- R2 and R3 at 15:17: the write is the push of #716's replay, pinned to the head it read and to
the `main` the run read, e49e025. -/
theorem placeRulePlansThe716Push :
    write (some "e49e025") (queueOf [pr714again, pr716]) =
      .push 716 "c56dfc9" "564a4ac" (some "e49e025") := by decide +kernel
theorem aSnapshotWithoutMainPinsNoMain :
    write none (queueOf [pr714again, pr716]) = .push 716 "c56dfc9" "564a4ac" none := by
  decide +kernel
/-- A cancelled `gate` at the front of the owner's lane is re-run by the write, not left for an
agent. -/
theorem cancelledGateIsRerun :
    write (some "e49e025") (queueOf [{ pr716 with base := .current, gate := .cancelled }]) =
      .rerun 716 "c56dfc9" := by decide +kernel
def pr714conflict : Obs := { pr714again with base := .conflict }
/-- R4 at 19:12:57: #716 has merged and #714's replay conflicts in the roster. The line has no
next, nothing is written, and #714 answers `Stopped: conflict` (run 46299547781). -/
theorem after716The714ConflictLeavesTheLine :
    next (queueOf [pr714conflict]) = none ∧
      write (some "c452243") (queueOf [pr714conflict]) = .idle ∧
      step orchestrator (queueOf [pr714conflict]) pr714conflict = .stop (.stuck .conflict) := by
  decide +kernel
def pr716green : Obs := { pr716 with base := .current, gate := .success }
/-- R7: green on `main`'s tip, #716 is merged. A second run that reads it closed writes nothing for
it, and pushes #714 next. -/
theorem the716MergeIsNotRepeated :
    write (some "e49e025") (queueOf [pr714again, pr716green]) =
        .merge 716 "c56dfc9" (some "e49e025") ∧
      write (some "c452243") (queueOf [pr714again, { pr716green with updatable := false }]) =
        .push 714 "74ded2a" "e96650d" (some "c452243") := by decide +kernel
/-- The state R2 leaves out: a skipped `gate` at the front writes nothing and is not owed. Its end
wakes the orchestrator (`snapshotSkippedGateOnTheOwnersEntryWakesTheOrchestrator`). -/
theorem aSkippedGateAtTheFrontWritesNothing :
    write (some "e49e025") (queueOf [{ ownerKeptPushed with gate := .skipped }]) = .idle ∧
      owed .skipped = false := by decide +kernel
/-- Until the agent lane joins the plan, `land.sh` merges and re-runs for an agent's entry. -/
theorem anAgentsLandingIsLeftToLandSh :
    write (some "e49e025") (queueOf [agentOnMain]) = .idle ∧
      write (some "e49e025") (queueOf [{ agentOnMain with gate := .cancelled }]) = .idle := by
  decide +kernel

def tieFirst : Obs :=
  { ownerKeptBehind with words := [.ownerLand ownerKeptMark, .ownerLand ⟨950, "aaa", true⟩] }
def tieSecond : Obs :=
  { secondApproved with words := [.ownerLand ownerKeptMark, .ownerLand ⟨960, "aaa", true⟩] }
/-- Why `NextIgnoresListingOrder` asks for distinct places: with the place in line, distinct marks
are not enough. `tieFirst` and `tieSecond` have the marks 950 and 960 and the one place 900, and
the listing order breaks the tie. -/
theorem distinctMarksDoNotOrderEqualPlaces :
    ¬∀ q q' : Queue, q.Perm q' → (q.map fun x => x.1.mark.said).Nodup →
      next q = next q' := by
  intro h
  have hp : (queueOf [tieFirst, tieSecond]).Perm (queueOf [tieSecond, tieFirst]) := by
    simp only [queueOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.perm_append_comm
  have hn : ((queueOf [tieFirst, tieSecond]).map fun x => x.1.mark.said).Nodup := by
    decide +kernel
  have h1 : (next (queueOf [tieFirst, tieSecond])).map (·.2.pr) = some 153 := by decide +kernel
  have h2 : (next (queueOf [tieSecond, tieFirst])).map (·.2.pr) = some 154 := by decide +kernel
  rw [h _ _ hp hn, h2] at h1
  cases h1


end Fixture

/-! ## No `sorry`, standard axioms only

`lake build` accepts a `sorry` with a warning, so the build checks it. -/

open Lean in
#eval show CoreM Unit from do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mine := (← getEnv).constants.map₂.foldl (fun acc n c =>
    if c.isTheorem then acc.push n else acc) #[]
  unless mine.any (`MitosGate.Land.Fixture).isPrefixOf do throwError "no fixture theorem found"
  for n in [``pushOnlyNext, ``noEntryNoPush, ``oneLandingAtATime, ``pushKeepsCover,
      ``pushIsNotRepeated, ``mergeIsGated, ``plannedMergeIsGated, ``ownerEntryIsTheirLastWord,
      ``keptEntryIsTheOwners, ``onlyLandOrHoldChangesTheWord, ``wordStandsIsTheEntry,
      ``unenforcedLandsNothing, ``holdWins, ``agentKeepsOwnerWord, ``onlyMergersQueue,
      ``stuckDoesNotBlock, ``nextNeverWaits, ``nextIgnoresListingOrder, ``quietAfterRebase,
      ``unknownAuthorCoversNothing, ``standingFailOrHoldCoversNothing,
      ``coverIsAnotherJudgesWord, ``criticalCoverIsAnOpusPassOrWordingOnly,
      ``mem_queueOf, ``newestOwner_perm, ``toCarry_updaterForcePush,
      ``repeatLandKeepsPlace, ``repeatLandKeepsNext, ``noOvertaking,
      ``distinctIdsGiveDistinctPlaces, ``plan_eq, ``progress, ``skippedGateWakesAnAgent,
      ``pushIsPinned, ``noEntryNoWrite, ``onePushAtATime, ``writtenPushIsNotRepeated,
      ``writtenMergeIsGated, ``rerunIsTheFrontsCancelledGate, ``writeIgnoresListingOrder,
      ``conflictLeavesTheLine, ``noWaitCycle, ``leaseSerializes, ``mergeIsNotRepeated,
      ``Fixture.placeRulePlansThe716Push, ``Fixture.cancelledGateIsRerun,
      ``Fixture.after716The714ConflictLeavesTheLine, ``Fixture.the716MergeIsNotRepeated,
      ``Fixture.aSkippedGateAtTheFrontWritesNothing, ``Fixture.anAgentsLandingIsLeftToLandSh,
      ``Fixture.trustFilesAreCritical, ``Fixture.nonJudgeManifestsAreNotKeptOrCritical,
      ``Fixture.todayTheNewestWordFlipsAtEachRepeat, ``Fixture.placeRuleKeeps716NextAt1356,
      ``Fixture.today1517The714RepeatNoLongerFlipsTheFront,
      ``Fixture.distinctMarksDoNotOrderEqualPlaces] do
    unless mine.contains n do throwError "{n} is not a theorem of this file"
  let mut bad : Array MessageData := #[]
  for n in mine do
    for a in ← collectAxioms n do
      unless standard.contains a do
        bad := bad.push m!"{privateToUserName n} depends on the axiom {a}"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"

end MitosGate.Land
