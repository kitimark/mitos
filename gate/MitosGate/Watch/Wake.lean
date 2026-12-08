module

public import Mathlib.Data.List.Nodup
public import MitosGate.Watch.Shared
public import MitosGate.Watch.Topic
import all Init.Data.ByteArray.Lex

public section

namespace MitosGate.Watch

open Land (Pr)

structure Consumer where
  app : String
  name : String
  deriving DecidableEq, Repr

structure PostRecord where
  place : Place
  id : Nat
  deriving DecidableEq, Repr

inductive Write
  | assign (p : Pr) (login : String)
  | unassign (p : Pr) (login : String)
  | label (p : Pr) (name : String)
  | unlabel (p : Pr) (name : String)
  | merge (p : Pr)
  | close (p : Pr)
  deriving DecidableEq, Repr

structure WriteRecord where
  gen : String
  pollsAtWrite : Nat
  seq : Nat
  write : Write
  deriving DecidableEq, Repr

def WriteRecord.live (gen : String) (ackedPoll : Nat) (r : WriteRecord) : Bool :=
  r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 1)

def WriteRecord.precedes (r s : WriteRecord) : Bool :=
  r.pollsAtWrite < s.pollsAtWrite || (r.pollsAtWrite == s.pollsAtWrite && r.seq ≤ s.seq)

def WriteRecord.insert (r : WriteRecord) : List WriteRecord → List WriteRecord
  | [] => [r]
  | s :: rs => if r.precedes s then r :: s :: rs else s :: WriteRecord.insert r rs

def WriteRecord.inOrder : List WriteRecord → List WriteRecord
  | [] => []
  | r :: rs => WriteRecord.insert r (WriteRecord.inOrder rs)

def liveWrites (gen : String) (ackedPoll : Nat) (rs : List WriteRecord) : List Write :=
  (WriteRecord.inOrder (rs.filter (·.live gen ackedPoll))).map (·.write)

def quiet (recorded : List PostRecord) (p : Post) : Bool :=
  match p.speaker with
  | .typed => false
  | .app _ => recorded.contains ⟨p.place, p.id⟩
  | .untold => recorded.contains ⟨p.place, p.id⟩

def Names.add (n : Names) (x : String) : Names := Names.of (x :: n.items)
def Names.drop (n : Names) (x : String) : Names := Names.of (n.items.filter (· != x))

def PullFacts.apply (p : Pr) (f : PullFacts) : Write → PullFacts
  | .label q x => if q == p then { f with labels := f.labels.add x } else f
  | .unlabel q x => if q == p then { f with labels := f.labels.drop x } else f
  | .assign q x => if q == p then { f with assignees := f.assignees.add x } else f
  | .unassign q x => if q == p then { f with assignees := f.assignees.drop x } else f
  | .merge _ | .close _ => f

def applyWrites (p : Pr) (ws : List Write) (b : PullFacts) : PullFacts :=
  ws.foldl (PullFacts.apply p) b

def Write.about : Write → Pr
  | .assign p _ | .unassign p _ | .label p _ | .unlabel p _ | .merge p | .close p => p

def explains (ws : List Write) : Change → Bool
  | .pull ⟨p, some b, some a⟩ => ws.any (·.about == p) && applyWrites p ws b == a
  | _ => false

def explainsClose (ws : List Write) (c : ClosedPull) : Bool :=
  if c.merged then ws.contains (.merge c.number) else ws.contains (.close c.number)

inductive Conclusion
  | success
  | skipped
  | neutral
  | failure
  | cancelled
  | timedOut
  | actionRequired
  | stale
  | unseen (text : String)
  deriving DecidableEq, Repr

def Conclusion.ofText : String → Conclusion
  | "success" => .success
  | "skipped" => .skipped
  | "neutral" => .neutral
  | "failure" => .failure
  | "cancelled" => .cancelled
  | "timed_out" => .timedOut
  | "action_required" => .actionRequired
  | "stale" => .stale
  | text => .unseen text

def Conclusion.passes : Conclusion → Bool
  | .success | .skipped | .neutral => true
  | .failure | .cancelled | .timedOut | .actionRequired | .stale | .unseen _ => false

def finishedWhere (want : Conclusion → Bool) (b : Option HeadFacts) (a : HeadFacts) : Bool :=
  Listed.all.any fun n =>
    match a.checks.get n with
    | some (.done c) => want (Conclusion.ofText c) && (match b with
      | some b => !(b.sha == a.sha && b.checks.get n == some (.done c))
      | none => true)
    | _ => false

def finishedNew : Option HeadFacts → HeadFacts → Bool := finishedWhere fun _ => true

def failedNew : Option HeadFacts → HeadFacts → Bool := finishedWhere fun c => !c.passes

def passedNew : Option HeadFacts → HeadFacts → Bool := finishedWhere (·.passes)

@[expose]
def Change.wakes : Change → Bool
  | .pull ⟨_, none, some _⟩ => true
  | .pull ⟨_, some _, none⟩ => true
  | .pull ⟨_, some b, some a⟩ => b.labels != a.labels || b.assignees != a.assignees
  | .pull ⟨_, none, none⟩ => false
  | .head ⟨_, b, some a⟩ => finishedNew b a
  | .head ⟨_, _, none⟩ => false
  | .health ⟨_, none, some _⟩ => true
  | .health _ => false

@[expose]
def Change.pr? : Change → Option Pr
  | .pull d | .head d => some d.key
  | .health ⟨.noRun p _, _, _⟩ | .health ⟨.rabbitSkipped p _, _, _⟩
  | .health ⟨.unread p _ _, _, _⟩ => some p
  | .health _ => none

def Scope.coversChange (sc : Scope) (ch : Change) : Bool :=
  match sc, ch.pr? with
  | .repo, _ => true
  | .items ns, some p => ns.contains p
  | .items _, none => false

def Change.leaves : Change → Option Pr
  | .pull ⟨p, some _, none⟩ => some p
  | _ => none

def Post.kind (app : String) (p : Post) : Kind :=
  match p.speaker with
  | .app s => if s == app then .peers else .agents
  | .typed => .words
  | .untold => .words

def Author.kind : Author → Kind
  | .own => .pulls
  | .outside => .outside

inductive LineKinds
  | one (k : Kind)
  | passedAndFailed
  deriving DecidableEq, Repr

def LineKinds.items : LineKinds → List Kind
  | .one k => [k]
  | .passedAndFailed => [.passed, .failed]

def Change.lineKinds? : Change → Option LineKinds
  | .pull ⟨_, _, some a⟩ => some (.one a.author.kind)
  | .pull ⟨_, some b, none⟩ => some (.one b.author.kind)
  | .pull ⟨_, none, none⟩ => none
  | .head ⟨_, b, some a⟩ =>
    match failedNew b a, passedNew b a with
    | true, true => some .passedAndFailed
    | true, false => some (.one .failed)
    | false, true => some (.one .passed)
    | false, false => none
  | .head ⟨_, _, none⟩ => none
  | .health _ => some (.one .alarms)

def Change.kinds (ch : Change) : List Kind :=
  match ch.lineKinds? with
  | some l => l.items
  | none => []

def Refused.lineKind (x : Refused) : Kind :=
  match x.kind with
  | .post _ => .words
  | .close => .pulls
  | .openPull => .outside

inductive Tier
  | words
  | owned
  | outside
  deriving DecidableEq, Repr

def TypedWordsAreNeverQuiet : Prop :=
  ∀ recorded (p : Post), p.speaker = .typed → quiet recorded p = false

def QuietNeedsARecord : Prop :=
  ∀ recorded (p : Post), quiet recorded p = true →
    p.speaker ≠ .typed ∧ ⟨p.place, p.id⟩ ∈ recorded

def UntoldIsHeardUnlessRecorded : Prop :=
  ∀ recorded (p : Post), p.speaker = .untold →
    (quiet recorded p = true ↔ ⟨p.place, p.id⟩ ∈ recorded)

def QuietIgnoresTheText : Prop :=
  ∀ recorded (p : Post) e, quiet recorded p = quiet recorded { p with excerpt := e }

def TheSpeakerDecidesThePostKind : Prop :=
  ∀ (app : String) (p : Post),
    (p.speaker = .app app → p.kind app = .peers) ∧
    (∀ s, p.speaker = .app s → s ≠ app → p.kind app = .agents) ∧
    ((∀ s, p.speaker ≠ .app s) → p.kind app = .words)

def AChangeIsAboutItsOwnKind : Prop :=
  (∀ d, ∀ k ∈ (Change.head d).kinds, k = .passed ∨ k = .failed) ∧
  (∀ p b (a : HeadFacts) n c, a.checks.get n = some (.done c) →
    (Conclusion.ofText c).passes = true →
    (∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)) →
    .passed ∈ (Change.head ⟨p, b, some a⟩).kinds) ∧
  (∀ d, (Change.health d).kinds = [.alarms]) ∧
  (∀ p b (a : PullFacts), (Change.pull ⟨p, b, some a⟩).kinds = [a.author.kind]) ∧
  (∀ p (b : PullFacts), (Change.pull ⟨p, some b, none⟩).kinds = [b.author.kind])

def AHeadLineFailsOnANewFailure : Prop :=
  ∀ p b (a : HeadFacts), .failed ∈ (Change.head ⟨p, b, some a⟩).kinds ↔
    ∃ n c, a.checks.get n = some (.done c) ∧ (Conclusion.ofText c).passes = false ∧
      ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)

def FinishedCheckWakes : Prop :=
  ∀ p b (a : HeadFacts) n c, a.checks.get n = some (.done c) →
    (∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)) →
    Change.wakes (.head ⟨p, b, some a⟩) = true

def OnlyPendingIsQuiet : Prop :=
  ∀ p b (a : HeadFacts), Change.wakes (.head ⟨p, b, some a⟩) = false →
    ∀ n c, a.checks.get n = some (.done c) →
      ∃ x, b = some x ∧ x.sha = a.sha ∧ x.checks.get n = some (.done c)

def EchoAddsOnlyWhatWasWritten : Prop :=
  ∀ ws p (b a : PullFacts), explains ws (.pull ⟨p, some b, some a⟩) = true →
    (∀ x ∈ a.labels.items, x ∉ b.labels.items → .label p x ∈ ws) ∧
    (∀ x ∈ a.assignees.items, x ∉ b.assignees.items → .assign p x ∈ ws)

def EchoDropsOnlyWhatWasWritten : Prop :=
  ∀ ws p (b a : PullFacts), explains ws (.pull ⟨p, some b, some a⟩) = true →
    (∀ x ∈ b.labels.items, x ∉ a.labels.items → .unlabel p x ∈ ws) ∧
    (∀ x ∈ b.assignees.items, x ∉ a.assignees.items → .unassign p x ∈ ws)

def NoLiveWriteNoEcho : Prop :=
  (∀ ch, explains [] ch = false) ∧ ∀ c, explainsClose [] c = false

def ARecordIsSpentTwoPollsLater : Prop :=
  ∀ gen acked (r : WriteRecord), r.pollsAtWrite + 2 ≤ acked → r.live gen acked = false

def ARecordOfAnotherGenerationIsDead : Prop :=
  ∀ gen acked (r : WriteRecord), r.gen ≠ gen → r.live gen acked = false

def OnlyAMergeExplainsAMerge : Prop :=
  ∀ ws (c : ClosedPull), explainsClose ws c = true →
    (c.merged = true → .merge c.number ∈ ws) ∧ (c.merged = false → .close c.number ∈ ws)

theorem Listed.mem_all (n : Listed) : n ∈ Listed.all := by
  cases n <;> simp [Listed.all]

theorem Conclusion.passes_ofText (c : String) :
    (Conclusion.ofText c).passes = true ↔ c = "success" ∨ c = "skipped" ∨ c = "neutral" := by
  unfold Conclusion.ofText
  split <;> simp_all [Conclusion.passes]

theorem finishedWhere_iff (want : Conclusion → Bool) (b : Option HeadFacts) (a : HeadFacts) :
    finishedWhere want b a = true ↔
      ∃ n c, a.checks.get n = some (.done c) ∧ want (Conclusion.ofText c) = true ∧
        ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c) := by
  unfold finishedWhere
  rw [List.any_eq_true]
  constructor
  · rintro ⟨n, -, hn⟩
    split at hn
    · next c hc =>
      simp only [Bool.and_eq_true] at hn
      refine ⟨n, c, hc, hn.1, fun x hx => ?_⟩
      subst hx
      have h := hn.2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq] at h
      exact h
    · simp at hn
  · rintro ⟨n, c, hc, hw, hb⟩
    refine ⟨n, Listed.mem_all n, ?_⟩
    simp only [hc, hw, Bool.true_and]
    cases b with
    | none => rfl
    | some x =>
      have h := hb x rfl
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq]
      exact h

theorem Change.wakes_head (p : Pr) (b : Option HeadFacts) (a : HeadFacts) :
    Change.wakes (.head ⟨p, b, some a⟩) = finishedNew b a := rfl

theorem Change.kinds_head (p : Pr) (b : Option HeadFacts) (a : HeadFacts) :
    (Change.head ⟨p, b, some a⟩).kinds =
      (if failedNew b a then (if passedNew b a then [.passed, .failed] else [.failed])
        else if passedNew b a then [.passed] else []) := by
  simp only [Change.kinds, Change.lineKinds?]
  cases failedNew b a <;> cases passedNew b a <;> rfl

theorem finishedNew_iff (b : Option HeadFacts) (a : HeadFacts) :
    finishedNew b a = true ↔ failedNew b a = true ∨ passedNew b a = true := by
  simp only [finishedNew, failedNew, passedNew, finishedWhere_iff]
  constructor
  · rintro ⟨n, c, hc, -, hb⟩
    cases h : (Conclusion.ofText c).passes
    · exact .inl ⟨n, c, hc, by simp [h], hb⟩
    · exact .inr ⟨n, c, hc, h, hb⟩
  · rintro (⟨n, c, hc, -, hb⟩ | ⟨n, c, hc, -, hb⟩) <;> exact ⟨n, c, hc, trivial, hb⟩

theorem Change.lineKinds?_isSome_of_wakes {ch : Change} (h : ch.wakes = true) :
    ch.lineKinds?.isSome = true := by
  rcases ch with ⟨p, _ | b, _ | a⟩ | ⟨p, b, _ | a⟩ | ⟨k, _ | b, _ | a⟩ <;>
    simp_all [Change.wakes, Change.lineKinds?]
  have := (finishedNew_iff b a).mp h
  cases hf : failedNew b a <;> cases hp : passedNew b a <;> simp_all

theorem Scope.coversChange_iff (sc : Scope) (ch : Change) :
    sc.coversChange ch = true ↔ sc = .repo ∨ ∃ ns p, sc = .items ns ∧ ch.pr? = some p ∧ p ∈ ns := by
  unfold Scope.coversChange
  split <;> simp_all

theorem Names.mem_add (n : Names) (x y : String) :
    y ∈ (n.add x).items ↔ y = x ∨ y ∈ n.items := by
  simp [Names.add, Names.mem_of]

theorem Names.mem_drop (n : Names) (x y : String) :
    y ∈ (n.drop x).items ↔ y ∈ n.items ∧ y ≠ x := by
  simp [Names.drop, Names.mem_of]

theorem applyWrites_labels_added {p : Pr} {x : String} :
    ∀ {ws : List Write} {b : PullFacts}, x ∈ (applyWrites p ws b).labels.items →
      x ∈ b.labels.items ∨ .label p x ∈ ws
  | [], _, h => .inl h
  | w :: ws, b, h => by
    rw [applyWrites, List.foldl_cons] at h
    rcases applyWrites_labels_added h with h | h
    · cases w <;> simp only [PullFacts.apply] at h <;> (try split at h) <;>
        simp_all [Names.mem_add, Names.mem_drop]
      rcases h with rfl | h <;> simp_all
    · exact .inr (List.mem_cons_of_mem _ h)

theorem applyWrites_assignees_added {p : Pr} {x : String} :
    ∀ {ws : List Write} {b : PullFacts}, x ∈ (applyWrites p ws b).assignees.items →
      x ∈ b.assignees.items ∨ .assign p x ∈ ws
  | [], _, h => .inl h
  | w :: ws, b, h => by
    rw [applyWrites, List.foldl_cons] at h
    rcases applyWrites_assignees_added h with h | h
    · cases w <;> simp only [PullFacts.apply] at h <;> (try split at h) <;>
        simp_all [Names.mem_add, Names.mem_drop]
      rcases h with rfl | h <;> simp_all
    · exact .inr (List.mem_cons_of_mem _ h)

theorem applyWrites_labels_dropped {p : Pr} {x : String} :
    ∀ {ws : List Write} {b : PullFacts}, x ∈ b.labels.items →
      x ∉ (applyWrites p ws b).labels.items → .unlabel p x ∈ ws
  | [], _, h, h' => absurd h h'
  | w :: ws, b, h, h' => by
    rw [applyWrites, List.foldl_cons] at h'
    by_cases hk : x ∈ (b.apply p w).labels.items
    · exact List.mem_cons_of_mem _ (applyWrites_labels_dropped hk h')
    · refine List.mem_cons.mpr (.inl ?_)
      cases w <;> simp only [PullFacts.apply] at hk <;> (try split at hk) <;>
        simp_all [Names.mem_add, Names.mem_drop]

theorem applyWrites_assignees_dropped {p : Pr} {x : String} :
    ∀ {ws : List Write} {b : PullFacts}, x ∈ b.assignees.items →
      x ∉ (applyWrites p ws b).assignees.items → .unassign p x ∈ ws
  | [], _, h, h' => absurd h h'
  | w :: ws, b, h, h' => by
    rw [applyWrites, List.foldl_cons] at h'
    by_cases hk : x ∈ (b.apply p w).assignees.items
    · exact List.mem_cons_of_mem _ (applyWrites_assignees_dropped hk h')
    · refine List.mem_cons.mpr (.inl ?_)
      cases w <;> simp only [PullFacts.apply] at hk <;> (try split at hk) <;>
        simp_all [Names.mem_add, Names.mem_drop]

theorem explains_pull {ws : List Write} {p : Pr} {b a : PullFacts}
    (h : explains ws (.pull ⟨p, some b, some a⟩) = true) : applyWrites p ws b = a := by
  simp only [explains, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem WriteRecord.precedes_trans (a b c : WriteRecord) :
    a.precedes b = true → b.precedes c = true → a.precedes c = true := by
  simp only [WriteRecord.precedes, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

theorem WriteRecord.precedes_total (a b : WriteRecord) : (a.precedes b || b.precedes a) = true := by
  simp only [WriteRecord.precedes, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

theorem WriteRecord.insert_append {a : WriteRecord} :
    ∀ {l₁ l₂ : List WriteRecord}, (∀ b ∈ l₁, a.precedes b = false) →
      (∀ c ∈ l₂, a.precedes c = true) → WriteRecord.insert a (l₁ ++ l₂) = l₁ ++ a :: l₂
  | [], [], _, _ => rfl
  | [], c :: l₂, _, h₂ => by simp [WriteRecord.insert, h₂ c (List.mem_cons_self ..)]
  | b :: l₁, l₂, h₁, h₂ => by
    simp only [List.cons_append, WriteRecord.insert, h₁ b (List.mem_cons_self ..)]
    rw [WriteRecord.insert_append (fun b hb => h₁ b (List.mem_cons_of_mem _ hb)) h₂]
    rfl

theorem WriteRecord.inOrder_eq_mergeSort (rs : List WriteRecord) :
    WriteRecord.inOrder rs = rs.mergeSort WriteRecord.precedes := by
  induction rs with
  | nil => simp [WriteRecord.inOrder]
  | cons a l ih =>
    obtain ⟨l₁, l₂, h, h', h₁⟩ :=
      List.mergeSort_cons WriteRecord.precedes_trans WriteRecord.precedes_total a l
    have s := List.pairwise_mergeSort WriteRecord.precedes_trans WriteRecord.precedes_total (a :: l)
    rw [h, List.pairwise_append] at s
    have h₂ : ∀ c ∈ l₂, a.precedes c = true := fun c hc => (List.pairwise_cons.mp s.2.1).1 c hc
    rw [WriteRecord.inOrder, ih, h', h,
      WriteRecord.insert_append (fun b hb => by simpa using h₁ b hb) h₂]

theorem WriteRecord.mem_inOrder {s : WriteRecord} {rs : List WriteRecord} :
    s ∈ WriteRecord.inOrder rs ↔ s ∈ rs := by
  rw [WriteRecord.inOrder_eq_mergeSort]
  exact List.mem_mergeSort

theorem mem_liveWrites {gen : String} {acked : Nat} {rs : List WriteRecord} {w : Write} :
    w ∈ liveWrites gen acked rs ↔ ∃ r ∈ rs, r.live gen acked = true ∧ r.write = w := by
  simp [liveWrites, WriteRecord.mem_inOrder, List.mem_filter, and_assoc]

theorem WriteRecord.live_iff (gen : String) (acked : Nat) (r : WriteRecord) :
    r.live gen acked = true ↔ r.gen = gen ∧ acked ≤ r.pollsAtWrite + 1 := by
  simp [WriteRecord.live]

theorem quiet_iff (recorded : List PostRecord) (p : Post) :
    quiet recorded p = true ↔ p.speaker ≠ .typed ∧ ⟨p.place, p.id⟩ ∈ recorded := by
  unfold quiet
  split <;> simp_all

theorem Names.add_drop (n : Names) (x : String) :
    n.add x = Names.of (x :: n.items) ∧ n.drop x = Names.of (n.items.filter (· != x)) :=
  ⟨rfl, rfl⟩

theorem PullFacts.apply_eq (p q : Pr) (f : PullFacts) (x : String) :
    f.apply p (.label q x) = (if q = p then { f with labels := f.labels.add x } else f) ∧
      f.apply p (.unlabel q x) = (if q = p then { f with labels := f.labels.drop x } else f) ∧
      f.apply p (.assign q x) = (if q = p then { f with assignees := f.assignees.add x } else f) ∧
      f.apply p (.unassign q x) =
        (if q = p then { f with assignees := f.assignees.drop x } else f) ∧
      f.apply p (.merge q) = f ∧ f.apply p (.close q) = f := by
  simp [PullFacts.apply]

theorem applyWrites_eq (p : Pr) (b : PullFacts) (ws : List Write) (w : Write) :
    applyWrites p [] b = b ∧ applyWrites p (ws ++ [w]) b = (applyWrites p ws b).apply p w := by
  simp [applyWrites, List.foldl_append]

theorem Write.about_eq (p : Pr) (x : String) :
    (Write.assign p x).about = p ∧ (Write.unassign p x).about = p ∧ (Write.label p x).about = p ∧
      (Write.unlabel p x).about = p ∧ (Write.merge p).about = p ∧ (Write.close p).about = p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem explains_iff (ws : List Write) (ch : Change) : explains ws ch = true ↔
    ∃ p b a, ch = .pull ⟨p, some b, some a⟩ ∧ (∃ w ∈ ws, w.about = p) ∧ applyWrites p ws b = a := by
  rcases ch with ⟨p, _ | b, _ | a⟩ | _ | _ <;> simp [explains, List.any_eq_true]
  exact ⟨fun ⟨⟨w, hw, e⟩, h⟩ => ⟨w, ⟨e.symm, e ▸ h.symm⟩, hw⟩,
    fun ⟨w, ⟨e, h⟩, hw⟩ => ⟨⟨w, hw, e.symm⟩, e ▸ h.symm⟩⟩

theorem explainsClose_iff (ws : List Write) (c : ClosedPull) : explainsClose ws c = true ↔
    (if c.merged then Write.merge c.number else .close c.number) ∈ ws := by
  unfold explainsClose
  split <;> simp

theorem WriteRecord.precedes_iff (r s : WriteRecord) : r.precedes s = true ↔
    r.pollsAtWrite < s.pollsAtWrite ∨ r.pollsAtWrite = s.pollsAtWrite ∧ r.seq ≤ s.seq := by
  simp [WriteRecord.precedes]

theorem liveWrites_eq (gen : String) (acked : Nat) (rs : List WriteRecord) :
    liveWrites gen acked rs =
      ((rs.filter (·.live gen acked)).mergeSort WriteRecord.precedes).map (·.write) := by
  rw [liveWrites, WriteRecord.inOrder_eq_mergeSort]

theorem Conclusion.passes_iff (c : Conclusion) :
    c.passes = true ↔ c = .success ∨ c = .skipped ∨ c = .neutral := by
  cases c <;> simp [Conclusion.passes]

theorem Conclusion.ofText_known :
    ["success", "skipped", "neutral", "failure", "cancelled", "timed_out", "action_required",
      "stale"].map Conclusion.ofText =
      [.success, .skipped, .neutral, .failure, .cancelled, .timedOut, .actionRequired, .stale] := by
  decide +kernel

theorem Conclusion.ofText_unseen {c : String} (h : c ∉ ["success", "skipped", "neutral", "failure",
    "cancelled", "timed_out", "action_required", "stale"]) : Conclusion.ofText c = .unseen c := by
  unfold Conclusion.ofText
  split <;> simp_all

theorem passedNew_iff (b : Option HeadFacts) (a : HeadFacts) : passedNew b a = true ↔
    ∃ n c, a.checks.get n = some (.done c) ∧ (Conclusion.ofText c).passes = true ∧
      ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c) :=
  finishedWhere_iff _ b a

theorem failedNew_iff (b : Option HeadFacts) (a : HeadFacts) : failedNew b a = true ↔
    ∃ n c, a.checks.get n = some (.done c) ∧ (Conclusion.ofText c).passes = false ∧
      ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c) := by
  simpa [failedNew] using finishedWhere_iff (fun c => !c.passes) b a

theorem Change.wakes_pull (p : Pr) (b a : Option PullFacts) :
    (Change.pull ⟨p, b, a⟩).wakes = true ↔ b = none ∧ a ≠ none ∨ b ≠ none ∧ a = none ∨
      ∃ x y, b = some x ∧ a = some y ∧ (x.labels ≠ y.labels ∨ x.assignees ≠ y.assignees) := by
  cases b <;> cases a <;> simp [Change.wakes]

theorem Change.wakes_head_none (p : Pr) (b : Option HeadFacts) :
    Change.wakes (.head ⟨p, b, none⟩) = false := rfl

theorem Change.wakes_health (h : Health) (b a : Option Began) :
    (Change.health ⟨h, b, a⟩).wakes = true ↔ b = none ∧ a ≠ none := by
  cases b <;> cases a <;> simp [Change.wakes]

theorem Change.lineKinds?_eq (p : Pr) (b a : Option PullFacts) (d : Delta Health Began) :
    (Change.pull ⟨p, b, a⟩).lineKinds? = (a.or b).map (.one ·.author.kind) ∧
      (Change.health d).lineKinds? = some (.one .alarms) := by
  cases b <;> cases a <;> exact ⟨rfl, rfl⟩

theorem Change.lineKinds?_head (p : Pr) (b a : Option HeadFacts) :
    (Change.head ⟨p, b, a⟩).lineKinds? = a.bind fun a =>
      if failedNew b a then (if passedNew b a then some .passedAndFailed else some (.one .failed))
      else if passedNew b a then some (.one .passed) else none := by
  cases a with
  | none => rfl
  | some a =>
    simp only [Change.lineKinds?, Option.bind]
    cases failedNew b a <;> cases passedNew b a <;> rfl

theorem Change.kinds_eq (ch : Change) : ch.kinds = (ch.lineKinds?.map LineKinds.items).getD [] := by
  unfold Change.kinds
  cases ch.lineKinds? <;> rfl

theorem LineKinds.items_eq (k : Kind) :
    (LineKinds.one k).items = [k] ∧ LineKinds.passedAndFailed.items = [.passed, .failed] :=
  ⟨rfl, rfl⟩

theorem Change.pr?_pull (d : Delta Pr PullFacts) : (Change.pull d).pr? = some d.key := rfl

theorem Change.pr?_head (d : Delta Pr HeadFacts) : (Change.head d).pr? = some d.key := rfl

theorem Change.pr?_health (p : Pr) (s : String) (n : Nat) (r : HeadRoute) (b a : Option Began) :
    (Change.health ⟨.noRun p s, b, a⟩).pr? = some p ∧
      (Change.health ⟨.rabbitSkipped p s, b, a⟩).pr? = some p ∧
      (Change.health ⟨.unread p s r, b, a⟩).pr? = some p ∧
      (Change.health ⟨.queued n, b, a⟩).pr? = none ∧ (Change.health ⟨.stale n, b, a⟩).pr? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Change.leaves_eq_some_iff (ch : Change) (p : Pr) :
    ch.leaves = some p ↔ ∃ b, ch = .pull ⟨p, some b, none⟩ := by
  rcases ch with ⟨q, _ | b, _ | a⟩ | _ | _ <;> simp [Change.leaves, eq_comm]

theorem Author.kind_eq : Author.kind .own = .pulls ∧ Author.kind .outside = .outside := ⟨rfl, rfl⟩

theorem Refused.lineKind_eq (x : Refused) (pl : Place) :
    (x.kind = .post pl → x.lineKind = .words) ∧ (x.kind = .close → x.lineKind = .pulls) ∧
      (x.kind = .openPull → x.lineKind = .outside) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [Refused.lineKind, h]

theorem typedWordsAreNeverQuiet : TypedWordsAreNeverQuiet := by
  intro recorded p h
  simp [quiet, h]

theorem quietNeedsARecord : QuietNeedsARecord := by
  intro recorded p h
  unfold quiet at h
  split at h <;> simp_all

theorem untoldIsHeardUnlessRecorded : UntoldIsHeardUnlessRecorded := by
  intro recorded p h
  simp [quiet, h]

theorem quietIgnoresTheText : QuietIgnoresTheText := by
  intro recorded p e
  rfl

theorem theSpeakerDecidesThePostKind : TheSpeakerDecidesThePostKind := by
  intro app p
  refine ⟨fun h => by simp [Post.kind, h], fun s h hs => by simp [Post.kind, h, hs],
    fun h => ?_⟩
  unfold Post.kind
  split
  · next s hs => exact absurd hs (h s)
  · rfl
  · rfl

theorem aChangeIsAboutItsOwnKind : AChangeIsAboutItsOwnKind := by
  refine ⟨?_, ?_, fun _ => rfl, fun p b a => ?_, fun _ _ => rfl⟩
  · rintro ⟨p, b, _ | a⟩ k hk
    · simp [Change.kinds, Change.lineKinds?] at hk
    · rw [Change.kinds_head] at hk
      split at hk <;> split at hk <;> simp_all
  · intro p b a n c hc hp hb
    have h : passedNew b a = true := (finishedWhere_iff _ b a).mpr ⟨n, c, hc, hp, hb⟩
    rw [Change.kinds_head]
    cases failedNew b a <;> simp [h]
  · cases b <;> rfl

theorem aHeadLineFailsOnANewFailure : AHeadLineFailsOnANewFailure := by
  intro p b a
  rw [Change.kinds_head]
  have h := finishedWhere_iff (fun c => !c.passes) b a
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
  rw [← h]
  cases hf : failedNew b a <;> cases hp : passedNew b a <;> simp_all [failedNew]

theorem finishedCheckWakes : FinishedCheckWakes := by
  intro p b a n c hc hb
  rw [Change.wakes_head]
  exact (finishedWhere_iff (fun _ => true) b a).mpr ⟨n, c, hc, rfl, hb⟩

theorem onlyPendingIsQuiet : OnlyPendingIsQuiet := by
  intro p b a h n c hc
  rw [Change.wakes_head] at h
  refine Classical.byContradiction fun hx => ?_
  have hb : ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c) := by
    intro x hx'
    refine Classical.byContradiction fun hn => hx ⟨x, hx', ?_⟩
    simp only [ne_eq, not_or, Classical.not_not] at hn
    exact hn
  have := (finishedWhere_iff (fun _ => true) b a).mpr ⟨n, c, hc, rfl, hb⟩
  simp_all [finishedNew]

theorem echoAddsOnlyWhatWasWritten : EchoAddsOnlyWhatWasWritten := by
  intro ws p b a h
  have e := explains_pull h
  subst e
  exact ⟨fun x hx hb => (applyWrites_labels_added hx).resolve_left hb,
    fun x hx hb => (applyWrites_assignees_added hx).resolve_left hb⟩

theorem echoDropsOnlyWhatWasWritten : EchoDropsOnlyWhatWasWritten := by
  intro ws p b a h
  have e := explains_pull h
  subst e
  exact ⟨fun x hx ha => applyWrites_labels_dropped hx ha,
    fun x hx ha => applyWrites_assignees_dropped hx ha⟩

theorem noLiveWriteNoEcho : NoLiveWriteNoEcho := by
  refine ⟨?_, fun c => by cases c; simp [explainsClose]⟩
  rintro (⟨p, _ | b, _ | a⟩ | _ | _) <;> rfl

theorem aRecordIsSpentTwoPollsLater : ARecordIsSpentTwoPollsLater := by
  intro gen acked r h
  simp only [WriteRecord.live, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inr (by omega)

theorem aRecordOfAnotherGenerationIsDead : ARecordOfAnotherGenerationIsDead := by
  intro gen acked r h
  simp [WriteRecord.live, h]

theorem onlyAMergeExplainsAMerge : OnlyAMergeExplainsAMerge := by
  intro ws c h
  unfold explainsClose at h
  cases hm : c.merged <;> simp_all

namespace Fixture

def aClaudeAppPost : Post :=
  Post.of
    { place := .issueComment, id := 31, thread := 336, login := "o", via := .app "claude",
      created := ⟨1795425128⟩, updated := ⟨1795425128⟩, state := none,
      body := "## Catch-up: review it" }

theorem aClaudeAppPostIsPeersForClaudeAndAgentsForCodex :
    aClaudeAppPost.kind "claude" = .peers ∧
      aClaudeAppPost.kind "chatgpt-codex-connector" = .agents ∧
      quiet [] aClaudeAppPost = false ∧ quiet [⟨.issueComment, 31⟩] aClaudeAppPost = true ∧
      quiet [⟨.reviewComment, 31⟩, ⟨.issueComment, 32⟩] aClaudeAppPost = false ∧
      quiet [⟨.reviewComment, 31⟩] { aClaudeAppPost with place := .reviewComment } = true := by
  decide +kernel

def rootCatchUp : Said := { codexCatchUp with id := 19, via := .app "claude" }

theorem codexWakesTheRoot :
    (Post.of codexCatchUp).kind "claude" = .agents ∧
      quiet [⟨.issueComment, 19⟩] (Post.of codexCatchUp) = false ∧
      quiet [⟨.issueComment, 12⟩] (Post.of codexCatchUp) = true := by
  decide +kernel

theorem rootCatchUpWakesCodex :
    (Post.of rootCatchUp).kind "chatgpt-codex-connector" = .agents ∧
      quiet [⟨.issueComment, 12⟩] (Post.of rootCatchUp) = false ∧
      (Post.of rootCatchUp).kind "claude" = .peers ∧
      quiet [⟨.issueComment, 19⟩] (Post.of rootCatchUp) = true := by
  decide +kernel

theorem typedWordsWithAFooterAreNeverQuiet :
    (Post.of ownerQuotesAFooter).kind "claude" = .words ∧
      (Post.of ownerQuotesAFooter).kind "chatgpt-codex-connector" = .words ∧
      quiet [⟨.issueComment, 11⟩] (Post.of ownerQuotesAFooter) = false := by
  decide +kernel

theorem recordedReviewReplyIsQuiet :
    quiet [⟨.reviewComment, 13⟩] (Post.of agentReviewReply) = true ∧
      (Post.of agentReviewReply).kind "claude" = .words := by
  decide +kernel

theorem unrecordedReviewReplyWakes :
    quiet [] (Post.of agentReviewReply) = false ∧
      quiet [⟨.issueComment, 13⟩, ⟨.review, 13⟩] (Post.of agentReviewReply) = false ∧
      (Post.of agentReviewReply).kind "claude" = .words ∧
      (Post.of agentReviewReply).kind "chatgpt-codex-connector" = .words := by
  decide +kernel

theorem aRedGateFailsAndAGreenHeadPasses :
    Change.kinds (.head ⟨512, none, some ⟨"abc1234", { gate := some (.done "failure") }⟩⟩) =
        [.failed] ∧
      Change.kinds (.head ⟨512, none, some ⟨"abc1234", { gate := some (.done "success") }⟩⟩) =
        [.passed] := by
  decide +kernel

theorem aGreenGateBesideARedCheckIsBoth :
    Change.kinds (.head ⟨512, none, some ⟨"abc1234",
        { gate := some (.done "success"), scorecard := some (.done "failure") }⟩⟩) =
      [.passed, .failed] ∧
    Change.lineKinds? (.head ⟨512, none, some ⟨"abc1234",
        { gate := some (.done "success"), scorecard := some (.done "failure") }⟩⟩) =
      some .passedAndFailed := by
  decide +kernel

theorem aLabelRunsSkippedProvePasses :
    Change.kinds (.head ⟨512,
        some ⟨"abc1234", { gate := some (.done "failure"), prove := some (.done "success") }⟩,
        some ⟨"abc1234", { gate := some (.done "success"), prove := some (.done "skipped") }⟩⟩) =
        [.passed] ∧
      Change.kinds (.head ⟨512, none, some ⟨"abc1234",
        { gate := some (.done "success"), coderabbit := some (.done "skipped") }⟩⟩) =
        [.passed] ∧
      Change.kinds (.head ⟨512, none, some ⟨"abc1234", { coderabbit := some (.done "skipped") }⟩⟩) =
        [.passed] := by
  decide +kernel

def newHead (c : Checks) : Change := .head ⟨512, none, some ⟨"abc1234", c⟩⟩

def gateIs (c : String) : Change := newHead { gate := some (.done c) }

theorem aCancelledOrUnseenConclusionFails :
    (gateIs "cancelled").kinds = [.failed] ∧ (gateIs "startup_failure").kinds = [.failed] ∧
      (gateIs "timed_out").kinds = [.failed] ∧ (gateIs "action_required").kinds = [.failed] ∧
      (gateIs "stale").kinds = [.failed] ∧ (gateIs "Success").kinds = [.failed] ∧
      (newHead { scorecard := some (.done "neutral") }).kinds = [.passed] ∧
      Conclusion.ofText "cancelled" = .cancelled ∧
      Conclusion.ofText "startup_failure" = .unseen "startup_failure" := by
  decide +kernel

def onHead (b : Option HeadFacts) (sha : Sha40) (c : Checks) : Change :=
  .head ⟨7, b, some ⟨sha.text, c⟩⟩

def greenAtA : Option HeadFacts := some ⟨shaA.text, greenGate⟩

theorem aFinishedCheckOnANewHeadWakes :
    (onHead greenAtA shaB greenGate).wakes = true ∧
      (onHead greenAtA shaB greenGate).kinds = [.passed] ∧
      (onHead greenAtA shaA greenGate).wakes = false ∧
      (onHead greenAtA shaA greenGate).lineKinds? = none ∧
      (onHead greenAtA shaB { gate := some .pending }).wakes = false ∧
      (onHead greenAtA shaB { gate := some .pending }).lineKinds? = none ∧
      (onHead (some ⟨shaA.text, { gate := some (.done "failure") }⟩) shaA greenGate).wakes =
        true ∧
      Change.wakes (.head ⟨7, greenAtA, none⟩) = false ∧
      Change.lineKinds? (.head ⟨7, greenAtA, none⟩) = none := by
  decide +kernel

def ownPull (labels assignees : List String) : PullFacts := ⟨.own, ⟨labels⟩, ⟨assignees⟩⟩

def outsidePullFacts (labels : List String) : PullFacts := ⟨.outside, ⟨labels⟩, ⟨[]⟩⟩

def refusedOf (kind : ItemKind) : Refused :=
  { kind, id := 9, thread := some 9, why := Excerpt.of "x" }

theorem eachFactHasItsKind :
    Change.kinds (.pull ⟨7, none, some (ownPull [] [])⟩) = [.pulls] ∧
      Change.wakes (.pull ⟨7, none, some (ownPull [] [])⟩) = true ∧
      Change.kinds (.pull ⟨9, some (outsidePullFacts []), some (outsidePullFacts ["x"])⟩) =
        [.outside] ∧ Change.lineKinds? (.pull ⟨7, none, none⟩) = none ∧
      Change.wakes (.pull ⟨7, some (ownPull [] []), none⟩) = true ∧
      Change.leaves (.pull ⟨7, some (ownPull [] []), none⟩) = some 7 ∧
      Change.kinds (.health ⟨.stale 41, some ⟨⟨5⟩⟩, none⟩) = [.alarms] ∧
      Change.wakes (.health ⟨.stale 41, none, some ⟨⟨5⟩⟩⟩) = true ∧
      Change.wakes (.health ⟨.stale 41, some ⟨⟨5⟩⟩, none⟩) = false ∧
      Change.wakes (.health ⟨.queued 3, some ⟨⟨5⟩⟩, some ⟨⟨6⟩⟩⟩) = false ∧
      Change.pr? (.health ⟨.stale 41, none, some ⟨⟨5⟩⟩⟩) = none ∧
      Scope.coversChange (.items [7]) (.health ⟨.noRun 7 shaA.text, none, some ⟨⟨5⟩⟩⟩) ∧
      Scope.coversChange (.items [8]) (.pull ⟨7, none, some (ownPull [] [])⟩) = false ∧
      Scope.coversChange (.items [7]) (.health ⟨.stale 41, none, some ⟨⟨5⟩⟩⟩) = false ∧
      Scope.coversChange (.items [7]) (.pull ⟨7, none, some (ownPull [] [])⟩) ∧
      Scope.coversChange (.items [7]) (onHead greenAtA shaB greenGate) ∧
      Scope.coversChange .repo (.health ⟨.stale 41, none, some ⟨⟨5⟩⟩⟩) ∧
      Scope.coversChange .repo (newHead {}) ∧
      Scope.coversChange (.items [7, 8, 9]) (.pull ⟨8, none, some (ownPull [] [])⟩) ∧
      Scope.covers (.items [7]) 8 = false ∧ Scope.covers (.items [7, 8]) 8 ∧ Scope.covers .repo 8 ∧
      Change.pr? (.health ⟨.rabbitSkipped 7 shaA.text, none, some ⟨⟨5⟩⟩⟩) = some 7 ∧
      Change.pr? (.health ⟨.unread 7 shaA.text .checks, none, some ⟨⟨5⟩⟩⟩) = some 7 ∧
      Change.pr? (.health ⟨.queued 41, none, some ⟨⟨5⟩⟩⟩) = none ∧
      Change.leaves (.pull ⟨7, none, some (ownPull [] [])⟩) = none ∧
      Change.leaves (.pull ⟨7, some (ownPull [] []), some (ownPull ["x"] [])⟩) = none ∧
      Change.leaves (.head ⟨7, greenAtA, none⟩) = none ∧
      Author.kind .outside = .outside ∧ (refusedOf (.post .review)).lineKind = .words ∧
      (refusedOf .close).lineKind = .pulls ∧ (refusedOf .openPull).lineKind = .outside ∧
      Change.pr? (.pull ⟨8, some (ownPull [] []), some (ownPull ["x"] [])⟩) = some 8 ∧
      Change.pr? (.pull ⟨8, some (ownPull [] []), none⟩) = some 8 ∧
      Change.pr? (newHead {}) = some 512 ∧ Change.pr? (.head ⟨8, greenAtA, none⟩) = some 8 ∧
      Change.wakes (.health ⟨.queued 3, none, some ⟨⟨5⟩⟩⟩) ∧
      Change.wakes (.health ⟨.noRun 7 shaA.text, none, some ⟨⟨5⟩⟩⟩) ∧
      Change.wakes (.health ⟨.rabbitSkipped 7 shaA.text, none, some ⟨⟨5⟩⟩⟩) ∧
      Change.wakes (.health ⟨.unread 7 shaA.text .checks, none, some ⟨⟨5⟩⟩⟩) ∧
      Change.wakes (.pull ⟨9, none, some (outsidePullFacts [])⟩) ∧
      Change.wakes (.pull ⟨9, some (outsidePullFacts []), none⟩) ∧
      Change.wakes (.pull ⟨7, some (ownPull ["a"] []), some (ownPull ["b"] [])⟩) ∧
      Change.wakes (.pull ⟨7, some (ownPull [] ["a"]), some (ownPull [] ["b"])⟩) ∧
      Change.leaves (.health ⟨.noRun 7 shaA.text, some ⟨⟨5⟩⟩, none⟩) = none ∧
      Change.leaves (.pull ⟨7, none, none⟩) = none ∧
      (refusedOf (.post .issueComment)).lineKind = .words ∧
      Scope.covers (.items [7, 8, 9]) 10 = false := by
  decide +kernel

def rootWrote (pollsAtWrite seq : Nat) (w : Write) : WriteRecord := ⟨"g1", pollsAtWrite, seq, w⟩

def echo224Records : List WriteRecord :=
  [rootWrote 4 0 (.assign 224 "kitimark"), rootWrote 4 1 (.label 224 "needs-rebase"),
    rootWrote 4 2 (.merge 224)]

def pullChange (p : Pr) (b a : PullFacts) : Change := .pull ⟨p, some b, some a⟩

def echo224Change : Change :=
  pullChange 224 (ownPull [] []) (ownPull ["needs-rebase"] ["kitimark"])

theorem echo224 :
    echo224Change.wakes = true ∧ explains (liveWrites "g1" 4 echo224Records) echo224Change ∧
      explains (liveWrites "g1" 4 []) echo224Change = false ∧
      explainsClose (liveWrites "g1" 4 echo224Records) ⟨224, .own, true, ⟨100⟩⟩ = true ∧
      explainsClose (liveWrites "g1" 4 []) ⟨224, .own, true, ⟨100⟩⟩ = false ∧
      explains (liveWrites "g1" 4 echo224Records)
        (pullChange 224 (ownPull [] []) (ownPull ["hold", "needs-rebase"] ["kitimark"])) =
        false ∧
      explains (liveWrites "g1" 4 [rootWrote 4 0 (.label 225 "needs-rebase"),
        rootWrote 4 1 (.assign 225 "kitimark"), rootWrote 4 2 (.assign 224 "kitimark")])
        echo224Change = false ∧
      explains (liveWrites "g1" 4 (echo224Records ++ [rootWrote 4 3 (.label 225 "hold")]))
        echo224Change := by
  decide +kernel

def commaLabel : Change := pullChange 239 (ownPull [] []) (ownPull ["x,y"] [])

theorem echo239 :
    explains (liveWrites "g1" 4 [rootWrote 4 0 (.label 239 "x,y")]) commaLabel = true ∧
      explains (liveWrites "g1" 4 []) commaLabel = false ∧
      explains (liveWrites "g1" 4 [rootWrote 4 0 (.label 239 "x"), rootWrote 4 1 (.label 239 "y")])
        commaLabel = false ∧
      commaLabel.wakes = true ∧
      explains (liveWrites "g1" 4 [rootWrote 4 0 (.unlabel 239 "y")])
        (pullChange 239 (ownPull ["x", "y"] []) (ownPull ["x"] [])) := by
  decide +kernel

def rePing : List WriteRecord :=
  [rootWrote 4 1 (.assign 512 "kitimark"), rootWrote 4 0 (.unassign 512 "kitimark")]

def rePingChange : Change := pullChange 512 (ownPull [] []) (ownPull [] ["kitimark"])

theorem unassignThenAssignInOnePollIsQuiet :
    liveWrites "g1" 4 rePing = [.unassign 512 "kitimark", .assign 512 "kitimark"] ∧
      rePingChange.wakes = true ∧
      explains (liveWrites "g1" 4 rePing) rePingChange = true ∧
      explains (liveWrites "g1" 5 rePing) rePingChange = true ∧
      explains (rePing.map (·.write)) rePingChange = false ∧
      explains (liveWrites "g1" 6 rePing) rePingChange = false ∧
      explains (liveWrites "g1" 4 rePing)
        (pullChange 512 (ownPull [] ["kitimark"]) (ownPull [] [])) = false := by
  decide +kernel

theorem writesOfTwoPollsKeepTheirOrder :
    liveWrites "g1" 4 [rootWrote 4 0 (.unlabel 7 "hold"), rootWrote 3 1 (.label 7 "hold")] =
        [.label 7 "hold", .unlabel 7 "hold"] ∧
      explains (liveWrites "g1" 4 [rootWrote 4 0 (.unlabel 7 "hold"), rootWrote 3 1 (.label 7 "hold"),
        rootWrote 4 1 (.assign 7 "o")]) (pullChange 7 (ownPull [] []) (ownPull [] ["o"])) := by
  decide +kernel

def aClose : WriteRecord := rootWrote 4 0 (.close 7)

theorem aRecordIsLiveForTwoPolls :
    aClose.live "g1" 3 = true ∧ aClose.live "g1" 4 = true ∧ aClose.live "g1" 5 = true ∧
      aClose.live "g1" 6 = false ∧ aClose.live "g2" 4 = false ∧
      liveWrites "g1" 5 [rootWrote 3 0 (.close 7), rootWrote 4 0 (.merge 8)] = [.merge 8] := by
  decide +kernel

theorem aMergeIsExplainedOnlyByAMerge :
    explainsClose [.merge 512] ⟨512, .own, true, ⟨100⟩⟩ = true ∧
      explainsClose [.close 512] ⟨512, .own, true, ⟨100⟩⟩ = false ∧
      explainsClose [.close 512] ⟨512, .own, false, ⟨100⟩⟩ = true ∧
      explainsClose [.merge 512] ⟨512, .own, false, ⟨100⟩⟩ = false ∧
      explainsClose [.merge 511] ⟨512, .own, true, ⟨100⟩⟩ = false := by
  decide +kernel

def labelledFixed (labels : List String) (serverNow : Nat) : Fixed :=
  { fixed7 [] [] serverNow with pulls := [{ pull7 [] with labels := ⟨labels⟩ }] }

def tenFailedPolls (s : Shared) : Shared :=
  (List.range 10).foldl
    (fun s i => s.step {} "o" (.failed ⟨1060 + 60 * i⟩ (Excerpt.of "main: no answer"))) s

theorem aWriteThenTenQuietMinutesStillExplainsItsEcho :
    let s1 := okStep 1000 (labelledFixed [] tNow) [read7 (.ok [])] s0
    let r : WriteRecord := ⟨s1.gen, s1.polls, 0, .label 7 "needs-rebase"⟩
    let quietTen := tenFailedPolls s1
    let s2 := okStep 1660 (labelledFixed ["needs-rebase"] (tNow + 660)) [read7 (.ok [])] quietTen
    quietTen.polls = s1.polls ∧ quietTen.failStreak = 10 ∧ quietTen.view = s1.view ∧
      View.diff quietTen.view s2.view = [pullChange 7 (ownPull [] []) (ownPull ["needs-rebase"] [])] ∧
      (View.diff quietTen.view s2.view).all (explains (liveWrites s2.gen quietTen.polls [r])) ∧
      (View.diff quietTen.view s2.view).all (fun ch => !explains (liveWrites s2.gen 0 []) ch) ∧
      liveWrites s2.gen (s2.polls + 1) [r] = [] := by
  decide +kernel

end Fixture

end MitosGate.Watch
