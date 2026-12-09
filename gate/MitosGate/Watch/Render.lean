module

public import MitosGate.Watch.Deliver.Move
import all MitosGate.Watch.Wake
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.Repr
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice

@[expose] public section

/-! Every line a wait prints, as a `Line`: a string that is printable by its type.

  pr #N[ outside] opened labels=a,b assignees=x
  pr #N[ outside] labels=a,b assignees=x
  pr #N[ outside] merged|closed at 2026-11-23T10:12:00Z
  pr #N[ outside] left the open list with no close read; read it over REST
  pr #N head abc1234 checks gate=success,prove=pending,scorecard-comment=success,CodeRabbit=success
  owner comment <id> on #N[ (edited)]: <excerpt>
  agent comment|review comment|review <id> (<slug>) on #N[ (edited)]: <excerpt>
  comment|review comment|review <id> on #N[ (edited)] (no app key: the owner or an unrecorded agent): [<state>: ]<excerpt>
  ci: pr #N head abc1234 has no ci run since 2026-11-23T10:12:00Z
  ci: run <id> is queued past the limit since 2026-11-23T10:12:00Z
  ci: run <id> is not completed, and its head is no longer any open PR's or main since <time>
  pr #N coderabbit skipped at abc1234 while assigned since 2026-11-23T10:12:00Z
  watch: pr #N head abc1234 checks|reviews|second look unread since <time>; read it over REST
  watch: comment|review comment|review <id>[ on #N] could not be read: <why>; read it over REST
  watch: the close of pr #N could not be read: <why>; read it over REST
  watch: GitHub failing for N polls since 2026-11-23T10:12:00Z|the first poll: <why>
  watch: GitHub answers again
  watch: some facts this consumer should see are older than the feed keeps; read GitHub over REST
  watch: starting over from the current state and the feed's last day; read anything older over REST
  watch: redelivering offer <n>; pass the last line's --seen to take it
  watch: topic changed: now <kinds> on <items>, was <kinds> on <items>; newly heard: <kinds>; newly hidden: <kinds>[; taking this batch passes <n> facts ...]
  watch: main's tool is stale at abc1234; run .claude/scripts/watch.sh build
  watch: N more changes are not shown; read them over REST
  watch: next: .claude/scripts/watch.sh wait --as claude/root --seen 183467
  watch: next: .claude/scripts/watch.sh wait --as claude/ci --topics failed,alarms --seen 183467
  watch: no change for claude/root in 27 min; next: <command>
  watch: blind for 27 min, GitHub failing since <time>: <why>; next: <command> -/

namespace MitosGate.Watch

open Land (Pr)

abbrev Line := Excerpt

def Line.plain (s : String) : Line := ⟨oneLine s, oneLine_printable s⟩

instance : Append Line :=
  ⟨fun a b => ⟨a.text ++ b.text, fun c hc => by
    rw [String.toList_append, List.mem_append] at hc
    exact hc.elim (a.ok c) (b.ok c)⟩⟩

def kindsText (ks : List Kind) : String :=
  if ks.isEmpty then "none" else String.intercalate "," (ks.map Kind.name)

def Scope.text : Scope → String
  | .repo => "the repository"
  | .items ns => String.intercalate "," (ns.map fun n => s!"#{n}")

def Topic.text (t : Topic) : String := s!"{kindsText t.hears.items} on {t.on.text}"

def Flag.text : Flag → String
  | .topics ks => " --topics " ++ kindsText ks
  | .on ns => " --on " ++ String.intercalate "," (ns.map toString)
  | .ride ks => " --ride " ++ kindsText ks

def Subscription.text (sub : Subscription) : String := String.join (sub.flags.map Flag.text)

structure Invocation where
  consumer : Consumer
  sub : Subscription
  max : Option Nat
  deriving DecidableEq, Repr

def Invocation.next (i : Invocation) (seen : Nat) : Line :=
  Line.plain (".claude/scripts/watch.sh wait --as " ++ i.consumer.app ++ "/" ++ i.consumer.name ++
    i.sub.text ++ (match i.max with | some m => s!" --max {m}" | none => "") ++ s!" --seen {seen}")

def Invocation.nextLine (i : Invocation) (seen : Nat) : Line :=
  Line.plain "watch: next: " ++ i.next seen

def Place.word : Place → String
  | .issueComment => "comment"
  | .reviewComment => "review comment"
  | .review => "review"

def Author.suffix : Author → String
  | .own => ""
  | .outside => " outside"

def Listed.name : Listed → String
  | .gate => "gate"
  | .prove => "prove"
  | .scorecard => "scorecard-comment"
  | .coderabbit => "CodeRabbit"

def Run.text : Run → String
  | .pending => "pending"
  | .done conclusion => conclusion

def Checks.text (c : Checks) : String :=
  match Listed.all.filterMap fun l => (c.get l).map fun r => s!"{l.name}={r.text}" with
  | [] => "none"
  | parts => String.intercalate "," parts

def PullFacts.text (f : PullFacts) : String :=
  s!"labels={String.intercalate "," f.labels.items} assignees={String.intercalate "," f.assignees.items}"

def sha7 (sha : String) : String := (sha.take 7).toString

def HeadRoute.word : HeadRoute → String
  | .checks => "checks"
  | .reviews => "reviews"
  | .look => "second look"

def PollerTime.stamp (t : PollerTime) : String :=
  if t.seconds = 0 then "the first poll" else iso ⟨t.seconds⟩

def Health.words : Health → String
  | .noRun p sha => s!"ci: pr #{p} head {sha7 sha} has no ci run"
  | .queued run => s!"ci: run {run} is queued past the limit"
  | .stale run => s!"ci: run {run} is not completed, and its head is no longer any open PR's or main"
  | .rabbitSkipped p sha => s!"pr #{p} coderabbit skipped at {sha7 sha} while assigned"
  | .unread p sha route => s!"watch: pr #{p} head {sha7 sha} {route.word} unread"

def Health.advice : Health → String
  | .unread .. => "; read it over REST"
  | _ => ""

def Health.line (h : Health) : Option Began → Line
  | some b => Line.plain s!"{h.words} since {iso b.time}{h.advice}"
  | none => Line.plain s!"{h.words} cleared"

def Change.line : Change → Line
  | .pull ⟨p, none, some a⟩ => Line.plain s!"pr #{p}{a.author.suffix} opened {a.text}"
  | .pull ⟨p, some _, some a⟩ => Line.plain s!"pr #{p}{a.author.suffix} {a.text}"
  | .pull ⟨p, some b, none⟩ => Line.plain s!"pr #{p}{b.author.suffix} left the open list"
  | .pull ⟨p, none, none⟩ => Line.plain s!"pr #{p} has no facts"
  | .head ⟨p, _, some a⟩ => Line.plain s!"pr #{p} head {sha7 a.sha} checks {a.checks.text}"
  | .head ⟨p, some b, none⟩ => Line.plain s!"pr #{p} head {sha7 b.sha} left"
  | .head ⟨p, none, none⟩ => Line.plain s!"pr #{p} head has no facts"
  | .health ⟨h, _, a⟩ => h.line a

def Post.who (p : Post) : String := p.place.word ++ " " ++ toString p.id ++ " on #" ++ toString p.thread

def Post.mark (p : Post) : String := if p.edited then " (edited)" else ""

def Post.line (p : Post) : Line :=
  match p.speaker with
  | .typed => Line.plain ("owner " ++ p.who ++ p.mark ++ ": ") ++ p.excerpt
  | .app slug =>
    Line.plain ("agent " ++ p.place.word ++ " " ++ toString p.id ++ " (" ++ slug ++ ") on #" ++
      toString p.thread ++ p.mark ++ ": ") ++ p.excerpt
  | .untold =>
    Line.plain (p.who ++ p.mark ++ " (no app key: the owner or an unrecorded agent): " ++
      (match p.state with | some st => st ++ ": " | none => "")) ++ p.excerpt

def Refused.line (x : Refused) : Line :=
  let on_ := match x.thread with | some p => s!" on #{p}" | none => ""
  match x.kind with
  | .post place => Line.plain s!"watch: {place.word} {x.id}{on_} could not be read: " ++ x.why ++
      Line.plain "; read it over REST"
  | .close => Line.plain (match x.thread with
        | some p => s!"watch: the close of pr #{p} could not be read: "
        | none => s!"watch: a close ({x.id}) could not be read: ") ++ x.why ++
      Line.plain "; read it over REST"
  | .openPull => Line.plain s!"watch: pr #{x.id} could not be read: " ++ x.why ++
      Line.plain "; read it over REST"

def newlyHeard (was now : Topic) : List Kind := now.hears.items.filter fun k => !was.hears.has k

def newlyHidden (was now : Topic) : List Kind := was.hears.items.filter fun k => !now.hears.has k

def Note.line : Note → Line
  | .reset =>
    Line.plain "watch: starting over from the current state and the feed's last day; read anything older over REST"
  | .gap =>
    Line.plain "watch: some facts this consumer should see are older than the feed keeps; read GitHub over REST"
  | .down polls since why =>
    Line.plain s!"watch: GitHub failing for {polls} polls since {since.stamp}: " ++ why
  | .up => Line.plain "watch: GitHub answers again"
  | .redelivering n _ =>
    Line.plain s!"watch: redelivering offer {n}; pass the last line's --seen to take it"
  | .newTopic was now passed =>
    Line.plain s!"watch: topic changed: now {now.text}, was {was.text}; newly heard: " ++
      Line.plain s!"{kindsText (newlyHeard was now)}; newly hidden: {kindsText (newlyHidden was now)}" ++
      (if passed = 0 then Line.plain "" else
        Line.plain s!"; taking this batch passes {passed} facts since your last taken batch " ++
          Line.plain "that the new topic hides, and the old flags do not bring them back: " ++
          Line.plain "read REST, or use a new name with --since")

def ToldItem.line : ToldItem → Line
  | .change ch => ch.line
  | .post p => p.line
  | .closed cl =>
    Line.plain s!"pr #{cl.number}{cl.author.suffix} {if cl.merged then "merged" else "closed"} at {iso cl.closedAt}"
  | .gone p a => Line.plain s!"pr #{p}{a.suffix} left the open list with no close read; read it over REST"
  | .refused x => x.line
  | .note n => n.line

def toolNoteLine (t : String) : Line :=
  Line.plain s!"watch: main's tool is stale at {t}; run .claude/scripts/watch.sh build"

def batchLines (i : Invocation) (b : Batch) (offer : Nat) (toolNote : Option String) : List Line :=
  b.shown.map (·.item.line) ++
    (if b.more = 0 then [] else
      [Line.plain s!"watch: {b.more} more changes are not shown; read them over REST"]) ++
    (match toolNote with
      | some t => [toolNoteLine t]
      | none => []) ++
    [i.nextLine offer]

def quietLine (i : Invocation) (minutes offer : Nat) : Line :=
  Line.plain s!"watch: no change for {i.consumer.app}/{i.consumer.name} in {minutes} min" ++
    Line.plain "; next: " ++ i.next offer

def blindLine (i : Invocation) (minutes offer : Nat) (since : PollerTime) (why : Excerpt) : Line :=
  Line.plain s!"watch: blind for {minutes} min, GitHub failing since {since.stamp}: " ++ why ++
    Line.plain "; next: " ++ i.next offer

def EveryLineIsOneLine : Prop :=
  (∀ i b offer note, ∀ l ∈ batchLines i b offer note, ∀ c ∈ l.text.toList,
    printable c = true ∨ c = '\\') ∧
  (∀ i minutes offer, ∀ c ∈ (quietLine i minutes offer).text.toList, printable c = true ∨ c = '\\') ∧
  (∀ i minutes offer since why, ∀ c ∈ (blindLine i minutes offer since why).text.toList,
    printable c = true ∨ c = '\\')

def OwnerWordsNameTheirId : Prop :=
  ∀ p : Post, p.speaker = .typed →
    ("owner " ++ p.place.word ++ " " ++ toString p.id ++ " on #" ++ toString p.thread).toList <+:
      (ToldItem.post p).line.text.toList

def OnlyTypedWordsAreCalledTheOwners : Prop :=
  ∀ p : Post, p.speaker ≠ .typed → ¬ "owner ".toList <+: (ToldItem.post p).line.text.toList

def TheLastLineIsTheNextCommand : Prop :=
  (∀ i b offer note,
    (batchLines i b offer note).getLast?.map (·.text) = some ("watch: next: " ++ (i.next offer).text)) ∧
  (∀ i minutes offer,
    ("; next: " ++ (i.next offer).text).toList <:+ (quietLine i minutes offer).text.toList) ∧
  (∀ i minutes offer since why,
    ("; next: " ++ (i.next offer).text).toList <:+ (blindLine i minutes offer since why).text.toList)


/-! Proofs of the statements -/

theorem Line.plain_text (s : String) : (Line.plain s).text = oneLine s := rfl

theorem Line.append_text (a b : Line) : (a ++ b).text = a.text ++ b.text := rfl

theorem oneLine_append (a b : String) : oneLine (a ++ b) = oneLine a ++ oneLine b := by
  simp [oneLine, String.toList_append, List.flatMap_append]

theorem oneLine_of_printable {s : String} (h : ∀ c ∈ s.toList, printable c = true) :
    oneLine s = s := by
  unfold oneLine
  have key : ∀ l : List Char, (∀ c ∈ l, printable c = true) → l.flatMap escapeChar = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      simp [List.flatMap_cons, escapeChar, hl c (by simp), ih (fun d hd => hl d (by simp [hd]))]
  rw [key _ h, String.ofList_toList]

theorem printable_repr (n : Nat) : ∀ c ∈ (Nat.repr n).toList, printable c = true := by
  rw [Nat.toList_repr]
  intro c hc
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [printable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  left
  have h1 : c.val.toNat ≥ 48 := this.1
  have h2 : c.val.toNat ≤ 57 := this.2
  simp only [Char.toNat]
  omega

theorem oneLine_lit (s : String) (h : ∀ c ∈ s.toList, printable c = true := by decide) :
    oneLine s = s := oneLine_of_printable h

theorem everyLineIsOneLine : EveryLineIsOneLine :=
  ⟨fun _ _ _ _ l _ c hc => l.ok c hc, fun i m o c hc => (quietLine i m o).ok c hc,
    fun i m o s w c hc => (blindLine i m o s w).ok c hc⟩

theorem theLastLineIsTheNextCommand : TheLastLineIsTheNextCommand := by
  refine ⟨fun i b offer note => ?_, fun i minutes offer => ?_, fun i minutes offer since why => ?_⟩
  · simp [batchLines, Invocation.nextLine, List.getLast?_append, Line.append_text,
      Line.plain_text, oneLine_lit "watch: next: "]
  · simp only [quietLine, Line.append_text, Line.plain_text, oneLine_lit "; next: ",
      String.toList_append, List.append_assoc]
    exact List.suffix_append _ _
  · simp only [blindLine, Line.append_text, Line.plain_text, oneLine_lit "; next: ",
      String.toList_append, List.append_assoc]
    exact (List.suffix_append _ _).trans (List.suffix_append _ _)

theorem printable_word (pl : Place) : ∀ c ∈ pl.word.toList, printable c = true := by
  cases pl <;> decide

theorem printable_who (p : Post) : ∀ c ∈ ("owner " ++ p.who).toList, printable c = true := by
  intro c hc
  simp only [Post.who, String.toList_append, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h | h
  · exact (by decide : ∀ c ∈ "owner ".toList, printable c = true) c h
  · exact printable_word _ c h
  · exact (by decide : ∀ c ∈ " ".toList, printable c = true) c h
  · exact printable_repr _ c h
  · exact (by decide : ∀ c ∈ " on #".toList, printable c = true) c h
  · exact printable_repr _ c h

theorem ownerWordsNameTheirId : OwnerWordsNameTheirId := by
  intro p hp
  have e1 : ("owner " ++ p.place.word ++ " " ++ toString p.id ++ " on #" ++ toString p.thread) =
      "owner " ++ p.who := by simp [Post.who, String.append_assoc]
  have e2 : ("owner " ++ p.who ++ p.mark ++ ": ") = ("owner " ++ p.who) ++ (p.mark ++ ": ") := by
    simp [String.append_assoc]
  simp only [ToldItem.line, Post.line, hp, Line.append_text, Line.plain_text, e1, e2, oneLine_append,
    oneLine_of_printable (printable_who p), String.toList_append, List.append_assoc]
  exact List.prefix_append _ _

theorem oneLine_lead {a b : String} (ha : ∀ c ∈ a.toList, printable c = true) :
    oneLine (a ++ b) = a ++ oneLine b := by
  rw [oneLine_append, oneLine_of_printable ha]

theorem onlyTypedWordsAreCalledTheOwners : OnlyTypedWordsAreCalledTheOwners := by
  intro p hp
  have hnot : ∀ (c : Char) (l : List Char), c ≠ 'o' → ¬ "owner ".toList <+: c :: l := by
    intro c l hc h
    exact hc (List.cons_prefix_cons.mp (by simpa using h)).1.symm
  simp only [ToldItem.line, Post.line]
  rcases hs : p.speaker with _ | slug | _
  · exact absurd hs hp
  · simp only [Line.append_text, Line.plain_text, String.append_assoc]
    rw [oneLine_lead (by decide : ∀ c ∈ "agent ".toList, printable c = true)]
    simp only [String.toList_append, List.append_assoc]
    rw [show "agent ".toList = 'a' :: "gent ".toList from rfl, List.cons_append]
    exact hnot 'a' _ (by decide)
  · simp only [Line.append_text, Line.plain_text, Post.who, String.append_assoc]
    rw [oneLine_lead (printable_word p.place)]
    simp only [String.toList_append, List.append_assoc]
    generalize p.place = pl
    cases pl
    · rw [show (Place.word .issueComment).toList = 'c' :: "omment".toList from rfl, List.cons_append]
      exact hnot 'c' _ (by decide)
    · rw [show (Place.word .reviewComment).toList = 'r' :: "eview comment".toList from rfl,
        List.cons_append]
      exact hnot 'r' _ (by decide)
    · rw [show (Place.word .review).toList = 'r' :: "eview".toList from rfl, List.cons_append]
      exact hnot 'r' _ (by decide)

/-! Each function of the file, characterized on every input -/

theorem kindsText_eq : kindsText [] = "none" ∧ ∀ k ks,
    kindsText (k :: ks) = String.intercalate "," ((k :: ks).map Kind.name) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Scope.text_eq : Scope.repo.text = "the repository" ∧ ∀ ns,
    (Scope.items ns).text = String.intercalate "," (ns.map fun n => s!"#{n}") :=
  ⟨rfl, fun _ => rfl⟩

theorem Topic.text_eq (t : Topic) : t.text = kindsText t.hears.items ++ " on " ++ t.on.text := rfl

theorem Flag.text_eq : (∀ ks, (Flag.topics ks).text = " --topics " ++ kindsText ks) ∧
    (∀ ns, (Flag.on ns).text = " --on " ++ String.intercalate "," (ns.map toString)) ∧
    (∀ ks, (Flag.ride ks).text = " --ride " ++ kindsText ks) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Subscription.text_eq (sub : Subscription) :
    sub.text = String.join (sub.flags.map Flag.text) := rfl

theorem Invocation.next_eq (i : Invocation) (seen : Nat) : (i.next seen).text =
    oneLine (".claude/scripts/watch.sh wait --as " ++ i.consumer.app ++ "/" ++ i.consumer.name ++
      i.sub.text ++ (match i.max with | some m => s!" --max {m}" | none => "") ++
      s!" --seen {seen}") := rfl

theorem Invocation.nextLine_eq (i : Invocation) (seen : Nat) :
    (i.nextLine seen).text = "watch: next: " ++ (i.next seen).text := by
  simp [Invocation.nextLine, Line.append_text, Line.plain_text, oneLine_lit "watch: next: "]

theorem Place.word_eq : Place.issueComment.word = "comment" ∧ Place.reviewComment.word = "review comment" ∧
    Place.review.word = "review" := ⟨rfl, rfl, rfl⟩

theorem Author.suffix_eq : Author.own.suffix = "" ∧ Author.outside.suffix = " outside" := ⟨rfl, rfl⟩

theorem Listed.ofName?_name (l : Listed) : Listed.ofName? l.name = some l := by cases l <;> rfl

theorem Run.text_eq : Run.pending.text = "pending" ∧ ∀ c, (Run.done c).text = c := ⟨rfl, fun _ => rfl⟩

theorem Checks.text_eq (c : Checks) : c.text =
    match Listed.all.filterMap (fun l => (c.get l).map fun r => s!"{l.name}={r.text}") with
    | [] => "none"
    | parts => String.intercalate "," parts := rfl

theorem PullFacts.text_eq (f : PullFacts) : f.text =
    s!"labels={String.intercalate "," f.labels.items} assignees={String.intercalate "," f.assignees.items}" :=
  rfl

theorem sha7_eq (sha : String) : sha7 sha = (sha.take 7).toString := rfl

theorem HeadRoute.word_eq : HeadRoute.checks.word = "checks" ∧ HeadRoute.reviews.word = "reviews" ∧
    HeadRoute.look.word = "second look" := ⟨rfl, rfl, rfl⟩

theorem PollerTime.stamp_eq (t : PollerTime) :
    t.stamp = if t.seconds = 0 then "the first poll" else iso ⟨t.seconds⟩ := rfl

theorem Health.words_eq :
    (∀ p sha, (Health.noRun p sha).words = s!"ci: pr #{p} head {sha7 sha} has no ci run") ∧
    (∀ run, (Health.queued run).words = s!"ci: run {run} is queued past the limit") ∧
    (∀ run, (Health.stale run).words =
      s!"ci: run {run} is not completed, and its head is no longer any open PR's or main") ∧
    (∀ p sha, (Health.rabbitSkipped p sha).words =
      s!"pr #{p} coderabbit skipped at {sha7 sha} while assigned") ∧
    (∀ p sha route, (Health.unread p sha route).words =
      s!"watch: pr #{p} head {sha7 sha} {route.word} unread") :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Health.advice_eq : (∀ p sha route, (Health.unread p sha route).advice = "; read it over REST") ∧
    (∀ p sha, (Health.noRun p sha).advice = "") ∧ (∀ run, (Health.queued run).advice = "") ∧
    (∀ run, (Health.stale run).advice = "") ∧ (∀ p sha, (Health.rabbitSkipped p sha).advice = "") :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Health.line_eq (h : Health) :
    (∀ b, h.line (some b) = Line.plain s!"{h.words} since {iso b.time}{h.advice}") ∧
      h.line none = Line.plain s!"{h.words} cleared" := ⟨fun _ => rfl, rfl⟩

theorem Change.line_eq :
    (∀ p a, (Change.pull ⟨p, none, some a⟩).line =
      Line.plain s!"pr #{p}{a.author.suffix} opened {a.text}") ∧
    (∀ p b a, (Change.pull ⟨p, some b, some a⟩).line = Line.plain s!"pr #{p}{a.author.suffix} {a.text}") ∧
    (∀ p b, (Change.pull ⟨p, some b, none⟩).line =
      Line.plain s!"pr #{p}{b.author.suffix} left the open list") ∧
    (∀ p, (Change.pull ⟨p, none, none⟩).line = Line.plain s!"pr #{p} has no facts") ∧
    (∀ p b a, (Change.head ⟨p, b, some a⟩).line =
      Line.plain s!"pr #{p} head {sha7 a.sha} checks {a.checks.text}") ∧
    (∀ p b, (Change.head ⟨p, some b, none⟩).line = Line.plain s!"pr #{p} head {sha7 b.sha} left") ∧
    (∀ p, (Change.head ⟨p, none, none⟩).line = Line.plain s!"pr #{p} head has no facts") ∧
    (∀ h b a, (Change.health ⟨h, b, a⟩).line = h.line a) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem Post.who_eq (p : Post) :
    p.who = p.place.word ++ " " ++ toString p.id ++ " on #" ++ toString p.thread := rfl

theorem Post.mark_eq (p : Post) :
    (p.edited = true → p.mark = " (edited)") ∧ (p.edited = false → p.mark = "") := by
  constructor <;> intro h <;> simp [Post.mark, h]

theorem Post.line_eq (p : Post) :
    (p.speaker = .typed → p.line = Line.plain ("owner " ++ p.who ++ p.mark ++ ": ") ++ p.excerpt) ∧
    (∀ slug, p.speaker = .app slug → p.line =
      Line.plain ("agent " ++ p.place.word ++ " " ++ toString p.id ++ " (" ++ slug ++ ") on #" ++
        toString p.thread ++ p.mark ++ ": ") ++ p.excerpt) ∧
    (p.speaker = .untold → p.line =
      Line.plain (p.who ++ p.mark ++ " (no app key: the owner or an unrecorded agent): " ++
        (match p.state with | some st => st ++ ": " | none => "")) ++ p.excerpt) := by
  refine ⟨fun h => ?_, fun slug h => ?_, fun h => ?_⟩ <;> simp [Post.line, h]

theorem Refused.line_eq (x : Refused) : x.line =
    match x.kind with
    | .post place => Line.plain s!"watch: {place.word} {x.id}{match x.thread with
        | some p => s!" on #{p}" | none => ""} could not be read: " ++ x.why ++
        Line.plain "; read it over REST"
    | .close => Line.plain (match x.thread with
        | some p => s!"watch: the close of pr #{p} could not be read: "
        | none => s!"watch: a close ({x.id}) could not be read: ") ++ x.why ++
        Line.plain "; read it over REST"
    | .openPull => Line.plain s!"watch: pr #{x.id} could not be read: " ++ x.why ++
        Line.plain "; read it over REST" := rfl

theorem newlyHeard_iff (was now : Topic) (k : Kind) :
    k ∈ newlyHeard was now ↔ now.hears.has k = true ∧ was.hears.has k = false := by
  simp [newlyHeard, Kinds.mem_items, List.mem_filter]

theorem newlyHidden_iff (was now : Topic) (k : Kind) :
    k ∈ newlyHidden was now ↔ was.hears.has k = true ∧ now.hears.has k = false := by
  simp [newlyHidden, Kinds.mem_items, List.mem_filter]

theorem Note.line_eq :
    Note.reset.line = Line.plain "watch: starting over from the current state and the feed's last day; read anything older over REST" ∧
    Note.gap.line = Line.plain "watch: some facts this consumer should see are older than the feed keeps; read GitHub over REST" ∧
    (∀ polls since why, (Note.down polls since why).line =
      Line.plain s!"watch: GitHub failing for {polls} polls since {since.stamp}: " ++ why) ∧
    Note.up.line = Line.plain "watch: GitHub answers again" ∧
    (∀ n r, (Note.redelivering n r).line =
      Line.plain s!"watch: redelivering offer {n}; pass the last line's --seen to take it") ∧
    (∀ was now hidden, (Note.newTopic was now hidden).line =
      Line.plain s!"watch: topic changed: now {now.text}, was {was.text}; newly heard: " ++
        Line.plain s!"{kindsText (newlyHeard was now)}; newly hidden: {kindsText (newlyHidden was now)}" ++
        (if hidden = 0 then Line.plain "" else
          Line.plain s!"; taking this batch passes {hidden} facts since your last taken batch " ++
            Line.plain "that the new topic hides, and the old flags do not bring them back: " ++
            Line.plain "read REST, or use a new name with --since")) :=
  ⟨rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ToldItem.line_eq :
    (∀ ch, (ToldItem.change ch).line = ch.line) ∧ (∀ p, (ToldItem.post p).line = p.line) ∧
    (∀ cl, (ToldItem.closed cl).line = Line.plain
      s!"pr #{cl.number}{cl.author.suffix} {if cl.merged then "merged" else "closed"} at {iso cl.closedAt}") ∧
    (∀ p a, (ToldItem.gone p a).line =
      Line.plain s!"pr #{p}{a.suffix} left the open list with no close read; read it over REST") ∧
    (∀ x, (ToldItem.refused x).line = x.line) ∧ (∀ n, (ToldItem.note n).line = n.line) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem toolNoteLine_eq (t : String) : toolNoteLine t =
    Line.plain s!"watch: main's tool is stale at {t}; run .claude/scripts/watch.sh build" := rfl

theorem batchLines_eq (i : Invocation) (b : Batch) (offer : Nat) (toolNote : Option String) :
    batchLines i b offer toolNote = b.shown.map (·.item.line) ++
      (if b.more = 0 then [] else
        [Line.plain s!"watch: {b.more} more changes are not shown; read them over REST"]) ++
      (match toolNote with
        | some t => [toolNoteLine t]
        | none => []) ++ [i.nextLine offer] := rfl

theorem quietLine_eq (i : Invocation) (minutes offer : Nat) : quietLine i minutes offer =
    Line.plain s!"watch: no change for {i.consumer.app}/{i.consumer.name} in {minutes} min" ++
      Line.plain "; next: " ++ i.next offer := rfl

theorem blindLine_eq (i : Invocation) (minutes offer : Nat) (since : PollerTime) (why : Excerpt) :
    blindLine i minutes offer since why =
      Line.plain s!"watch: blind for {minutes} min, GitHub failing since {since.stamp}: " ++ why ++
        Line.plain "; next: " ++ i.next offer := rfl

namespace Fixture

theorem theDefaultPrintsNoFlag : ({} : Subscription).text = "" := by decide +kernel

theorem aFailuresAgentsFlags :
    ({ topic := { hears := { failed := true, alarms := true } } } : Subscription).text =
      " --topics failed,alarms" := by decide +kernel

theorem aRidingRootsFlags :
    ({ rides := { failed := true, outside := true, alarms := true } } : Subscription).text =
      " --ride failed,outside,alarms" := by decide +kernel

theorem aPrOwnersFlags :
    ({ topic := { on := .items [502, 571] } } : Subscription).text = " --on 502,571" := by
  decide +kernel

theorem everyFlagComesInTheOrderTheParserReadsThem :
    ({ topic := { hears := { failed := true }, on := .items [571] },
        rides := { failed := true } } : Subscription).text = " --topics failed --on 571 --ride failed" ∧
      ({ topic := { hears := { words := true } }, rides := {} } : Subscription).text =
        " --topics words --ride none" := by
  decide +kernel

def theRoot : Invocation := ⟨⟨"claude", "root"⟩, {}, none⟩

def theCi : Invocation :=
  ⟨⟨"claude", "ci"⟩, { topic := { hears := { failed := true, alarms := true } } }, some 30⟩

theorem theTrailerNamesItsFlagsAndTheOffer :
    (theRoot.nextLine 183467).text = "watch: next: .claude/scripts/watch.sh wait --as claude/root --seen 183467" ∧
      (theCi.nextLine 183467).text =
        "watch: next: .claude/scripts/watch.sh wait --as claude/ci --topics failed,alarms --max 30 --seen 183467" := by
  decide +kernel

theorem aBatchEndsWithTheCommand :
    (batchLines theRoot ⟨[aRedCheck, aGreenCheck, anOwnerComment], 3⟩ 183467 (some "abc1234")).map
      (·.text) =
      ["pr #512 head abc1234 checks gate=failure", "pr #513 head def5678 checks gate=success",
        "owner comment 41 on #512: please split it",
        "watch: 3 more changes are not shown; read them over REST",
        "watch: main's tool is stale at abc1234; run .claude/scripts/watch.sh build",
        "watch: next: .claude/scripts/watch.sh wait --as claude/root --seen 183467"] ∧
      (batchLines theRoot ⟨[], 0⟩ 5 none).map (·.text) =
        ["watch: next: .claude/scripts/watch.sh wait --as claude/root --seen 5"] := by
  decide +kernel

theorem theMoreLineCountsTheLinesNotShown :
    (batchLines theRoot ⟨[aRedCheck], 4⟩ 7 none).map (·.text) =
      ["pr #512 head abc1234 checks gate=failure",
        "watch: 4 more changes are not shown; read them over REST",
        "watch: next: .claude/scripts/watch.sh wait --as claude/root --seen 7"] := by
  decide +kernel

theorem theToolNoteNamesTheStaleHeadAndTheBuild :
    (toolNoteLine "def5678").text = "watch: main's tool is stale at def5678; run .claude/scripts/watch.sh build" := by
  decide +kernel

theorem aQuietEndAndABlindEndEachNameTheNextCommand :
    (quietLine theRoot 27 5).text =
      "watch: no change for claude/root in 27 min; next: .claude/scripts/watch.sh wait --as claude/root --seen 5" ∧
    (blindLine theRoot 27 5 ⟨1795425128⟩ (Excerpt.of "no")).text =
      "watch: blind for 27 min, GitHub failing since 2026-11-23T09:12:08Z: no; next: .claude/scripts/watch.sh wait --as claude/root --seen 5" ∧
    (⟨0⟩ : PollerTime).stamp = "the first poll" := by
  decide +kernel

theorem everyPullLineSaysWhoseItIs :
    [ToldItem.closed merged7, .closed ⟨9, .outside, false, ⟨tNow⟩⟩, .gone 7 .outside,
      .change (.pull ⟨7, none, some (ownPull ["a", "b"] ["x"])⟩),
      .change (.pull ⟨9, some (outsidePullFacts []), some (outsidePullFacts ["needs-rebase"])⟩),
      .change (.pull ⟨9, some (outsidePullFacts []), none⟩)].map (·.line.text) =
      ["pr #7 merged at 2026-11-23T10:11:08Z", "pr #9 outside closed at 2026-11-23T10:12:08Z",
        "pr #7 outside left the open list with no close read; read it over REST",
        "pr #7 opened labels=a,b assignees=x", "pr #9 outside labels=needs-rebase assignees=",
        "pr #9 outside left the open list"] := by
  decide +kernel

theorem anOpenedOutsidePullAndARelabelledOwnPullSaySoWhoseTheyAre :
    [ToldItem.change (.pull ⟨9, none, some (outsidePullFacts [])⟩),
      .change (.pull ⟨7, some (ownPull [] []), some (ownPull ["a"] [])⟩)].map (·.line.text) =
      ["pr #9 outside opened labels= assignees=", "pr #7 labels=a assignees="] := by
  decide +kernel

theorem aChangeWithNothingToReadStillHasALine :
    [ToldItem.change (.pull ⟨7, none, none⟩), .change (.head ⟨7, some ⟨shaA.text, redGate⟩, none⟩),
      .change (.head ⟨7, none, none⟩), .change (.health ⟨.queued 41, none, some ⟨⟨1795425128⟩⟩⟩),
      .change (.health ⟨.queued 41, some ⟨⟨1795425128⟩⟩, none⟩)].map (·.line.text) =
      ["pr #7 has no facts", "pr #7 head aaaaaaa left", "pr #7 head has no facts",
        "ci: run 41 is queued past the limit since 2026-11-23T09:12:08Z",
        "ci: run 41 is queued past the limit cleared"] := by
  decide +kernel

def allFourChecks : Checks :=
  { gate := some (.done "success"), prove := some .pending, scorecard := some (.done "success"),
    coderabbit := some (.done "success") }

theorem everyHeadLineListsTheChecksThatExist :
    [ToldItem.change (.head ⟨7, none, some ⟨shaA.text, redGate⟩⟩),
      .change (.head ⟨7, none, some ⟨shaA.text, allFourChecks⟩⟩),
      .change (.head ⟨7, none, some ⟨shaA.text, {}⟩⟩)].map (·.line.text) =
      ["pr #7 head aaaaaaa checks gate=failure",
        "pr #7 head aaaaaaa checks gate=success,prove=pending,scorecard-comment=success,CodeRabbit=success",
        "pr #7 head aaaaaaa checks none"] := by
  decide +kernel

theorem aHeadThatHadChecksPrintsTheChecksAndTheShaItHasNow :
    [ToldItem.change (.head ⟨7, some ⟨shaA.text, pendingGate⟩, some ⟨shaB.text, redGate⟩⟩), red7].map
        (·.line.text) =
      ["pr #7 head bbbbbbb checks gate=failure", "pr #7 head aaaaaaa checks gate=failure"] := by
  decide +kernel

def anEditedCodexReview : Post :=
  Post.of { ownerSaid 44 1795425128 with updated := ⟨1795425129⟩, via := .app "codex", place := .review }

def anApprovalWithNoKey : Post :=
  Post.of { ownerSaid 45 1795425128 with place := .review, via := .noKey, state := some "APPROVED" }

theorem everyKindOfPostSaysWhoSpoke :
    [ToldItem.post (ownerSays 41 512), .post aClaudeAppPost, .post anUntoldPost,
      .post anEditedCodexReview, .post anApprovalWithNoKey].map (·.line.text) =
      ["owner comment 41 on #512: please split it",
        "agent comment 31 (claude) on #336: ## Catch-up: review it",
        "review comment 43 on #512 (no app key: the owner or an unrecorded agent): please split it",
        "agent review 44 (codex) on #512 (edited): please split it",
        "review 45 on #512 (no app key: the owner or an unrecorded agent): APPROVED: please split it"] := by
  decide +kernel

def anEditedOwnerComment : Post := Post.of { ownerSaid 47 1795425128 with updated := ⟨1795425129⟩ }

def anEditedApprovalWithNoKey : Post :=
  Post.of { ownerSaid 48 1795425128 with updated := ⟨1795425129⟩, place := .review, via := .noKey, state := some "APPROVED" }

theorem everyKindOfPostSaysWhenItWasEdited :
    [ToldItem.post anEditedOwnerComment, .post anEditedApprovalWithNoKey].map (·.line.text) =
      ["owner comment 47 on #512 (edited): please split it",
        "review 48 on #512 (edited) (no app key: the owner or an unrecorded agent): APPROVED: please split it"] := by
  decide +kernel

theorem everyKindOfUnreadableItemSaysWhatToRead :
    [ToldItem.refused (unreadable (some 7)), .refused (unreadable none), .refused stillRefused,
      .refused { stillRefused with thread := some 9 },
      .refused { kind := .openPull, id := 9, thread := none, why := Excerpt.of "x" }].map
        (·.line.text) =
      ["watch: comment 51 on #7 could not be read: no app key; read it over REST",
        "watch: comment 51 could not be read: no app key; read it over REST",
        "watch: a close (7) could not be read: no closed_at; read it over REST",
        "watch: the close of pr #9 could not be read: no closed_at; read it over REST",
        "watch: pr #9 could not be read: x; read it over REST"] := by
  decide +kernel

theorem anUnreadablePostNamesItsPlaceAndAnOwnGoneNamesNoAuthor :
    [ToldItem.refused { unreadable (some 7) with kind := .post .reviewComment },
        .refused { unreadable none with kind := .post .review }, .gone 7 .own].map (·.line.text) =
      ["watch: review comment 51 on #7 could not be read: no app key; read it over REST",
        "watch: review 51 could not be read: no app key; read it over REST",
        "pr #7 left the open list with no close read; read it over REST"] := by
  decide +kernel

def wordsAndFailed : Topic := { hears := { words := true, failed := true } }

theorem everyNoteHasItsLine :
    [Note.reset, .gap, .down 5 ⟨0⟩ (Excerpt.of "no"), .up, .redelivering 1 0].map
        (fun n => (ToldItem.note n).line.text) =
      ["watch: starting over from the current state and the feed's last day; read anything older over REST",
        "watch: some facts this consumer should see are older than the feed keeps; read GitHub over REST",
        "watch: GitHub failing for 5 polls since the first poll: no", "watch: GitHub answers again",
        "watch: redelivering offer 1; pass the last line's --seen to take it"] ∧
    (ToldItem.note (.down 5 ⟨1795425128⟩ (Excerpt.of "pulls: no answer"))).line.text =
      "watch: GitHub failing for 5 polls since 2026-11-23T09:12:08Z: pulls: no answer" := by
  decide +kernel

theorem aNarrowedTopicNamesWhatItHidesAndAWidenedOneWhatItHears :
    newlyHeard wordsOnly wordsAndFailed = [.failed] ∧ newlyHidden wordsOnly wordsAndFailed = [] ∧
      newlyHeard wordsAndFailed wordsOnly = [] ∧ newlyHidden wordsAndFailed wordsOnly = [.failed] ∧
      (ToldItem.note (.newTopic wordsOnly wordsAndFailed 0)).line.text.length = 126 ∧
      (ToldItem.note (.newTopic wordsAndFailed wordsOnly 3)).line.text =
        "watch: topic changed: now words on the repository, was words,failed on the repository; newly heard: none; newly hidden: failed; taking this batch passes 3 facts since your last taken batch that the new topic hides, and the old flags do not bring them back: read REST, or use a new name with --since" := by
  decide +kernel

theorem aTopicNamesItsKindsAndItsScope :
    ({ hears := { failed := true }, on := .items [502, 571] } : Topic).text = "failed on #502,#571" ∧
      wordsOnly.text = "words on the repository" := by
  decide +kernel

theorem everyAlarmSaysSinceWhenAndAClearedOneSaysCleared :
    let began : Began := ⟨⟨1795425128⟩⟩
    [Health.noRun 7 shaA.text, .queued 41, .stale 42, .rabbitSkipped 7 shaA.text,
      .unread 7 shaA.text .look].map (fun h => (h.line (some began)).text) =
      ["ci: pr #7 head aaaaaaa has no ci run since 2026-11-23T09:12:08Z",
        "ci: run 41 is queued past the limit since 2026-11-23T09:12:08Z",
        "ci: run 42 is not completed, and its head is no longer any open PR's or main since 2026-11-23T09:12:08Z",
        "pr #7 coderabbit skipped at aaaaaaa while assigned since 2026-11-23T09:12:08Z",
        "watch: pr #7 head aaaaaaa second look unread since 2026-11-23T09:12:08Z; read it over REST"] ∧
      ((Health.unread 7 shaA.text .look).line none).text =
        "watch: pr #7 head aaaaaaa second look unread cleared" := by
  decide +kernel

theorem anUnreadHeadNamesTheRouteItCouldNotRead :
    HeadRoute.all.map (fun r => ((Health.unread 7 shaA.text r).line none).text) =
      ["watch: pr #7 head aaaaaaa checks unread cleared",
        "watch: pr #7 head aaaaaaa reviews unread cleared",
        "watch: pr #7 head aaaaaaa second look unread cleared"] := by
  decide +kernel

theorem aHostileValueIsEscapedNotPrinted :
    let slugged := Post.of { ownerSaid 44 1795425128 with via := .app "a\nb" }
    let escaped := Post.of { ownerSaid 46 1795425128 with body := "x\x1b[2Jy" }
    let hostile : Invocation := ⟨⟨"c\nd", "e"⟩, {}, none⟩
    (ToldItem.post slugged).line.text =
        "agent comment 44 (a\\u{000A}b) on #512: please split it" ∧
      (ToldItem.post escaped).line.text = "owner comment 46 on #512: x\\u{001B}[2Jy" ∧
      (hostile.nextLine 3).text =
        "watch: next: .claude/scripts/watch.sh wait --as c\\u{000A}d/e --seen 3" ∧
      ([ToldItem.post slugged, .post escaped].all fun it => !it.line.text.toList.contains '\n') = true := by
  decide +kernel

theorem anOwnerCommentNamesItsIdAndAnAgentNeverIsCalledTheOwner :
    let typed := ownerSays 41 512
    ("owner comment 41 on #512".toList <+: (ToldItem.post typed).line.text.toList) ∧
      ¬ "owner ".toList <+: (ToldItem.post aClaudeAppPost).line.text.toList ∧
      ¬ "owner ".toList <+: (ToldItem.post anUntoldPost).line.text.toList := by
  decide +kernel

end Fixture

end MitosGate.Watch
