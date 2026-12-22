module

public import Mitos.Core
public import Batteries.Data.List.Basic

@[expose] public section

/-!
# The `uses:` values of a GitHub Actions workflow

A `uses:` key of a job (a reusable workflow) or of a step (an action) names what the workflow
runs. The fact is `requires` of the identity `gha-uses` whose key is the value exactly as written,
`actions/checkout@v4` or `./.github/actions/setup`. The model reads the workflow as lines and
tracks the keys that enclose each line by their indentation.

What it reads is a `uses` key whose enclosing keys are `jobs`, a job id, and for a step also
`steps` and its list item, with a value that is a plain scalar or a quoted scalar with no escape
on one line. What it leaves unread is each form that a line cannot show: a flow collection, an
alias, an anchor or a tag in front of the value, a block scalar, a double-quoted escape and a
single-quoted `''`. A plain scalar that goes over more lines is read as its first line, which
differs from the oracle's value, so the model is wrong on it (#985).
-/

namespace Models.GhaUses

def workflowDir : List Char := ".github/workflows/".toList

def isWorkflow (path : String) : Bool :=
  match path.toList.dropPrefix? workflowDir with
  | none => false
  | some name =>
    !name.isEmpty && !name.contains '/' &&
      ((name.dropSuffix? ".yml".toList).isSome || (name.dropSuffix? ".yaml".toList).isSome)

/-- A workflow file. GitHub runs only the ones in this folder, so each is `source`. -/
def classify (path : String) : Mitos.FileClass := if isWorkflow path then .read .source else .other

theorem classify_yml : classify ".github/workflows/ci.yml" = .read .source := by decide

theorem classify_yaml : classify ".github/workflows/release.yaml" = .read .source := by decide

theorem classify_dotted_name : classify ".github/workflows/ci.test.yml" = .read .source := by decide

theorem classify_other_nested : classify ".github/workflows/sub/ci.yml" = .other := by decide

theorem classify_other_monorepo_workflows : classify "pkg/.github/workflows/ci.yml" = .other := by decide

theorem classify_other_backup : classify ".github/workflows/ci.yml.bak" = .other := by decide

theorem classify_other_other_extension : classify ".github/workflows/ci.json" = .other := by decide

theorem classify_other_directory_itself : classify ".github/workflows/" = .other := by decide

theorem classify_other_actions : classify ".github/actions/setup/action.yml" = .other := by decide

theorem classify_other_dependabot : classify ".github/dependabot.yml" = .other := by decide

theorem classify_other_ymlx : classify ".github/workflows/ci.ymlx" = .other := by decide

def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def usesKey : List Char := "uses".toList

def jobsKey : List Char := "jobs".toList

def stepsKey : List Char := "steps".toList

def indentOf (line : List Char) : Nat := (line.takeWhile (· == ' ')).length

/-- A list marker `- ` with the spaces after it, and the text that follows. -/
def marker : List Char → Option (List Char × List Char)
  | '-' :: ' ' :: rest => some ('-' :: ' ' :: rest.takeWhile (· == ' '), rest.dropWhile (· == ' '))
  | _ => none

theorem marker_append {line lead rest : List Char} (h : marker line = some (lead, rest)) :
    line = lead ++ rest := by
  unfold marker at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [List.takeWhile_append_dropWhile]
  · simp at h

/-- The key of a `key: value` line and what follows its colon. The colon must end the line or
come before a space, so `docker://x` and `a:b` hold no key. -/
def keySplit : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = ':' ∧ (rest.head?.all isBlank) then some ([], rest)
    else (keySplit rest).map fun (key, after) => (c :: key, after)

/-- A block scalar's header, `|` or `>` with its indicators, then nothing or a comment. -/
def trailOk (rest : List Char) : Bool :=
  rest.isEmpty ||
    (rest.head?.any isBlank && (rest.dropWhile isBlank).head?.all (· == '#'))

def blockHeader (value : List Char) : Bool :=
  match value.dropWhile isBlank with
  | c :: rest =>
    (c == '|' || c == '>') &&
      trailOk (rest.dropWhile fun d => d == '+' || d == '-' || d.isDigit)
  | [] => false

def indicators : List Char := "&*!|>%@`[{#,?-:'\"".toList

def plainEnd : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isBlank c && rest.head? == some '#' then ([], c :: rest)
    else
      match plainEnd rest with
      | (value, after) => (c :: value, after)

/-- Splits what follows `uses:` into the text before the value, the value and the text after it. -/
def valueSplit (after : List Char) : Option (List Char × List Char × List Char) :=
  let gap := after.takeWhile isBlank
  let value := after.dropWhile isBlank
  if gap.isEmpty then none
  else
    match value with
    | '"' :: rest =>
      let text := rest.takeWhile (· != '"')
      match rest.dropWhile (· != '"') with
      | '"' :: tail =>
        if !text.isEmpty && !text.contains '\\' && trailOk tail then
          some (gap ++ ['"'], text, '"' :: tail)
        else none
      | _ => none
    | '\'' :: rest =>
      let text := rest.takeWhile (· != '\'')
      match rest.dropWhile (· != '\'') with
      | '\'' :: tail =>
        if !text.isEmpty && tail.head? != some '\'' && trailOk tail then
          some (gap ++ ['\''], text, '\'' :: tail)
        else none
      | _ => none
    | c :: _ =>
      if indicators.contains c then none
      else
        let (raw, after') := plainEnd value
        let n := (raw.reverse.dropWhile isBlank).length
        some (gap, raw.take n, raw.drop n ++ after')
    | [] => none

theorem keySplit_append {line key after : List Char} (h : keySplit line = some (key, after)) :
    line = key ++ ':' :: after := by
  induction line generalizing key after with
  | nil => simp [keySplit] at h
  | cons c rest ih =>
    rw [keySplit] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hc.1]
    · obtain ⟨⟨k, a⟩, hk, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [ih hk]

theorem plainEnd_append (line : List Char) :
    (plainEnd line).1 ++ (plainEnd line).2 = line := by
  induction line with
  | nil => rfl
  | cons c rest ih =>
    unfold plainEnd
    split
    · rfl
    · simp [ih]

theorem valueSplit_append {after pre name post : List Char}
    (h : valueSplit after = some (pre, name, post)) : after = pre ++ name ++ post := by
  have hgap := List.takeWhile_append_dropWhile (p := isBlank) (l := after)
  unfold valueSplit at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · rename_i rest hv
      split at h
      · rename_i tail hr
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := List.takeWhile_append_dropWhile (p := fun c => c != '"') (l := rest)
          rw [hr] at this
          have e := hgap
          rw [hv, ← this] at e
          simpa [List.append_assoc] using e.symm
        · simp at h
      · simp at h
    · rename_i rest hv
      split at h
      · rename_i tail hr
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := List.takeWhile_append_dropWhile (p := fun c => c != '\'') (l := rest)
          rw [hr] at this
          have e := hgap
          rw [hv, ← this] at e
          simpa [List.append_assoc] using e.symm
        · simp at h
      · simp at h
    · rename_i _ _ c rest hv
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have h1 := plainEnd_append (List.dropWhile isBlank after)
        generalize (plainEnd (List.dropWhile isBlank after)) = pe at h1 ⊢
        obtain ⟨raw, rest⟩ := pe
        simp only at h1 ⊢
        rw [List.append_assoc, ← List.append_assoc (List.take _ raw), List.take_append_drop, h1,
          List.takeWhile_append_dropWhile]
    · simp at h

structure Frame where
  col : Nat
  key : Option (List Char)

structure State where
  frames : List Frame
  block : Option Nat

def State.empty : State := ⟨[], none⟩

structure Use where
  pre : List Char
  name : List Char
  post : List Char

def readsHere : List Frame → Bool
  | [⟨_, none⟩, ⟨_, some steps⟩, ⟨_, some _⟩, ⟨_, some jobs⟩] =>
    steps == stepsKey && jobs == jobsKey
  | [⟨_, some _⟩, ⟨_, some jobs⟩] => jobs == jobsKey
  | _ => false

def inBlock (col : Nat) (line : List Char) : Bool := line.all isBlank || col < indentOf line

structure Parts where
  ind : List Char
  lead : List Char
  content : List Char
  item : Bool

def parts (line : List Char) : Parts :=
  let ind := line.takeWhile (· == ' ')
  let body := line.dropWhile (· == ' ')
  match marker body with
  | some (lead, content) => ⟨ind, lead, content, true⟩
  | none => ⟨ind, [], body, false⟩

theorem parts_append (line : List Char) :
    line = (parts line).ind ++ (parts line).lead ++ (parts line).content := by
  unfold parts
  rcases hm : marker (line.dropWhile (· == ' ')) with _ | ⟨lead, content⟩
  · simp [hm, List.takeWhile_append_dropWhile]
  · simp only [hm, List.append_assoc]
    rw [← marker_append hm, List.takeWhile_append_dropWhile]

def nextFrames (frames : List Frame) (indent col : Nat) (item : Bool) : List Frame :=
  if item then
    ⟨indent, none⟩ :: frames.dropWhile fun f => indent < f.col || (f.key.isNone && f.col == indent)
  else frames.dropWhile fun f => col ≤ f.col

def skippable (line : List Char) : Bool :=
  let body := line.dropWhile (· == ' ')
  (body.dropWhile isBlank).isEmpty || body.head? == some '#'

def scan (st : State) (line : List Char) : State × Option Use :=
  if skippable line then (st, none)
  else
    let p := parts line
    let col := p.ind.length + p.lead.length
    let frames := nextFrames st.frames p.ind.length col p.item
    match keySplit p.content with
    | none => (⟨frames, none⟩, none)
    | some (key, after) =>
      let use :=
        if key == usesKey && readsHere frames then
          (valueSplit after).map fun (gap, name, post) =>
            (⟨p.ind ++ p.lead ++ key ++ ':' :: gap, name, post⟩ : Use)
        else none
      (⟨⟨col, some key⟩ :: frames, if blockHeader after then some col else none⟩, use)

def step (st : State) (line : List Char) : State × Option Use :=
  match st.block with
  | some col => if inBlock col line then (st, none) else scan ⟨st.frames, none⟩ line
  | none => scan st line

theorem scan_anchor {st st' : State} {line : List Char} {u : Use}
    (h : scan st line = (st', some u)) : line = u.pre ++ u.name ++ u.post := by
  unfold scan at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · simp at h
    · rename_i key after hk
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, h⟩ := h
      split at h
      · obtain ⟨⟨gap, name, post⟩, hv, he⟩ := Option.map_eq_some_iff.1 h
        subst he
        have e1 := valueSplit_append hv
        have e2 := keySplit_append hk
        have e3 := parts_append line
        rw [e2, e1] at e3
        simpa [List.append_assoc] using e3
      · simp at h

theorem step_anchor {st st' : State} {line : List Char} {u : Use}
    (h : step st line = (st', some u)) : line = u.pre ++ u.name ++ u.post := by
  unfold step at h
  split at h
  · split at h
    · simp at h
    · exact scan_anchor h
  · exact scan_anchor h

abbrev Entry : Type := Nat × List Char

def toFact (e : Entry) : Mitos.Fact :=
  { kind := .requires
    ident := { kind := "gha-uses", key := String.ofList e.2 }
    span := { start := e.1, len := String.utf8Len e.2 }
    scope := .build }

def entry (o : Nat) (u : Use) : Entry := (o + String.utf8Len u.pre, u.name)

def fact (o : Nat) (u : Use) : Mitos.Fact := toFact (entry o u)

def factsFrom : State → List (Nat × List Char) → List Mitos.Fact
  | _, [] => []
  | st, (o, line) :: rest =>
    match step st line with
    | (st', some u) => fact o u :: factsFrom st' rest
    | (st', none) => factsFrom st' rest

def entriesFrom : State → List (Nat × List Char) → List Entry
  | _, [] => []
  | st, (o, line) :: rest =>
    match step st line with
    | (st', some u) => entry o u :: entriesFrom st' rest
    | (st', none) => entriesFrom st' rest

theorem factsFrom_eq_map (st : State) (ls : List (Nat × List Char)) :
    factsFrom st ls = (entriesFrom st ls).map toFact := by
  induction ls generalizing st with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    rcases hs : step st line with ⟨st', r⟩
    cases r <;> simp [factsFrom, entriesFrom, hs, ih, fact]

def entries (s : String) : List Entry := entriesFrom .empty (Mitos.lines s.toList)

def facts (s : String) : List Mitos.Fact := factsFrom .empty (Mitos.lines s.toList)

inductive Reads : State → List (Nat × List Char) → Mitos.Fact → Prop where
  | here {st st' : State} {o : Nat} {line : List Char} {rest : List (Nat × List Char)} {u : Use} :
    step st line = (st', some u) → Reads st ((o, line) :: rest) (fact o u)
  | next {st st' : State} {o : Nat} {line : List Char} {rest : List (Nat × List Char)}
      {r : Option Use} {f : Mitos.Fact} :
    step st line = (st', r) → Reads st' rest f → Reads st ((o, line) :: rest) f

def model : Mitos.Model where
  emits := [⟨.requires, "gha-uses", .build⟩]
  Holds s f := Reads .empty (Mitos.lines s.toList) f

/-- Every fact that holds is one the model declares. -/
theorem reads_declared {st : State} {ls : List (Nat × List Char)} {f : Mitos.Fact}
    (h : Reads st ls f) : f.emission ∈ model.emits := by
  induction h with
  | here => exact .head _
  | next _ _ ih => exact ih

theorem factsFrom_step {st st' : State} {o : Nat} {line : List Char}
    {rest : List (Nat × List Char)} {r : Option Use} (h : step st line = (st', r)) :
    factsFrom st ((o, line) :: rest) = (r.map (fact o)).toList ++ factsFrom st' rest := by
  cases r <;> simp [factsFrom, h]

theorem reads_iff {st : State} {ls : List (Nat × List Char)} {f : Mitos.Fact} :
    Reads st ls f ↔ f ∈ factsFrom st ls := by
  induction ls generalizing st with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; simp [factsFrom] at h
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    rcases hs : step st line with ⟨st', r⟩
    rw [factsFrom_step hs]
    constructor
    · intro h
      cases h with
      | here h1 =>
        rw [hs] at h1
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp
      | next h1 h2 =>
        rw [hs] at h1
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact List.mem_append_right _ (ih.1 h2)
    · intro h
      rcases List.mem_append.1 h with h | h
      · cases r with
        | none => simp at h
        | some u =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
          subst h
          exact .here hs
      · exact .next hs (ih.2 h)

theorem facts_anchored {s : String} {f : Mitos.Fact} (h : f ∈ facts s) :
    f.span.text s.toList = some f.ident.key.toList := by
  have key : ∀ (st : State) (ls : List (Nat × List Char)),
      (∀ p ∈ ls, p ∈ Mitos.lines s.toList) → ∀ f ∈ factsFrom st ls,
        f.span.text s.toList = some f.ident.key.toList := by
    intro st ls
    induction ls generalizing st with
    | nil => intro _ f hf; simp [factsFrom] at hf
    | cons l rest ih =>
      obtain ⟨o, line⟩ := l
      intro hls f hf
      rcases hs : step st line with ⟨st', r⟩
      rw [factsFrom_step hs] at hf
      rcases List.mem_append.1 hf with hf | hf
      · cases r with
        | none => simp at hf
        | some u =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hf
          subst hf
          obtain ⟨pre, post, hsrc, ho, -⟩ :=
            Mitos.Span.text_eq_some.1 (Mitos.mem_lines (hls _ List.mem_cons_self))
          have hu := step_anchor hs
          refine Mitos.Span.text_eq_some.2 ⟨pre ++ u.pre, u.post ++ post, ?_, ?_, ?_⟩
          · simp only [fact, toFact, entry, String.toList_ofList, hsrc, hu, List.append_assoc]
          · simp only [fact, toFact, entry, String.utf8Len_append, ho]
          · simp [fact, toFact]
      · exact ih st' (fun p hp => hls p (List.mem_cons_of_mem _ hp)) f hf
  exact key .empty _ (fun _ hp => hp) f h

theorem holds_anchored {s : String} {f : Mitos.Fact} (h : model.Holds s f) :
    f.span.text s.toList = some f.ident.key.toList :=
  facts_anchored (reads_iff.1 h)

end Models.GhaUses
