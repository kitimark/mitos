module

public import Mitos.Core
public import Batteries.Data.List.Basic

@[expose] public section

/-!
# The `uses:` values of a GitHub Actions workflow

A `uses:` key of a job (a reusable workflow) or of a step (an action) names what the workflow
runs. It is one `gha.uses`, whose field `value` is the value exactly as written,
`actions/checkout@v4` or `./.github/actions/setup`, and is its key with the identity kind
`gha-uses`. The model reads the workflow as lines and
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

/-- A value: the byte offset where it starts, and its characters. -/
abbrev Entry : Type := Nat × List Char

def entry (o : Nat) (u : Use) : Entry := (o + String.utf8Len u.pre, u.name)

def entriesFrom : State → List (Nat × List Char) → List Entry
  | _, [] => []
  | st, (o, line) :: rest =>
    match step st line with
    | (st', some u) => entry o u :: entriesFrom st' rest
    | (st', none) => entriesFrom st' rest

def entries (s : String) : List Entry := entriesFrom .empty (Mitos.lines s.toList)

inductive Reads : State → List (Nat × List Char) → Entry → Prop where
  | here {st st' : State} {o : Nat} {line : List Char} {rest : List (Nat × List Char)} {u : Use} :
    step st line = (st', some u) → Reads st ((o, line) :: rest) (entry o u)
  | next {st st' : State} {o : Nat} {line : List Char} {rest : List (Nat × List Char)}
      {r : Option Use} {e : Entry} :
    step st line = (st', r) → Reads st' rest e → Reads st ((o, line) :: rest) e

def observation (e : Entry) : Mitos.Observation :=
  { type := "gha.uses"
    fields := [
      { name := "value"
        span := { start := e.1, len := String.utf8Len e.2 }
        text := String.ofList e.2 }] }

def observations (s : String) : List Mitos.Observation := (entries s).map observation

def types : List Mitos.ObsType :=
  [{ name := "gha.uses", scope := .build, site := "value"
     shapes := [{ fields := ["value"],
                  key := some { kind := "gha-uses", parts := [.field "value"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, Reads .empty (Mitos.lines s.toList) e ∧ o = observation e

theorem conforms (e : Entry) : Mitos.Conforms types (observation e) := rfl

theorem site_observation (e : Entry) :
    Mitos.site? types (observation e) = some ⟨e.1, String.utf8Len e.2⟩ := rfl

theorem entriesFrom_step {st st' : State} {o : Nat} {line : List Char}
    {rest : List (Nat × List Char)} {r : Option Use} (h : step st line = (st', r)) :
    entriesFrom st ((o, line) :: rest) = (r.map (entry o)).toList ++ entriesFrom st' rest := by
  cases r <;> simp [entriesFrom, h]

theorem reads_iff {st : State} {ls : List (Nat × List Char)} {e : Entry} :
    Reads st ls e ↔ e ∈ entriesFrom st ls := by
  induction ls generalizing st with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; simp [entriesFrom] at h
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    rcases hs : step st line with ⟨st', r⟩
    rw [entriesFrom_step hs]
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

theorem holds_iff {s : String} {o : Mitos.Observation} :
    model.Holds s o ↔ o ∈ observations s := by
  simp only [model, reads_iff, observations, entries, List.mem_map, eq_comm]

/-- Each entry comes from one line, and stands in it. -/
theorem mem_entriesFrom {st : State} {ls : List (Nat × List Char)} {e : Entry}
    (h : e ∈ entriesFrom st ls) :
    ∃ o line pre post, (o, line) ∈ ls ∧ line = pre ++ e.2 ++ post ∧
      e.1 = o + String.utf8Len pre := by
  induction ls generalizing st with
  | nil => simp [entriesFrom] at h
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    rcases hs : step st line with ⟨st', r⟩
    rw [entriesFrom_step hs] at h
    rcases List.mem_append.1 h with h | h
    · cases r with
      | none => simp at h
      | some u =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact ⟨o, line, u.pre, u.post, List.mem_cons_self, step_anchor hs, rfl⟩
    · obtain ⟨o', line', pre, post, hl, h⟩ := ih h
      exact ⟨o', line', pre, post, List.mem_cons_of_mem _ hl, h⟩

theorem observations_read {s : String} {o : Mitos.Observation} (h : o ∈ observations s) :
    Mitos.FieldsRead s o := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨o, line, pre, post, hl, hline, hstart⟩ := mem_entriesFrom he
  obtain ⟨pre', post', hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines hl)
  intro f hf
  cases List.mem_singleton.1 hf
  refine Mitos.Span.text_eq_some.2 ⟨pre' ++ pre, post ++ post', ?_, ?_, ?_⟩
  · simp only [String.toList_ofList, hs, hline, List.append_assoc]
  · simp only [String.utf8Len_append, ho, hstart]
  · simp only [String.toList_ofList]

theorem entriesFrom_pairwise (st : State) {ls : List (Nat × List Char)}
    (h : ls.Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1) :
    (entriesFrom st ls).Pairwise fun a b => a.1 < b.1 := by
  induction ls generalizing st with
  | nil => exact List.Pairwise.nil
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    obtain ⟨head, tail⟩ := List.pairwise_cons.1 h
    rcases hs : step st line with ⟨st', r⟩
    rw [entriesFrom_step hs]
    cases r with
    | none => simpa using ih st' tail
    | some u =>
      refine List.Pairwise.cons (fun e he => ?_) (ih st' tail)
      obtain ⟨o', line', pre, post, hl, -, hstart⟩ := mem_entriesFrom he
      have hlt : o + String.utf8Len line < o' := head (o', line') hl
      have hlen := congrArg String.utf8Len (step_anchor hs)
      simp only [String.utf8Len_append] at hlen
      simp only [entry]
      omega

/-- Each value starts after the value before it. -/
theorem entries_pairwise (s : String) : (entries s).Pairwise fun a b => a.1 < b.1 :=
  entriesFrom_pairwise .empty (Mitos.lines_pairwise s.toList)

theorem entries_unique {s : String} {a b : Entry} (ha : a ∈ entries s) (hb : b ∈ entries s)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.1 (entries_pairwise s)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (Nat.ne_of_lt (hp i j hi hj hij))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (hp j i hj hi hij))

end Models.GhaUses
