module

public import Mitos.Core
public import Models.GoMod.Tokens

@[expose] public section

namespace Models.GoMod

def isGoMod (path : String) : Bool :=
  let fileName := "go.mod".toList
  path.toList == fileName || ('/' :: fileName).isSuffixOf path.toList

/-- Every file named `go.mod` is `source`, wherever it is. The go command finds a module's file by
that name alone, so the Go file policy (`Models.GoFiles`), which follows how it walks packages, does
not apply here. -/
def classify (path : String) : Mitos.FileClass := if isGoMod path then .read .source else .other

theorem classify_root : classify "go.mod" = .read .source := by decide

theorem classify_nested : classify "tools/cmd/go.mod" = .read .source := by decide

theorem classify_longer_name : classify "notgo.mod" = .other := by decide

theorem classify_backup : classify "go.mod.orig" = .other := by decide

theorem classify_directory : classify "go.mod/README" = .other := by decide

theorem classify_testdata : classify "testdata/go.mod" = .read .source := by decide

theorem classify_dot_directory : classify ".hidden/go.mod" = .read .source := by decide

theorem classify_underscore_directory : classify "_scratch/go.mod" = .read .source := by decide

theorem classify_under_testdata : classify "pkg/testdata/extra/go.mod" = .read .source := by decide

inductive Mode where
  | top
  | block (verb : List Char)

/-- What a line states: the module's path, a required path and its version, which is the whole
second token as the file writes it, or a replaced path and its target. The target is a module path or
a folder. A `replace` may name a version of either side, and this entry leaves both out: a reader of
it has to assume that every version of the path is replaced. As with `require`, the entry does not say
that Go accepts the line, such as a module path with no version as the target. -/
inductive Entry where
  | module (path : Stretch)
  | requirement (path version : Stretch)
  | replacement (path target : Stretch)

inductive Reading where
  | blank
  | opens (verb : List Char)
  | closes
  | gives (entry : Entry)
  | unread

def moduleVerb : List Char := ['m', 'o', 'd', 'u', 'l', 'e']

def requireVerb : List Char := ['r', 'e', 'q', 'u', 'i', 'r', 'e']

def replaceVerb : List Char := ['r', 'e', 'p', 'l', 'a', 'c', 'e']

def arrow : List Char := ['=', '>']

/-- The target after the arrow that starts the list: it ends the line, or one version follows it. -/
def targetOf : List Token → Option Token
  | [.word _ sign, target] | [.word _ sign, target, _] => if sign = arrow then some target else none
  | _ => none

def Token.isArrow : Token → Bool
  | .word _ sign => sign = arrow
  | _ => false

/-- `path => target` or `path version => target`. As in Go, an arrow right after the path decides that
no version stands there, whether or not the rest can be read. -/
def replacementOf : List Token → Option Entry
  | path :: rest =>
    match path.path?,
        (targetOf (if rest.head?.any Token.isArrow then rest else rest.tail)).bind Token.path? with
    | some path, some target => some (.replacement path target)
    | _, _ => none
  | [] => none

def entryOf (verb : List Char) : List Token → Option Entry
  | [path] => if verb = moduleVerb then path.path?.map .module else none
  | [path, version] =>
    if verb = requireVerb then path.path?.map (.requirement · version.raw) else none
  | args => if verb = replaceVerb then replacementOf args else none

def statement (verb : List Char) (args : List Token) : Reading :=
  match entryOf verb args with
  | some entry => .gives entry
  | none => .unread

def Mode.read (mode : Mode) (lineTokens : List Token) : Reading :=
  match mode, lineTokens with
  | _, [] => .blank
  | .top, [.word _ verb, .openParen _] => .opens verb
  | .top, .word _ verb :: args => statement verb args
  | .top, _ => .unread
  | .block _, [.closeParen _] => .closes
  | .block verb, args => statement verb args

def Mode.step (mode : Mode) (line : Nat × List Char) : Mode × Reading :=
  match mode.read (tokens line.1 line.2) with
  | .opens verb => (.block verb, .opens verb)
  | .closes => (.top, .closes)
  | reading => (mode, reading)

def readingsFrom : Mode → List (Nat × List Char) → List (Nat × Reading)
  | _, [] => []
  | mode, line :: rest =>
    match mode.step line with
    | (next, reading) => (line.1, reading) :: readingsFrom next rest

def readings (s : String) : List (Nat × Reading) :=
  readingsFrom .top (Mitos.lines s.toList)

def Reading.entry? (reading : Reading) : Option Entry :=
  match reading with
  | .gives entry => some entry
  | _ => none

def entries (s : String) : List Entry :=
  (readings s).filterMap fun r => r.2.entry?

def field (name : String) (at' : Stretch) : Mitos.Field :=
  { name := name
    span := { start := at'.1, len := String.utf8Len at'.2 }
    text := String.ofList at'.2 }

def Entry.observation : Entry → Mitos.Observation
  | .module path => { type := "go.module", fields := [field "module" path] }
  | .requirement path version =>
    { type := "go.requirement", fields := [field "module" path, field "version" version] }
  | .replacement path target =>
    { type := "go.replace", fields := [field "module" path, field "target" target] }

def observations (s : String) : List Mitos.Observation := (entries s).map Entry.observation

def types : List Mitos.ObsType :=
  [{ name := "go.module", scope := .runtime, site := "module"
     shapes := [{ fields := ["module"],
                  key := some { kind := "go-module", parts := [.field "module"] } }] },
   { name := "go.requirement", scope := .runtime, site := "module"
     shapes := [{ fields := ["module", "version"],
                  key := some { kind := "go-module", parts := [.field "module"] } }] },
   { name := "go.replace", scope := .runtime, site := "module"
     shapes := [{ fields := ["module", "target"], key := none }] }]

def model : Mitos.Model where
  types := types
  Holds s o := o ∈ observations s

/-- The path, which is the site of every type. -/
def Entry.path : Entry → Stretch
  | .module path | .requirement path _ | .replacement path _ => path

theorem conforms (entry : Entry) : Mitos.Conforms types entry.observation := by
  cases entry <;> rfl

theorem site_observation (entry : Entry) :
    Mitos.site? types entry.observation =
      some ⟨entry.path.1, String.utf8Len entry.path.2⟩ := by
  cases entry <;> rfl

/-- Every stretch of an entry reads in its line. -/
def Entry.ReadsIn (offset : Nat) (line : List Char) : Entry → Prop
  | .module path => GoMod.ReadsIn offset line path
  | .requirement path version =>
    GoMod.ReadsIn offset line path ∧ GoMod.ReadsIn offset line version
  | .replacement path target =>
    GoMod.ReadsIn offset line path ∧ GoMod.ReadsIn offset line target

theorem Entry.ReadsIn.path {offset : Nat} {line : List Char} {entry : Entry}
    (h : entry.ReadsIn offset line) : GoMod.ReadsIn offset line entry.path := by
  cases entry with
  | module path => exact h
  | requirement path version => exact h.1
  | replacement path target => exact h.1

theorem mem_of_targetOf {args : List Token} {target : Token} (h : targetOf args = some target) :
    target ∈ args := by
  unfold targetOf at h
  split at h
  · split at h <;> cases h
    simp
  · split at h <;> cases h
    simp
  · cases h

theorem replacementOf_readsIn {offset : Nat} {line : List Char} {args : List Token} {entry : Entry}
    (ha : ∀ token ∈ args, token ∈ tokens offset line) (h : replacementOf args = some entry) :
    entry.ReadsIn offset line := by
  unfold replacementOf at h
  split at h
  · rename_i path rest
    split at h
    · rename_i hp ht
      cases h
      obtain ⟨target, ht, hs⟩ := Option.bind_eq_some_iff.1 ht
      refine ⟨tokens_path (ha _ List.mem_cons_self) hp,
        tokens_path (ha _ (List.mem_cons_of_mem _ ?_)) hs⟩
      split at ht
      · exact mem_of_targetOf ht
      · exact List.mem_of_mem_tail (mem_of_targetOf ht)
    · cases h
  · cases h

theorem entryOf_readsIn {offset : Nat} {line verb : List Char} {args : List Token} {entry : Entry}
    (ha : ∀ token ∈ args, token ∈ tokens offset line) (h : entryOf verb args = some entry) :
    entry.ReadsIn offset line := by
  unfold entryOf at h
  split at h
  · split at h
    · obtain ⟨path, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact tokens_path (ha _ List.mem_cons_self) hp
    · cases h
  · split at h
    · obtain ⟨path, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨tokens_path (ha _ List.mem_cons_self) hp,
        tokens_raw (ha _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    · cases h
  · split at h
    · exact replacementOf_readsIn ha h
    · cases h

theorem statement_readsIn {offset : Nat} {line verb : List Char} {args : List Token}
    {entry : Entry} (ha : ∀ token ∈ args, token ∈ tokens offset line)
    (h : statement verb args = .gives entry) : entry.ReadsIn offset line := by
  unfold statement at h
  split at h
  · rename_i he
    cases h
    exact entryOf_readsIn ha he
  · cases h

theorem Mode.read_readsIn {mode : Mode} {offset : Nat} {line : List Char} {lineTokens : List Token}
    {entry : Entry} (ha : ∀ token ∈ lineTokens, token ∈ tokens offset line)
    (h : mode.read lineTokens = .gives entry) : entry.ReadsIn offset line := by
  unfold Mode.read at h
  split at h
  · cases h
  · cases h
  · exact statement_readsIn (fun token hm => ha token (List.mem_cons_of_mem _ hm)) h
  · cases h
  · cases h
  · exact statement_readsIn ha h

theorem Mode.step_reading (mode : Mode) (line : Nat × List Char) :
    (mode.step line).2 = mode.read (tokens line.1 line.2) := by
  unfold Mode.step
  split <;> rename_i h <;> simp only [h]

theorem mem_readingsFrom {mode : Mode} {ls : List (Nat × List Char)} {offset : Nat}
    {reading : Reading} (h : (offset, reading) ∈ readingsFrom mode ls) :
    ∃ (before : Mode) (line : List Char),
      (offset, line) ∈ ls ∧ before.read (tokens offset line) = reading := by
  induction ls generalizing mode with
  | nil => exact absurd h List.not_mem_nil
  | cons l rest ih =>
    obtain ⟨o, line⟩ := l
    have hr := Mode.step_reading mode (o, line)
    unfold readingsFrom at h
    rcases hs : mode.step (o, line) with ⟨next, r⟩
    rw [hs] at h hr
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨mode, line, List.mem_cons_self, hr.symm⟩
    · obtain ⟨before, l', hl, hread⟩ := ih h
      exact ⟨before, l', List.mem_cons_of_mem _ hl, hread⟩

theorem Mode.entry_readsIn {mode : Mode} {offset : Nat} {line : List Char} {entry : Entry}
    (h : (mode.read (tokens offset line)).entry? = some entry) : entry.ReadsIn offset line := by
  cases hr : mode.read (tokens offset line) with
  | gives e =>
    rw [hr] at h
    cases h
    exact Mode.read_readsIn (fun _ hm => hm) hr
  | _ => rw [hr] at h; cases h

theorem readsIn_text {s : String} {offset : Nat} {line : List Char} {at' : Stretch}
    (hl : (offset, line) ∈ Mitos.lines s.toList) (h : ReadsIn offset line at') (name : String) :
    (field name at').span.text s.toList = some (field name at').text.toList := by
  obtain ⟨pre, post, hline, hstart⟩ := h
  obtain ⟨pre', post', hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines hl)
  refine Mitos.Span.text_eq_some.2 ⟨pre' ++ pre, post ++ post', ?_, ?_, ?_⟩
  · simp only [field, String.toList_ofList, hs, hline, List.append_assoc]
  · simp only [field, String.utf8Len_append, ho, hstart]
  · simp only [field, String.toList_ofList]

theorem observations_read {s : String} {o : Mitos.Observation} (h : o ∈ observations s) :
    Mitos.FieldsRead s o := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨⟨offset, reading⟩, hr, he⟩ := List.mem_filterMap.1 he
  obtain ⟨before, line, hl, rfl⟩ := mem_readingsFrom hr
  have hread := Mode.entry_readsIn he
  intro f hf
  cases entry with
  | module path =>
    cases List.mem_singleton.1 hf
    exact readsIn_text hl hread _
  | requirement path version | replacement path target =>
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact readsIn_text hl hread.1 _
    · exact readsIn_text hl hread.2 _

theorem ReadsIn.within {offset : Nat} {line : List Char} {at' : Stretch}
    (h : ReadsIn offset line at') :
    offset ≤ at'.1 ∧ at'.1 ≤ offset + String.utf8Len line := by
  obtain ⟨pre, post, rfl, h⟩ := h
  simp only [String.utf8Len_append]
  omega

theorem readingsFrom_pairwise (mode : Mode) {ls : List (Nat × List Char)}
    (h : ls.Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1) :
    (readingsFrom mode ls).Pairwise fun a b =>
      ∀ e ∈ a.2.entry?, ∀ e' ∈ b.2.entry?, e.path.1 < e'.path.1 := by
  induction ls generalizing mode with
  | nil => exact List.Pairwise.nil
  | cons l rest ih =>
    rw [List.pairwise_cons] at h
    rw [readingsFrom]
    rcases hs : mode.step l with ⟨next, reading⟩
    have hr : reading = mode.read (tokens l.1 l.2) := by rw [← Mode.step_reading, hs]
    refine List.Pairwise.cons ?_ (ih next h.2)
    rintro ⟨o, r⟩ hb e he e' he'
    obtain ⟨before, line, hl, rfl⟩ := mem_readingsFrom hb
    rw [hr] at he
    have h1 := (Mode.entry_readsIn (Option.mem_def.1 he)).path.within
    have h2 := (Mode.entry_readsIn (Option.mem_def.1 he')).path.within
    have h3 : l.1 + String.utf8Len l.2 < o := h.1 (o, line) hl
    omega

/-- Each entry's path starts after the path of the entry before it. -/
theorem entries_pairwise (s : String) :
    (entries s).Pairwise fun a b => a.path.1 < b.path.1 :=
  (readingsFrom_pairwise .top (Mitos.lines_pairwise s.toList)).filterMap _ fun _ _ h => h

theorem entries_unique {s : String} {a b : Entry} (ha : a ∈ entries s) (hb : b ∈ entries s)
    (h : a.path.1 = b.path.1) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.1 (entries_pairwise s)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (Nat.ne_of_lt (hp i j hi hj hij))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (hp j i hj hi hij))

end Models.GoMod
