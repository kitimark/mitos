module

public import Mitos.Core
public import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.TakeWhile
public import Models.GoFiles

@[expose] public section

/-!
# The DeployBinding model

One YAML file names an environment and a workload, and then either the Go main package that the
workload runs or the service that each of its keys points to:

```yaml
environment: production        environment: production
workload: checkout             workload: checkout
program: example.test/checkout env:
                                 - name: STATUS_ADDR
                                   service: north
```

The spelling is fixed: this order, this indentation, plain scalars and LF line ends. Blank lines and
whole-line comments may stand anywhere. A `program` line is one `deploy.workload`, and an item of `env`
is one `deploy.binding`. No type has a key, so a shared variable name links nothing by itself.

Any other spelling is a `deploy.binding-gap`, never silence (`read_ne_nil`). Its shape says how much of
the file the model could still read:

- `environment`, `workload`, `key`, `at`: one item whose target is not a plain `service`, such as
  `value: north:50051`. The rest of the file is read.
- `environment`, `workload`, `at`: the first two lines are read and the rest is not. There is one for
  each line of the rest that starts in the first column.
- `at`: any other file that holds both `environment` and `workload` as words, also in a comment or in
  prose. `at` is the first `environment`.

A rest that holds one of the two words again may name another environment or workload, as a second
document does, so such a file has only the last shape. So has a file that holds a template's `{{`, which
can put any line anywhere. An item keeps its gap to itself only if each of its lines is a plain key with a
value from a short list of forms (`entryKey?`). An anchor, a block scalar or an open quote is not on the
list, because it can reach past the item or name its key again.

The model does not see a key spelled with an escape, such as `"\x77orkload"`, or a template that does not
itself hold both words.
-/

namespace Models.DeployBinding

/-- A `.yaml` or `.yml` file, always as `source`. The folder rules of Go do not apply: a folder named
`test` is often the test environment. -/
def classify (path : String) : Mitos.FileClass :=
  let (dirs, name) := GoFiles.parts path
  if ".yaml".toList.isSuffixOf name || ".yml".toList.isSuffixOf name then
    if "vendor".toList ∈ dirs then .excluded .vendored
    else if "testdata".toList ∈ dirs then .excluded .testdata
    else .read .source
  else .other

theorem classify_cases :
    ["deploy.yaml", "deploy/production/checkout.yml", "test/checkout.yaml", "examples/x.yaml",
      ".github/workflows/ci.yml", "_x/a.yaml", "vendor.yaml", "vendor/a/x.yaml", "a/vendor/testdata/x.yml",
      "pkg/testdata/x.yaml", "x.yaml.tmpl", "x.YAML", "yaml", "yaml/x.json", "x.yaml/README"].map
      classify =
    [.read .source, .read .source, .read .source, .read .source, .read .source, .read .source,
      .read .source, .excluded .vendored, .excluded .vendored, .excluded .testdata, .other, .other,
      .other, .other, .other] := by
  decide

/-! ## Lines and words -/

/-- Where a text starts in the file, in bytes, and its characters. -/
abbrev Stretch : Type := Nat × List Char

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- A line that says nothing: spaces, or a comment. Some YAML readers refuse a line with only a tab. -/
def skipped (line : List Char) : Bool :=
  line.all (· == ' ') || (line.dropWhile (· == ' ')).head? == some '#'

/-- The lines that say something. -/
def lines (s : List Char) : List Stretch := (Mitos.lines s).filter fun l => !skipped l.2

/-- A character that no YAML reader takes for a line end or refuses, or an LF. -/
def isClean (c : Char) : Bool :=
  c == '\n' || c == '\t' ||
    (decide (0x20 ≤ c.toNat) && !(decide (0x7F ≤ c.toNat) && decide (c.toNat ≤ 0x9F)) &&
      c.toNat != 0x2028 && c.toNat != 0x2029 && c.toNat != 0xFEFF && c.toNat != 0xFFFE && c.toNat != 0xFFFF)

/-- The file holds a template's `{{`. -/
def isTemplate : List Char → Bool
  | '{' :: '{' :: _ => true
  | _ :: cs => isTemplate cs
  | [] => false

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

/-- `w` stands in `s` with no word character next to it. -/
def Word (w s : List Char) : Prop :=
  ∃ pre post, s = pre ++ w ++ post ∧ pre.getLast?.all (!isWordChar ·) ∧ post.head?.all (!isWordChar ·)

/-- The offset of the first `w` in `s` that is a word. `prev` is the character before `s`, and `o` is
the offset of `s`. -/
def findWord (w : List Char) (prev : Option Char) (o : Nat) : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if prev.all (!isWordChar ·) && w.isPrefixOf (c :: cs) &&
        ((c :: cs).drop w.length).head?.all (!isWordChar ·) then some o
    else findWord w (some c) (o + c.utf8Size) cs

def holdsWord (w : String) (s : List Char) : Bool := (findWord w.toList none 0 s).isSome

/-- The words that YAML reads as something other than text, in small letters. -/
def otherTypes : List (List Char) :=
  ["y", "n", "yes", "no", "on", "off", "true", "false", "null"].map String.toList

def isScalarChar (c : Char) : Bool := c.isAlphanum || "-._/~+".toList.contains c

/-- A plain scalar that every YAML reader takes for the text it is. -/
def isScalar : List Char → Bool
  | [] => false
  | c :: cs => c.isAlpha && cs.all isScalarChar && !otherTypes.contains ((c :: cs).map Char.toLower)

/-- The scalar of a line that is `lead` and then only a scalar. -/
def scalarAfter (lead : String) (l : Stretch) : Option Stretch :=
  (l.2.dropPrefix? lead.toList).bind fun rest =>
    if isScalar rest then some (l.1 + String.utf8Len lead.toList, rest) else none

def firstWord (l : Stretch) : Option Stretch :=
  match (l.2.dropWhile isBlank).takeWhile (!isBlank ·) with
  | [] => none
  | w => some (l.1 + String.utf8Len (l.2.takeWhile isBlank), w)

def startsBlank (l : Stretch) : Bool := l.2.head?.any isBlank

/-! ## The form -/

inductive Entry where
  | workload (environment workload program : Stretch)
  | binding (environment workload key service : Stretch)
  | itemGap (environment workload key at_ : Stretch)
  | entryGap (environment workload at_ : Stretch)
  | fileGap (at_ : Stretch)
  deriving DecidableEq

/-- An item of `env`: its key, and the lines after its first. -/
structure Item where
  key  : Stretch
  rest : List Stretch

/-- A line of an item after its first: four spaces, then `fifth?`. -/
def isDeep (l : Stretch) : Bool := "    ".toList.isPrefixOf l.2

def fifth? (l : Stretch) : Option Char := l.2[4]?

def isKeyChar (c : Char) : Bool := c.isAlphanum || "._/-".toList.contains c

/-- A character that reaches no further than its line, wherever it stands in a value. -/
def isValueChar (c : Char) : Bool := c.isAlphanum || " -._/~+:@%=,#$()".toList.contains c

/-- `v` is value characters between two `q`. -/
def isQuoted (q : Char) : List Char → Bool
  | [] => false
  | c :: rest => c == q && rest.getLast? == some q && rest.dropLast.all isValueChar

def isValue (v : List Char) : Bool := v.all isValueChar || isQuoted '"' v || isQuoted '\'' v

/-- The key of a line that is spaces and then `key:` or `key: value`, all in plain characters. -/
def entryKey? (line : List Char) : Option (List Char) :=
  let body := line.dropWhile (· == ' ')
  let key := body.takeWhile isKeyChar
  if key.isEmpty then none
  else
    match body.dropWhile isKeyChar with
    | [':'] => some key
    | ':' :: ' ' :: value => if isValue value then some key else none
    | _ => none

/-- The lines after an item's first do not go on with its key, and each is a plain entry that does not
give the item another `name`. -/
def isContained (rest : List Stretch) : Bool :=
  rest.head?.all (fun l => (fifth? l).all (!isBlank ·)) &&
    rest.all fun l =>
      (entryKey? l.2).any fun key => (fifth? l).any (· == ' ') || key != "name".toList

/-- The items that the lines are, and before them the lines that belong to an item further up. -/
def itemsFrom : List Stretch → Option (List Stretch × List Item)
  | [] => some ([], [])
  | l :: ls =>
    (itemsFrom ls).bind fun (rest, items) =>
      if isDeep l then some (l :: rest, items)
      else if isContained rest then
        (scalarAfter "  - name: " l).map fun key => ([], ⟨key, rest⟩ :: items)
      else none

def Item.entry (e w : Stretch) (i : Item) : Entry :=
  match i.rest with
  | [] => .itemGap e w i.key i.key
  | l :: more =>
    match scalarAfter "    service: " l, more with
    | some service, [] => .binding e w i.key service
    | _, _ => .itemGap e w i.key ((firstWord l).getD i.key)

/-- The body is one `program` line. -/
def program? (e w : Stretch) : List Stretch → Option (List Entry)
  | [l] => (scalarAfter "program: " l).map fun p => [.workload e w p]
  | _ => none

/-- The body is `env:` and items. -/
def env? (e w : Stretch) : List Stretch → Option (List Entry)
  | l :: ls =>
    if l.2 = "env:".toList then
      match itemsFrom ls with
      | some ([], i :: items) => some ((i :: items).map (Item.entry e w))
      | _ => none
    else none
  | [] => none

/-- The body is neither, and does not name an environment or a workload again. -/
def rest? (e w : Stretch) (body : List Stretch) : Option (List Entry) :=
  if body.any fun l => holdsWord "environment" l.2 || holdsWord "workload" l.2 then none
  else some ((body.filter (!startsBlank ·)).filterMap fun l => (firstWord l).map (.entryGap e w))

/-- What a file says whose first two lines are read. The third may not go on with the second. -/
def form? : List Stretch → Option (List Entry)
  | l₁ :: l₂ :: l₃ :: body =>
    (scalarAfter "environment: " l₁).bind fun e =>
      (scalarAfter "workload: " l₂).bind fun w =>
        if startsBlank l₃ then none
        else (program? e w (l₃ :: body)).or ((env? e w (l₃ :: body)).or (rest? e w (l₃ :: body)))
  | _ => none

def fileGap? (s : List Char) : Option Entry :=
  if holdsWord "workload" s then
    (findWord "environment".toList none 0 s).map fun o => .fileGap (o, "environment".toList)
  else none

/-- What the file states, in file order. -/
def read (s : List Char) : List Entry :=
  match if s.all isClean && !isTemplate s then form? (lines s) else none with
  | some es => es
  | none => (fileGap? s).toList

/-! ## The observations -/

def field (name : String) (p : Stretch) : Mitos.Field :=
  { name, span := { start := p.1, len := String.utf8Len p.2 }, text := String.ofList p.2 }

def Entry.observation : Entry → Mitos.Observation
  | .workload e w p =>
    { type := "deploy.workload"
      fields := [field "environment" e, field "workload" w, field "program" p] }
  | .binding e w k v =>
    { type := "deploy.binding"
      fields := [field "environment" e, field "workload" w, field "key" k, field "service" v] }
  | .itemGap e w k a =>
    { type := "deploy.binding-gap"
      fields := [field "environment" e, field "workload" w, field "key" k, field "at" a] }
  | .entryGap e w a =>
    { type := "deploy.binding-gap"
      fields := [field "environment" e, field "workload" w, field "at" a] }
  | .fileGap a => { type := "deploy.binding-gap", fields := [field "at" a] }

def types : List Mitos.ObsType :=
  [{ name := "deploy.workload", scope := .runtime, site := "program"
     shapes := [{ fields := ["environment", "workload", "program"] }] },
   { name := "deploy.binding", scope := .runtime, site := "key"
     shapes := [{ fields := ["environment", "workload", "key", "service"] }] },
   { name := "deploy.binding-gap", scope := .runtime, site := "at", gap := true
     shapes := [
       { fields := ["environment", "workload", "key", "at"] },
       { fields := ["environment", "workload", "at"] },
       { fields := ["at"] }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e ∈ read s.toList, o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by cases e <;> rfl

def Entry.site : Entry → Stretch
  | .workload _ _ p => p
  | .binding _ _ k _ => k
  | .itemGap _ _ _ a | .entryGap _ _ a | .fileGap a => a

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  cases e <;> rfl

def Entry.stretches : Entry → List Stretch
  | .workload e w p => [e, w, p]
  | .binding e w k v => [e, w, k, v]
  | .itemGap e w k a => [e, w, k, a]
  | .entryGap e w a => [e, w, a]
  | .fileGap a => [a]

/-! ## Words -/

theorem findWord_eq_some {w s : List Char} {prev : Option Char} {o n : Nat}
    (h : findWord w prev o s = some n) :
    ∃ pre post, s = pre ++ w ++ post ∧ n = o + String.utf8Len pre ∧
      (pre.getLast?.or prev).all (!isWordChar ·) ∧ post.head?.all (!isWordChar ·) := by
  induction s generalizing prev o with
  | nil => simp [findWord] at h
  | cons c cs ih =>
    unfold findWord at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hp, hw⟩, hn⟩ := hc
      obtain ⟨post, hpost⟩ := List.isPrefixOf_iff_prefix.1 hw
      refine ⟨[], post, by simp [hpost], by simp, by simpa using hp, ?_⟩
      rw [← hpost, List.drop_left] at hn
      exact hn
    · obtain ⟨pre, post, hs, hn, hl, hr⟩ := ih h
      refine ⟨c :: pre, post, by simp [hs], by simp [hn]; omega, ?_, hr⟩
      cases pre with
      | nil => simpa using hl
      | cons d pre =>
        rw [List.getLast?_cons_cons]
        rcases hd : (d :: pre).getLast? with _ | x
        · simp at hd
        · rw [hd] at hl; exact hl

theorem findWord_isSome {w pre post : List Char} {prev : Option Char} {o : Nat} (hw : w ≠ [])
    (hl : (pre.getLast?.or prev).all (!isWordChar ·)) (hr : post.head?.all (!isWordChar ·)) :
    (findWord w prev o (pre ++ w ++ post)).isSome := by
  induction pre generalizing prev o with
  | nil =>
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hw
    have : (c :: cs).isPrefixOf (c :: cs ++ post) = true :=
      List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
    simp only [List.nil_append, List.cons_append] at this ⊢
    unfold findWord
    have hd : ((c :: (cs ++ post)).drop (c :: cs).length) = post := by
      rw [← List.cons_append, List.drop_left]
    simp only [List.getLast?_nil, Option.none_or] at hl
    rw [hd, this, hl, hr]
    rfl
  | cons c pre ih =>
    simp only [List.cons_append]
    unfold findWord
    split
    · rfl
    · refine ih ?_
      cases pre with
      | nil => simpa using hl
      | cons d pre =>
        rw [List.getLast?_cons_cons] at hl
        rcases hd : (d :: pre).getLast? with _ | x
        · simp at hd
        · rw [hd] at hl; exact hl

theorem holdsWord_iff {w : String} {s : List Char} (hw : w.toList ≠ []) :
    holdsWord w s = true ↔ Word w.toList s := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨pre, post, hs, -, hl, hr⟩ := findWord_eq_some hn
    exact ⟨pre, post, hs, by simpa using hl, hr⟩
  · rintro ⟨pre, post, rfl, hl, hr⟩
    exact findWord_isSome hw (by simpa using hl) hr

/-! ## Every field reads in the file, and sites come in order -/

/-- `p` stands in the line `l`. -/
def In (l p : Stretch) : Prop :=
  ∃ pre post, l.2 = pre ++ p.2 ++ post ∧ p.1 = l.1 + String.utf8Len pre

theorem scalarAfter_eq_some {lead : String} {l p : Stretch} (h : scalarAfter lead l = some p) :
    l.2 = lead.toList ++ p.2 ∧ p.1 = l.1 + String.utf8Len lead.toList ∧ isScalar p.2 := by
  obtain ⟨rest, hr, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  obtain ⟨p', hl, hp⟩ := List.dropPrefix?_eq_some_iff.1 hr
  exact ⟨by rw [hl, eq_of_beq hp], rfl, by assumption⟩

theorem scalarAfter_in {lead : String} {l p : Stretch} (h : scalarAfter lead l = some p) :
    In l p := by
  obtain ⟨hl, hp, -⟩ := scalarAfter_eq_some h
  exact ⟨lead.toList, [], by simp [hl], hp⟩

theorem firstWord_in {l p : Stretch} (h : firstWord l = some p) : In l p := by
  unfold firstWord at h
  split at h
  · cases h
  · cases h
    refine ⟨l.2.takeWhile isBlank, (l.2.dropWhile isBlank).dropWhile (!isBlank ·), ?_, rfl⟩
    rw [List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]

theorem firstWord_isSome {l : Stretch} (h : skipped l.2 = false) (hb : startsBlank l = false) :
    (firstWord l).isSome := by
  obtain ⟨o, line⟩ := l
  cases line with
  | nil => simp [skipped] at h
  | cons c cs =>
    have hc : isBlank c = false := by simpa [startsBlank] using hb
    simp [firstWord, hc]

/-- A line with a key is spaces, the key, a colon, and nothing or a value from the list of forms. -/
theorem entryKey?_eq_some {line key : List Char} (h : entryKey? line = some key) :
    key ≠ [] ∧ key.all isKeyChar ∧ ∃ after, line = line.takeWhile (· == ' ') ++ key ++ ':' :: after ∧
      (after = [] ∨ ∃ value, after = ' ' :: value ∧ isValue value) := by
  have hline := List.takeWhile_append_dropWhile (p := (· == ' ')) (l := line)
  have hbody := List.takeWhile_append_dropWhile (p := isKeyChar) (l := line.dropWhile (· == ' '))
  unfold entryKey? at h
  simp only at h
  split at h
  · cases h
  · rename_i hne
    have done : ∀ after, (line.dropWhile (· == ' ')).dropWhile isKeyChar = ':' :: after →
        line = line.takeWhile (· == ' ') ++ (line.dropWhile (· == ' ')).takeWhile isKeyChar ++
          ':' :: after := by
      intro after ha
      rw [← ha, List.append_assoc, hbody, hline]
    split at h
    · rename_i ha
      cases h
      exact ⟨by simpa using hne, List.all_takeWhile, [], done _ ha, .inl rfl⟩
    · rename_i value ha
      split at h
      · rename_i hv
        cases h
        exact ⟨by simpa using hne, List.all_takeWhile, _, done _ ha, .inr ⟨value, rfl, hv⟩⟩
      · cases h
    · cases h

/-- The first line does not go on with the item's key. -/
theorem isContained_head {l : Stretch} {rest : List Stretch} (h : isContained (l :: rest)) :
    fifth? l ≠ some ' ' := by
  intro hf
  simp [isContained, hf, isBlank] at h

/-- Each line has a key, and it is not the item's own `name`: that stands after four spaces. -/
theorem isContained_line {rest : List Stretch} (h : isContained rest) {l : Stretch} (hl : l ∈ rest) :
    ∃ key, entryKey? l.2 = some key ∧ (fifth? l = some ' ' ∨ key ≠ "name".toList) := by
  simp only [isContained, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 l hl
  obtain ⟨key, hk, h⟩ := (Option.any_eq_true _ _).1 h
  refine ⟨key, hk, ?_⟩
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  refine h.imp (fun h => ?_) id
  obtain ⟨c, hc, h⟩ := (Option.any_eq_true _ _).1 h
  rw [hc, eq_of_beq h]

theorem lines_pairwise (s : List Char) :
    (lines s).Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1 :=
  (Mitos.lines_pairwise s).filter _

theorem not_skipped {s : List Char} {l : Stretch} (h : l ∈ lines s) : skipped l.2 = false := by
  simpa using (List.mem_filter.1 h).2

theorem itemsFrom_cons {l : Stretch} {ls rest : List Stretch} {items : List Item}
    (h : itemsFrom (l :: ls) = some (rest, items)) :
    (∃ rest', itemsFrom ls = some (rest', items) ∧ isDeep l = true ∧ rest = l :: rest') ∨
      ∃ i items', itemsFrom ls = some (i.rest, items') ∧ isDeep l = false ∧
        scalarAfter "  - name: " l = some i.key ∧ rest = [] ∧ items = i :: items' := by
  unfold itemsFrom at h
  obtain ⟨⟨rest', items'⟩, hi, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · cases h
    exact .inl ⟨rest', hi, by assumption, rfl⟩
  · rename_i hd
    split at h
    · obtain ⟨key, hk, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact .inr ⟨⟨key, rest'⟩, items', hi, by simpa using hd, hk, rfl, rfl⟩
    · cases h

/-- An item is its `- name:` line and the lines right after it. -/
theorem itemsFrom_lines : ∀ {ls rest : List Stretch} {items : List Item},
    itemsFrom ls = some (rest, items) → (∃ tail, ls = rest ++ tail) ∧
      ∀ i ∈ items, ∃ pre l post, ls = pre ++ l :: (i.rest ++ post) ∧
        scalarAfter "  - name: " l = some i.key
  | [], _, _, h => by cases h; exact ⟨⟨[], rfl⟩, by simp⟩
  | l :: ls, _, _, h => by
    rcases itemsFrom_cons h with ⟨rest', hi, -, rfl⟩ | ⟨i, items', hi, -, hk, rfl, rfl⟩
    · obtain ⟨⟨tail, ht⟩, hm⟩ := itemsFrom_lines hi
      refine ⟨⟨tail, by simp [← ht]⟩, fun j hj => ?_⟩
      obtain ⟨pre, l', post, hl, hk⟩ := hm j hj
      exact ⟨l :: pre, l', post, by simp [← hl], hk⟩
    · obtain ⟨⟨tail, ht⟩, hm⟩ := itemsFrom_lines hi
      refine ⟨⟨_, rfl⟩, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨[], l, tail, by simp [← ht], hk⟩
      · obtain ⟨pre, l', post, hl, hk⟩ := hm j hj
        exact ⟨l :: pre, l', post, by simp [← hl], hk⟩

/-- No item is dropped: each line that is not inside an item starts one. -/
theorem itemsFrom_length : ∀ {ls rest : List Stretch} {items : List Item},
    itemsFrom ls = some (rest, items) → items.length = (ls.filter (!isDeep ·)).length
  | [], _, _, h => by cases h; rfl
  | l :: ls, _, _, h => by
    rcases itemsFrom_cons h with ⟨rest', hi, hd, rfl⟩ | ⟨i, items', hi, hd, -, rfl, rfl⟩
    · rw [itemsFrom_length hi]; simp [hd]
    · rw [List.length_cons, itemsFrom_length hi]; simp [hd]

/-- The entries take their sites from lines of `ls`, each from a line of its own, in order. -/
def Sited (ls : List Stretch) (es : List Entry) : Prop :=
  ∃ ms, ms.Sublist ls ∧ List.Forall₂ (fun l e => In l e.site) ms es

theorem Item.site_in {e w : Stretch} {i : Item} {l : Stretch}
    (hk : scalarAfter "  - name: " l = some i.key) :
    ∃ m, [m].Sublist (l :: i.rest) ∧ In m (i.entry e w).site := by
  obtain ⟨key, rest⟩ := i
  have hl : ∀ {ms : List Stretch}, ∃ m, [m].Sublist (l :: ms) ∧ In m key :=
    ⟨l, by simp, scalarAfter_in hk⟩
  unfold Item.entry
  cases rest with
  | nil => exact hl
  | cons m more =>
    simp only
    split
    · exact hl
    · rcases hf : firstWord m with _ | p
      · exact hl
      · exact ⟨m, by simp, firstWord_in hf⟩

theorem itemsFrom_sited {e w : Stretch} : ∀ {ls rest : List Stretch} {items : List Item},
    itemsFrom ls = some (rest, items) →
      ∃ tail, ls = rest ++ tail ∧ Sited tail (items.map (Item.entry e w))
  | [], _, _, h => by cases h; exact ⟨[], rfl, [], .slnil, .nil⟩
  | l :: ls, _, _, h => by
    rcases itemsFrom_cons h with ⟨rest', hi, -, rfl⟩ | ⟨i, items', hi, -, hk, rfl, rfl⟩
    · obtain ⟨tail, ht, hs⟩ := itemsFrom_sited hi
      exact ⟨tail, by simp [← ht], hs⟩
    · obtain ⟨tail, ht, ms, hms, hs⟩ := itemsFrom_sited hi
      obtain ⟨m, hm, hin⟩ := Item.site_in (e := e) (w := w) hk
      exact ⟨l :: ls, rfl, m :: ms, by rw [ht]; exact hm.append hms, .cons hin hs⟩

theorem env?_eq_some {e w : Stretch} {body : List Stretch} {es : List Entry}
    (h : env? e w body = some es) :
    ∃ l ls items, body = l :: ls ∧ l.2 = "env:".toList ∧ itemsFrom ls = some ([], items) ∧
      items ≠ [] ∧ es = items.map (Item.entry e w) := by
  unfold env? at h
  split at h
  · rename_i l ls
    split at h
    · rename_i hl
      split at h
      · rename_i i items hi
        cases h
        exact ⟨l, ls, i :: items, rfl, hl, hi, by simp, rfl⟩
      · cases h
    · cases h
  · cases h

theorem program?_eq_some {e w : Stretch} {body : List Stretch} {es : List Entry}
    (h : program? e w body = some es) :
    ∃ l p, body = [l] ∧ scalarAfter "program: " l = some p ∧ es = [.workload e w p] := by
  unfold program? at h
  split at h
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, p, rfl, hp, rfl⟩
  · cases h

theorem rest?_eq_some {e w : Stretch} {body : List Stretch} {es : List Entry}
    (h : rest? e w body = some es) :
    es = (body.filter (!startsBlank ·)).filterMap fun l => (firstWord l).map (.entryGap e w) := by
  unfold rest? at h
  split at h <;> cases h
  rfl

/-- The three ways to read a file whose first two lines are read. -/
theorem form?_eq_some {ls : List Stretch} {es : List Entry} (h : form? ls = some es) :
    ∃ l₁ l₂ l₃ body e w, ls = l₁ :: l₂ :: l₃ :: body ∧ scalarAfter "environment: " l₁ = some e ∧
      scalarAfter "workload: " l₂ = some w ∧ startsBlank l₃ = false ∧
      (program? e w (l₃ :: body) = some es ∨ env? e w (l₃ :: body) = some es ∨
        rest? e w (l₃ :: body) = some es) := by
  unfold form? at h
  split at h
  · rename_i l₁ l₂ l₃ body
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    · rename_i hb
      refine ⟨l₁, l₂, l₃, body, e, w, rfl, he, hw, by simpa using hb, ?_⟩
      simpa only [Option.or_eq_some_iff, ← or_and_left, and_or_left] using by
        rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
        · exact .inl h
        · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
          · exact .inr (.inl h)
          · exact .inr (.inr h)
  · cases h

theorem sited_filterMap {f : Stretch → Option Entry} (hf : ∀ l e, f l = some e → In l e.site) :
    ∀ ls, Sited ls (ls.filterMap f)
  | [] => ⟨[], .slnil, .nil⟩
  | l :: ls => by
    obtain ⟨ms, hms, hs⟩ := sited_filterMap hf ls
    rcases h : f l with _ | e
    · exact ⟨ms, hms.cons l, by simpa [h] using hs⟩
    · refine ⟨l :: ms, hms.cons_cons l, ?_⟩
      rw [List.filterMap_cons_some h]
      exact .cons (hf l e h) hs

theorem Sited.mono {ls ls' : List Stretch} {es : List Entry} (h : Sited ls es)
    (hs : ls.Sublist ls') : Sited ls' es := by
  obtain ⟨ms, hms, h⟩ := h
  exact ⟨ms, hms.trans hs, h⟩

theorem form?_sited {ls : List Stretch} {es : List Entry} (h : form? ls = some es) :
    Sited ls es := by
  obtain ⟨l₁, l₂, l₃, body, e, w, rfl, -, -, -, h | h | h⟩ := form?_eq_some h
  · obtain ⟨l, p, hb, hp, rfl⟩ := program?_eq_some h
    cases hb
    exact ⟨[l₃], by simp, .cons (scalarAfter_in hp) .nil⟩
  · obtain ⟨l, ls, items, hb, -, hi, -, rfl⟩ := env?_eq_some h
    cases hb
    obtain ⟨tail, ht, hs⟩ := itemsFrom_sited (e := e) (w := w) hi
    cases ht
    exact hs.mono (((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).trans
      (List.sublist_cons_self _ _))
  · rw [rest?_eq_some h]
    refine (sited_filterMap (fun l x hx => ?_) _).mono
      (List.filter_sublist.trans ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)))
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact firstWord_in hp

theorem sites_pairwise {ls : List Stretch}
    (hl : ls.Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1) {es : List Entry}
    (h : Sited ls es) : es.Pairwise fun a b => a.site.1 < b.site.1 := by
  obtain ⟨ms, hms, h⟩ := h
  replace hl := hl.sublist hms
  clear hms
  have found : ∀ {ms es}, List.Forall₂ (fun l e => In l (Entry.site e)) ms es →
      ∀ e ∈ es, ∃ m ∈ ms, In m e.site := by
    intro ms es h
    induction h with
    | nil => simp
    | cons hin _ ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, .head _, hin⟩
      · obtain ⟨m, hm, h⟩ := ih e he
        exact ⟨m, .tail _ hm, h⟩
  induction h with
  | nil => exact .nil
  | @cons l e ms es hin hs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hl
    refine .cons (fun e' he' => ?_) (ih htail)
    obtain ⟨m, hm, pre', post', -, hs'⟩ := found hs e' he'
    obtain ⟨pre, post, hl, hp⟩ := hin
    have := hhead m hm
    rw [hl, String.utf8Len_append, String.utf8Len_append] at this
    omega

/-- The entries of a file come in the order of their sites, each once. -/
theorem read_pairwise (s : List Char) : (read s).Pairwise fun a b => a.site.1 < b.site.1 := by
  unfold read
  split
  · rename_i es h
    split at h
    · exact sites_pairwise (lines_pairwise s) (form?_sited h)
    · cases h
  · cases fileGap? s <;> simp

/-- A site starts one entry. -/
theorem read_unique {s : List Char} {a b : Entry} (ha : a ∈ read s) (hb : b ∈ read s)
    (h : a.site.1 = b.site.1) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.1 (read_pairwise s)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (Nat.ne_of_lt (hp i j hi hj hij))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (hp j i hj hi hij))

/-! ## What an entry says about the file -/

theorem read_eq {s : List Char} {e : Entry} (h : e ∈ read s) :
    (∃ es, form? (lines s) = some es ∧ e ∈ es) ∨ fileGap? s = some e := by
  unfold read at h
  split at h
  · rename_i es hf
    split at hf
    · exact .inl ⟨es, hf, h⟩
    · cases hf
  · exact .inr (by simpa using h)

theorem fileGap?_eq_some {s : List Char} {x : Entry} (h : fileGap? s = some x) :
    ∃ o, findWord "environment".toList none 0 s = some o ∧ x = .fileGap (o, "environment".toList) := by
  unfold fileGap? at h
  split at h
  · obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h
    exact ⟨o, ho, h.symm⟩
  · cases h

theorem mem_rest? {e w : Stretch} {body : List Stretch} {es : List Entry} {x : Entry}
    (h : rest? e w body = some es) (hx : x ∈ es) :
    ∃ l ∈ body, ∃ a, firstWord l = some a ∧ x = .entryGap e w a := by
  rw [rest?_eq_some h] at hx
  obtain ⟨l, hl, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨a, ha, hx⟩ := Option.map_eq_some_iff.1 hx
  exact ⟨l, (List.mem_filter.1 hl).1, a, ha, hx.symm⟩

theorem Item.entry_eq (e w : Stretch) (i : Item) :
    (∃ l v, i.rest = [l] ∧ scalarAfter "    service: " l = some v ∧
      i.entry e w = .binding e w i.key v) ∨
      ∃ a, i.entry e w = .itemGap e w i.key a ∧
        (a = i.key ∨ ∃ l ∈ i.rest, firstWord l = some a) := by
  obtain ⟨key, rest⟩ := i
  cases rest with
  | nil => exact .inr ⟨key, rfl, .inl rfl⟩
  | cons l more =>
    unfold Item.entry
    simp only
    split
    · rename_i v hv
      exact .inl ⟨l, v, rfl, hv, rfl⟩
    · refine .inr ⟨_, rfl, ?_⟩
      rcases hf : firstWord l with _ | a
      · exact .inl rfl
      · exact .inr ⟨l, .head _, hf⟩

/-- A program is the third and last line of a file whose first two lines are its environment and its
workload. -/
theorem workload_lines {s : List Char} {e w p : Stretch} (h : .workload e w p ∈ read s) :
    ∃ l₁ l₂ l₃, lines s = [l₁, l₂, l₃] ∧ scalarAfter "environment: " l₁ = some e ∧
      scalarAfter "workload: " l₂ = some w ∧ scalarAfter "program: " l₃ = some p := by
  rcases read_eq h with ⟨es, hf, hx⟩ | hx
  · obtain ⟨l₁, l₂, l₃, body, e', w', hl, he, hw, -, hb | hb | hb⟩ := form?_eq_some hf
    · obtain ⟨l, p', hbody, hp, rfl⟩ := program?_eq_some hb
      cases hbody
      cases List.mem_singleton.1 hx
      exact ⟨l₁, l₂, l₃, hl, he, hw, hp⟩
    · obtain ⟨_, _, items, _, _, _, _, rfl⟩ := env?_eq_some hb
      obtain ⟨i, _, hi⟩ := List.mem_map.1 hx
      rcases i.entry_eq e' w' with ⟨_, _, _, _, h'⟩ | ⟨_, h', _⟩ <;> cases h'.symm.trans hi
    · obtain ⟨_, _, _, _, h'⟩ := mem_rest? hb hx
      cases h'
  · obtain ⟨_, _, h'⟩ := fileGap?_eq_some hx
    cases h'

/-- A key and its service stand on two lines, one right after the other, below the file's own
environment and workload. So no binding mixes two items. -/
theorem binding_lines {s : List Char} {e w k v : Stretch} (h : .binding e w k v ∈ read s) :
    ∃ l₁ l₂ pre l l' post, lines s = l₁ :: l₂ :: (pre ++ l :: l' :: post) ∧
      scalarAfter "environment: " l₁ = some e ∧ scalarAfter "workload: " l₂ = some w ∧
      scalarAfter "  - name: " l = some k ∧ scalarAfter "    service: " l' = some v := by
  rcases read_eq h with ⟨es, hf, hx⟩ | hx
  · obtain ⟨l₁, l₂, l₃, body, e', w', hl, he, hw, -, hb | hb | hb⟩ := form?_eq_some hf
    · obtain ⟨_, _, _, _, rfl⟩ := program?_eq_some hb
      cases List.mem_singleton.1 hx
    · obtain ⟨m, ms, items, hbody, _, hitems, _, rfl⟩ := env?_eq_some hb
      cases hbody
      obtain ⟨i, hi, hie⟩ := List.mem_map.1 hx
      obtain ⟨pre, l, post, hls, hk⟩ := (itemsFrom_lines hitems).2 i hi
      rcases i.entry_eq e' w' with ⟨l', v', hrest, hv, h'⟩ | ⟨_, h', _⟩
      · cases h'.symm.trans hie
        exact ⟨l₁, l₂, l₃ :: pre, l, l', post, by simp [hl, hls, hrest], he, hw, hk, hv⟩
      · cases h'.symm.trans hie
    · obtain ⟨_, _, _, _, h'⟩ := mem_rest? hb hx
      cases h'
  · obtain ⟨_, _, h'⟩ := fileGap?_eq_some hx
    cases h'

/-- A file that holds both words says something. -/
theorem read_ne_nil {s : List Char} (he : Word "environment".toList s)
    (hw : Word "workload".toList s) : read s ≠ [] := by
  unfold read
  split
  · rename_i es h
    split at h
    · obtain ⟨l₁, l₂, l₃, body, e, w, hl, -, -, hb, h | h | h⟩ := form?_eq_some h
      · obtain ⟨-, -, -, -, rfl⟩ := program?_eq_some h
        simp
      · obtain ⟨-, -, items, -, -, -, hn, rfl⟩ := env?_eq_some h
        simpa using hn
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1
          (firstWord_isSome (not_skipped (hl ▸ by simp : l₃ ∈ lines s)) hb)
        rw [rest?_eq_some h]
        simp [hb, hp]
    · cases h
  · have hw := (holdsWord_iff (w := "workload") (by decide)).2 hw
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ((holdsWord_iff (w := "environment") (by decide)).2 he)
    rw [fileGap?, ite_eq_left hw, ho]
    simp

/-! ## The model's fields read in the file -/

/-- The stretch stands in the file at its offset. -/
def Reads (s : List Char) (p : Stretch) : Prop :=
  ∃ pre post, s = pre ++ p.2 ++ post ∧ String.utf8Len pre = p.1

theorem In.reads {s : List Char} {l p : Stretch} (h : In l p) (hl : l ∈ lines s) : Reads s p := by
  obtain ⟨pre, post, hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines (List.mem_filter.1 hl).1)
  obtain ⟨pre', post', hp, hstart⟩ := h
  refine ⟨pre ++ pre', post' ++ post, ?_, ?_⟩
  · rw [hs, hp]; simp
  · rw [String.utf8Len_append, hstart, ho]

theorem read_reads {s : List Char} {e : Entry} (h : e ∈ read s) : ∀ p ∈ e.stretches, Reads s p := by
  intro p hp
  rcases read_eq h with ⟨es, hf, hx⟩ | hx
  · suffices ∃ l ∈ lines s, In l p from this.elim fun l hl => hl.2.reads hl.1
    obtain ⟨l₁, l₂, l₃, body, e', w', hl, he, hw, -, hb⟩ := form?_eq_some hf
    have he' : ∃ l ∈ lines s, In l e' := ⟨l₁, by simp [hl], scalarAfter_in he⟩
    have hw' : ∃ l ∈ lines s, In l w' := ⟨l₂, by simp [hl], scalarAfter_in hw⟩
    have hbody : ∀ l ∈ l₃ :: body, l ∈ lines s := fun l hm => by
      rw [hl]; exact .tail _ (.tail _ hm)
    rcases hb with hb | hb | hb
    · obtain ⟨l, p', hbody', hp', rfl⟩ := program?_eq_some hb
      cases List.mem_singleton.1 hx
      simp only [Entry.stretches, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact he'
      · exact hw'
      · exact ⟨l, hbody l (by simp [hbody']), scalarAfter_in hp'⟩
    · obtain ⟨m, ms, items, hbody', _, hitems, _, rfl⟩ := env?_eq_some hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨pre, l, post, hls, hk⟩ := (itemsFrom_lines hitems).2 i hi
      have hitem : ∀ m ∈ l :: i.rest, m ∈ lines s := fun m' hm => hbody m' <| by
        rw [hbody', hls]
        rcases List.mem_cons.1 hm with rfl | hm <;> simp_all
      have hkey : ∃ l ∈ lines s, In l i.key := ⟨l, hitem l (.head _), scalarAfter_in hk⟩
      rcases i.entry_eq e' w' with ⟨l', v, hrest, hv, h'⟩ | ⟨a, h', ha⟩
      · rw [h'] at hp
        simp only [Entry.stretches, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact he'
        · exact hw'
        · exact hkey
        · exact ⟨l', hitem l' (by simp [hrest]), scalarAfter_in hv⟩
      · rw [h'] at hp
        simp only [Entry.stretches, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact he'
        · exact hw'
        · exact hkey
        · rcases ha with rfl | ⟨l', hl', ha⟩
          · exact hkey
          · exact ⟨l', hitem l' (.tail _ hl'), firstWord_in ha⟩
    · obtain ⟨l, hlb, a, ha, rfl⟩ := mem_rest? hb hx
      simp only [Entry.stretches, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact he'
      · exact hw'
      · exact ⟨l, hbody l hlb, firstWord_in ha⟩
  · obtain ⟨o, ho, rfl⟩ := fileGap?_eq_some hx
    cases List.mem_singleton.1 hp
    obtain ⟨pre, post, hs, hn, _, _⟩ := findWord_eq_some ho
    exact ⟨pre, post, hs, by simpa using hn.symm⟩

theorem observation_fields (e : Entry) :
    ∀ f ∈ e.observation.fields, ∃ name, ∃ p ∈ e.stretches, f = field name p := by
  intro f hf
  cases e <;>
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, by simp only [Entry.stretches, List.mem_cons, true_or, or_true], rfl⟩

/-- Every field reads its text in the file. -/
theorem read_fields {s : String} {e : Entry} (h : e ∈ read s.toList) :
    Mitos.FieldsRead s e.observation := by
  intro f hf
  obtain ⟨name, p, hp, rfl⟩ := observation_fields e f hf
  obtain ⟨pre, post, hs, ho⟩ := read_reads h p hp
  exact Mitos.Span.text_eq_some.2 ⟨pre, post, by simpa [field] using hs, ho, by simp [field]⟩

theorem holds_iff {s : String} {o : Mitos.Observation} :
    model.Holds s o ↔ o ∈ (read s.toList).map Entry.observation := by
  simp only [model, List.mem_map, eq_comm]

theorem form?_shares {ls : List Stretch} {es : List Entry} (h : form? ls = some es) :
    ∃ e w, ∀ x ∈ es, x.observation.field? "environment" = some (field "environment" e) ∧
      x.observation.field? "workload" = some (field "workload" w) := by
  obtain ⟨_, _, _, _, e, w, _, _, _, _, hb⟩ := form?_eq_some h
  refine ⟨e, w, fun x hx => ?_⟩
  rcases hb with hb | hb | hb
  · obtain ⟨_, _, _, _, rfl⟩ := program?_eq_some hb
    cases List.mem_singleton.1 hx
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := env?_eq_some hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    rcases i.entry_eq e w with ⟨_, _, _, _, h'⟩ | ⟨_, h', _⟩ <;> rw [h'] <;> exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, rfl⟩ := mem_rest? hb hx
    exact ⟨rfl, rfl⟩

/-- All entries of a file share its environment and its workload. -/
theorem read_shares {s : List Char} {a b : Entry} (ha : a ∈ read s) (hb : b ∈ read s) :
    a.observation.field? "environment" = b.observation.field? "environment" ∧
      a.observation.field? "workload" = b.observation.field? "workload" := by
  unfold read at ha hb
  split at ha
  · rename_i es h
    split at h
    · rename_i hc
      obtain ⟨e, w, hs⟩ := form?_shares h
      rw [ite_eq_left hc, h] at hb
      exact ⟨(hs a ha).1.trans (hs b hb).1.symm, (hs a ha).2.trans (hs b hb).2.symm⟩
    · cases h
  · rename_i h
    simp only [h] at hb
    rw [Option.mem_toList] at ha hb
    cases ha.symm.trans hb
    exact ⟨rfl, rfl⟩

/-- A golden file is exact when its observations are those of `es`, the entries it reads as. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation) (h : read g.file.toList = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [holds_iff, hf, h]

end Models.DeployBinding
