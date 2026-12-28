import L4YAML.Parser.Composition
import Lean.Data.Json

/-! `lean --run deploybinding.lean <file>...` prints one JSON line for each deployment file, in order:
`{"observations":[{"type":...,"fields":[[name,text],...]},...]}` or `{"refused":"..."}`. README.md, "The
truth of each oracle", is the contract.

The file is read twice: from its lines (`form`) and from the nodes of L4YAML (`seen`). A supported form
is an answer only when both readings agree. -/

open L4YAML

namespace DeployBinding

/-! ## Words -/

def wordChar (c : Char) : Bool := c.isAlphanum || c = '_' || c = '-'

/-- The byte offset of the first `w` in `cs` that stands alone as a word. `before` is the character
before `cs`, and `n` its offset. -/
def findWord (w : List Char) (before : Option Char) (n : Nat) : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if !before.any wordChar && w.isPrefixOf (c :: cs) && !((c :: cs).drop w.length).head?.any wordChar then some n
    else findWord w (some c) (n + c.utf8Size) cs

/-- `cs` is `pre`, `w` and `post`, with no word character next to `w`. -/
def WordAt (w : List Char) (before : Option Char) (cs pre post : List Char) : Prop :=
  cs = pre ++ w ++ post ∧ (pre.getLast?.or before).any wordChar = false ∧ post.head?.any wordChar = false

theorem last_cons (c : Char) (pre : List Char) (b : Option Char) :
    ((c :: pre).getLast?.or b) = pre.getLast?.or (some c) := by
  cases pre <;> simp [List.getLast?_cons]

/-- An answer of `findWord` is the offset of a word. -/
theorem findWord_sound : ∀ {cs before n m}, findWord w before n cs = some m →
    ∃ pre post, WordAt w before cs pre post ∧ m = n + (pre.map Char.utf8Size).sum
  | [], _, _, _, h => by cases h
  | c :: cs, before, n, m, h => by
    simp only [findWord] at h
    split at h
    next hc =>
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isPrefixOf_iff_prefix] at hc
      obtain ⟨⟨hb, post, hp⟩, ha⟩ := hc
      refine ⟨[], post, ⟨by simp [hp], by simpa using hb, ?_⟩, by simp⟩
      simpa [← hp] using ha
    next =>
      obtain ⟨pre, post, ⟨hs, hb, ha⟩, hm⟩ := findWord_sound h
      exact ⟨c :: pre, post, ⟨by simp [hs], by rw [last_cons]; exact hb, ha⟩, by simp [hm]; omega⟩

/-- No answer means that the word is nowhere. -/
theorem findWord_none (hw : w ≠ []) : ∀ {cs before n}, findWord w before n cs = none →
    ∀ pre post, ¬ WordAt w before cs pre post
  | [], _, _, _, pre, post, ⟨hs, _, _⟩ => by simp at hs; exact hw hs.2.1
  | c :: cs, before, n, h, pre, post, ⟨hs, hb, ha⟩ => by
    simp only [findWord] at h
    split at h
    · cases h
    next hc =>
      cases pre with
      | nil =>
        apply hc
        simp only [List.nil_append] at hs
        rw [hs]
        simp_all
      | cons d pre =>
        simp only [List.cons_append, List.cons.injEq] at hs
        obtain ⟨rfl, hs⟩ := hs
        exact findWord_none hw h pre post ⟨hs, by rw [← last_cons]; exact hb, ha⟩

/-! ## Lines -/

/-- A text of the file and the byte offset at which it starts. -/
structure Text where
  start : Nat
  text : String

structure Line where
  start : Nat
  chars : List Char

def blank (c : Char) : Bool := c = ' ' || c = '\t'

def startsBlank (l : Line) : Bool := l.chars.head?.any blank

def skipped (l : Line) : Bool :=
  (l.chars.dropWhile (· = ' ')).head?.all (· = '#')

def linesFrom (n : Nat) : List String → List Line
  | [] => []
  | s :: rest => ⟨n, s.toList⟩ :: linesFrom (n + s.utf8ByteSize + 1) rest

/-- The lines that count. Only LF ends a line. -/
def lines (src : String) : List Line := (linesFrom 0 (src.splitOn "\n")).filter (!skipped ·)

def cleanChar (c : Char) : Bool :=
  let n := c.toNat
  !(n ≤ 0x08 || (0x0b ≤ n && n ≤ 0x1f) || (0x7f ≤ n && n ≤ 0x9f) || n = 0x2028 || n = 0x2029 || n = 0xfeff ||
    n = 0xfffe || n = 0xffff)

def clean (src : String) : Bool := src.toList.all cleanChar && (src.splitOn "{{").length = 1

def isScalar (s : String) : Bool :=
  s.toList.head?.any Char.isAlpha && s.toList.all (fun c => c.isAlphanum || "-._/~+".contains c) &&
    s.toLower ∉ ["y", "n", "yes", "no", "on", "off", "true", "false", "null"]

/-- The scalar of a line that is exactly `pre` and a scalar. -/
def scalarAfter (pre : String) (l : Line) : Option Text :=
  let t : Text := ⟨l.start + pre.utf8ByteSize, String.ofList (l.chars.drop pre.length)⟩
  if pre.toList.isPrefixOf l.chars && isScalar t.text then some t else none

def firstWord (l : Line) : Text :=
  ⟨l.start + (l.chars.takeWhile blank).length, String.ofList ((l.chars.dropWhile blank).takeWhile (!blank ·))⟩

def holds (w : String) (l : Line) : Bool := (findWord w.toList none l.start l.chars).isSome

/-! ## The form that the lines spell -/

inductive Rest
  | service (value : Text)
  | gap (at_ : Text) (more : Bool)

structure Item where
  key : Text
  rest : Rest

inductive Body
  | program (value : Text)
  | items (items : List Item)

structure Head where
  environment : Text
  workload : Text
  body : List Line

def head : List Line → Option Head
  | e :: w :: b :: rest =>
    if startsBlank b then none
    else do return ⟨← scalarAfter "environment: " e, ← scalarAfter "workload: " w, b :: rest⟩
  | _ => none

def inItem (l : Line) : Bool := "    ".toList.isPrefixOf l.chars

/-- `l` lies deeper than the keys of its item. -/
def deeper (l : Line) : Bool := (l.chars.drop 4).head?.any blank

def safe (cs : List Char) : Bool := cs.all fun c => c.isAlphanum || " -._/~+:@%=,#$()".contains c

def safeValue : List Char → Bool
  | q :: cs => if q = '"' || q = '\'' then cs.getLast? = some q && safe cs.dropLast else safe (q :: cs)
  | [] => true

/-- The key of a line of spaces, a plain key, a colon, and nothing or a space and a safe value. -/
def plainKey (l : Line) : Option String :=
  let key := (l.chars.dropWhile (· = ' ')).span fun c => c.isAlphanum || "._/-".contains c
  let value := match key.2 with
    | [':'] => true
    | ':' :: ' ' :: value => safeValue value
    | _ => false
  if !key.1.isEmpty && value then some (String.ofList key.1) else none

def item (key : Text) (more : List Line) : Option Item :=
  if more.head?.any deeper || more.any (fun l => (plainKey l).isNone || (!deeper l && plainKey l = some "name")) then none
  else match more with
    | [] => some ⟨key, .gap key false⟩
    | l :: rest => match rest, scalarAfter "    service: " l with
      | [], some value => some ⟨key, .service value⟩
      | _, _ => some ⟨key, .gap (firstWord l) true⟩

/-- Each item with its lines, when every line belongs to one. -/
def split : List Line → Option (List (Line × List Line))
  | [] => some []
  | l :: rest =>
    if inItem l then none
    else (split (rest.dropWhile inItem)).map ((l, rest.takeWhile inItem) :: ·)
termination_by ls => ls.length
decreasing_by
  have := (List.dropWhile_sublist (p := inItem) (l := rest)).length_le
  simp; omega

/-- `split` loses no line and keeps the order. -/
theorem split_lines : ∀ {ls gs}, split ls = some gs → gs.flatMap (fun g => g.1 :: g.2) = ls
  | [], gs, h => by simp only [split, Option.some.injEq] at h; subst h; rfl
  | l :: rest, gs, h => by
    rw [split] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨gs', h', rfl⟩ := h
      simp [split_lines h', List.takeWhile_append_dropWhile]
termination_by ls => ls.length
decreasing_by
  have := (List.dropWhile_sublist (p := inItem) (l := rest)).length_le
  simp; omega

def form (body : List Line) : Option Body := do
  let l :: rest := body | none
  if rest.isEmpty then return .program (← scalarAfter "program: " l)
  guard (l.chars = "env:".toList)
  return .items (← (← split rest).mapM fun g => do item (← scalarAfter "  - name: " g.1) g.2)

/-! ## The form that the nodes hold -/

inductive Seen
  | program (environment workload value : String)
  /-- Each item is its first value and its other pairs. -/
  | items (environment workload : String) (items : List (String × List (YamlValue × YamlValue)))

def plain : YamlValue → Option String
  | .scalar { content, style := .plain, tag := none, .. } => some content
  | _ => none

def seenItem : YamlValue → Option (String × List (YamlValue × YamlValue))
  | .mapping .block pairs none _ => do
    let (k, v) :: rest := pairs.toList | none
    guard (plain k = some "name")
    return (← plain v, rest)
  | _ => none

def seen : YamlValue → Option Seen
  | .mapping .block pairs none _ => do
    let [(e, ev), (w, wv), (b, bv)] := pairs.toList | none
    guard (plain e = some "environment" ∧ plain w = some "workload")
    match plain b, bv with
    | some "program", v => return .program (← plain ev) (← plain wv) (← plain v)
    | some "env", .sequence .block items none _ => return .items (← plain ev) (← plain wv) (← items.toList.mapM seenItem)
    | _, _ => none
  | _ => none

def service : List (YamlValue × YamlValue) → Option String
  | [(k, v)] => if plain k = some "service" then plain v else none
  | _ => none

def named : YamlValue → Bool
  | .scalar s => s.content = "name"
  | _ => false

def agreesItem (i : Item) (s : String × List (YamlValue × YamlValue)) : Bool :=
  i.key.text = s.1 && match i.rest with
    | .service value => service s.2 = some value.text
    | .gap _ more => s.2.isEmpty = !more && !s.2.any (named ·.1)

/-- The nodes hold what the lines spell. A gap item is only checked to have its key once, and other pairs
exactly when it has other lines. -/
def agrees (h : Head) : Body → Seen → Bool
  | .program v, .program e w v' => h.environment.text = e && h.workload.text = w && v.text = v'
  | .items is, .items e w ss => h.environment.text = e && h.workload.text = w &&
      is.length = ss.length && (is.zip ss).all fun (i, s) => agreesItem i s
  | _, _ => false

/-- The lines that spell nodes of a supported form, when the contract allows their texts. -/
def canonical : Seen → Option (List String)
  | .program e w v => do
    guard ([e, w, v].all isScalar)
    return [s!"environment: {e}", s!"workload: {w}", s!"program: {v}"]
  | .items e w ss => do
    guard (!ss.isEmpty && [e, w].all isScalar)
    let ls ← ss.mapM fun (key, rest) => do
      let value ← service rest
      guard (isScalar key && isScalar value)
      return [s!"  - name: {key}", s!"    service: {value}"]
    return [s!"environment: {e}", s!"workload: {w}", "env:"] ++ ls.flatten

/-! ## The answer -/

structure Observation where
  type : String
  fields : List (String × Text)

def owner (h : Head) : List (String × Text) := [("environment", h.environment), ("workload", h.workload)]

def ofBody (h : Head) : Body → List Observation
  | .program v => [⟨"deploy.workload", owner h ++ [("program", v)]⟩]
  | .items is => is.map fun i => match i.rest with
    | .service v => ⟨"deploy.binding", owner h ++ [("key", i.key), ("service", v)]⟩
    | .gap a _ => ⟨"deploy.binding-gap", owner h ++ [("key", i.key), ("at", a)]⟩

def entryGaps (h : Head) : List Observation :=
  (h.body.filter (!startsBlank ·)).map fun l => ⟨"deploy.binding-gap", owner h ++ [("at", firstWord l)]⟩

def fileGap (src : String) : List Observation :=
  match findWord "environment".toList none 0 src.toList, findWord "workload".toList none 0 src.toList with
  | some n, some _ => [⟨"deploy.binding-gap", [("at", ⟨n, "environment"⟩)]⟩]
  | _, _ => []

/-- An observation of rules 1 and 2 has one of three lists of fields. -/
theorem fields_ofBody (hw : o ∈ ofBody h b) : o.fields.map (·.1) ∈
    [["environment", "workload", "program"], ["environment", "workload", "key", "service"],
      ["environment", "workload", "key", "at"]] := by
  cases b with
  | program v => simp_all [ofBody, owner]
  | items is =>
    simp only [ofBody, List.mem_map] at hw
    obtain ⟨i, _, rfl⟩ := hw
    split <;> simp [owner]

/-- One observation for each item, in order. -/
theorem length_ofBody_items : (ofBody h (.items is)).length = is.length := by simp [ofBody]

/-- The head has at least one body line in column 0, so rule 3 always reports something. -/
theorem entryGaps_ne_nil (hh : head ls = some h) : entryGaps h ≠ [] := by
  unfold head at hh
  split at hh
  next =>
    split at hh
    · cases hh
    next hb =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
      obtain ⟨_, _, _, _, rfl⟩ := hh
      simp [entryGaps, hb]
  · cases hh

def answer (src : String) : Except String (List Observation) := do
  let h := if clean src then head (lines src) else none
  let some h := h | return fileGap src
  let nodes := do
    let docs ← (TokenParser.parseYaml src).mapError fun e => s!"L4YAML refuses it: {e}"
    let #[doc] := docs | throw s!"expected a single document, found {docs.size}"
    let some s := seen doc.value | throw "its nodes have another form than its lines"
    return s
  match form h.body with
  | some b =>
    unless agrees h b (← nodes) do throw "its nodes hold other texts than its lines"
    return ofBody h b
  | none =>
    if let some ls := nodes.toOption.bind canonical then
      if ls.map String.toList = (lines src).map (·.chars) then throw "its nodes have a supported form and its lines do not"
    if h.body.any fun l => holds "environment" l || holds "workload" l then return fileGap src
    return entryGaps h

def anchored (bytes : ByteArray) (t : Text) : Bool :=
  (bytes.extract t.start (t.start + t.text.utf8ByteSize)).data = t.text.toUTF8.data

def read (bytes : ByteArray) : Except String (List Observation) := do
  let some src := String.fromUTF8? bytes | throw "the file is not UTF-8"
  let os ← answer src
  for o in os do
    for (name, t) in o.fields do
      unless anchored bytes t do throw s!"the {name} '{t.text}' is not at byte {t.start}"
  return os

def json (o : Observation) : Lean.Json := Lean.Json.mkObj
  [("type", o.type), ("fields", Lean.toJson (o.fields.map fun (name, t) => [name, t.text]))]

end DeployBinding

def main (files : List String) : IO Unit := do
  for file in files do
    let line := match DeployBinding.read (← IO.FS.readBinFile file) with
      | .ok os => Lean.Json.mkObj [("observations", Lean.toJson (os.map DeployBinding.json))]
      | .error why => Lean.Json.mkObj [("refused", why)]
    IO.println line.compress
