module

public import MitosProtocol.Identifier
public import Lean.Data.Json
public import MitosGate.Base.Text
public import MitosGate.Util

@[expose] public section

/-!
`mitos-gate accept --all <mode> [<plugin>]`, run from the repository root: which plugins of
`examples/acme` the gate judges, and the loop that judges them. It replaces
`.github/scripts/accept-plugins.sh` step for step, and `Suite.AcceptAll` holds that script's test.

1. `discover`: `examples/acme/accepted/` is a directory, not a link, that holds only records,
   regular files `<P>.json` with `P` an identifier (`isIdent`), and at least one; `Plugins/` holds
   only regular files `<P>.lean` directly in it, and their names are the records' names
   (`discover_eq_ok`), in byte order (`names_sorted`).
2. `select`: every record, in name order, is one JSON document, an object whose `plugin` is `P` and
   whose `model` is `Models.<P>.model` (`checkRecord_eq_ok`, the naming rule). Every record is
   checked, then the plugin named on the command line is picked, or all (`select_eq_ok`).
3. `run`: for each picked plugin in order, `lake exe mitos-gate accept --workspace examples/acme
   --plugin <P> --model Models.<P>.model --paranoid`, with `--record` or `--lint-only` by the mode
   (`childArgs`), under `LC_ALL=C`; the first exit code that is not 0 is the result. After
   `--record`, `git diff --exit-code` and an empty `git status --porcelain --untracked-files=all` on
   `accepted/` show that each committed record is what the gate wrote.

`--list` prints the picked plugins as one JSON array and runs nothing.

The script read each record with three jq calls, and CI's `ubuntu-24.04` runner has jq 1.7.1.
`parseDocs` reads a record as jq does, with Lean's JSON parser behind `scan`, which refuses what jq
refuses and that parser takes: a nesting deeper than jq's parse stack, a high surrogate escape that
no low one follows, and characters that jq reads as one literal and that parser as two. A record
that jq takes and this reader refuses is reported where the script went on: one that is not UTF-8,
starts with a byte order mark, holds a NUL byte (jq 1.7.1 stops reading there), repeats a key, or
spells a number outside JSON's grammar (`01`, `.5`, `nan`) or with an exponent above 100000.
-/

namespace MitosGate.AcceptAll

open Lean (Json)

/-! ## The naming rule -/

/-- The same name check for record and plugin files as for command-line arguments. -/
abbrev isIdent := MitosProtocol.validIdent

/-- The `P` of a file named `<P><ext>`, when `P` is an identifier. -/
def stem (ext name : String) : Option String :=
  if ext.toList.isSuffixOf name.toList then
    let p := String.ofList (name.toList.take (name.toList.length - ext.toList.length))
    if isIdent p then some p else none
  else none

theorem stem_eq_some {ext name p : String} :
    stem ext name = some p ↔ name = p ++ ext ∧ isIdent p = true := by
  unfold stem
  constructor
  · intro h
    split at h
    · rename_i hs
      obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.mp hs
      simp only [← ht, List.length_append, Nat.add_sub_cancel, List.take_left'] at h
      split at h
      · rename_i hi
        cases h
        refine ⟨String.toList_injective ?_, hi⟩
        simp [← ht]
      · cases h
    · cases h
  · rintro ⟨rfl, hi⟩
    simp [hi]

/-- The model that the record of plugin `p` must name, the one `p` is judged against. -/
def modelOf (p : String) : String := "Models." ++ p ++ ".model"

example : stem ".json" "Docs.json" = some "Docs" := by decide +kernel
example : stem ".json" "Docs_2.json" = some "Docs_2" := by decide +kernel
example : stem ".json" "2Docs.json" = none := by decide +kernel
example : stem ".json" "_Docs.json" = none := by decide +kernel
example : stem ".json" "Docs-2.json" = none := by decide +kernel
example : stem ".json" ".Docs.json.1.tmp" = none := by decide +kernel
example : stem ".json" ".json" = none := by decide +kernel
example : stem ".lean" "README" = none := by decide +kernel
example : stem ".lean" "Évil.lean" = none := by decide +kernel
example : stem ".lean" "x.json" = none := by decide +kernel
example : modelOf "Docs" = "Models.Docs.model" := by decide +kernel

/-! ## Which plugins -/

/-- One entry that `find <folder> -mindepth 1` lists, at any depth. -/
structure Entry where
  /-- What `find` prints: the folder's path as given, then the names below it, joined by `/`. -/
  path : String
  /-- The last name of `path`. -/
  name : String
  /-- 1 for an entry directly in the folder. -/
  depth : Nat
  /-- A regular file: `-type f`, which does not follow a link. -/
  regular : Bool
  deriving Repr, DecidableEq

/-- What is at a folder's path. -/
inductive Folder where
  /-- No directory there, also through a link: `[ -d <path> ]` fails. -/
  | none
  /-- A symbolic link to a directory. -/
  | link
  /-- A directory, and each entry under it, a directory before what it holds. -/
  | dir (entries : List Entry)
  deriving Repr, DecidableEq

/-- An entry of `accepted/` that is a record: a regular file `<P>.json`, `P` an identifier. As in
the script, a file in a subdirectory is not looked at by its depth: the subdirectory is not a
record. -/
def recordFile (e : Entry) : Bool := e.regular && (stem ".json" e.name).isSome

/-- An entry of `Plugins/` that is a plugin: a regular file `<P>.lean` directly in it. -/
def pluginFile (e : Entry) : Bool := e.regular && e.depth == 1 && (stem ".lean" e.name).isSome

/-- The paths of the entries that are not `ok`, in walk order. -/
def strays (ok : Entry → Bool) (es : List Entry) : String :=
  ", ".intercalate ((es.filter fun e => !ok e).map (·.path))

/-- The `P` of each entry `<P><ext>` directly in the folder, in byte order, as `sort` orders them
under `LC_ALL=C`. -/
def names (ext : String) (es : List Entry) : List String :=
  (es.filterMap fun e => if e.depth == 1 then stem ext e.name else none).mergeSort

/-- The script's `names`: each name followed by a space. -/
def spaced (xs : List String) : String := String.join (xs.map (· ++ " "))

/-- The plugins that `accepted/` and `Plugins/` name, in byte order, or why there are none. A
`Plugins/` that is no directory holds no plugin, so its names differ from the records'. -/
def discover (accepted plugins : Folder) : Except String (List String) :=
  match accepted with
  | .none => .error "accepted/ holds no record to accept"
  | .link => .error "accepted/ must be a directory in the workspace, not a symbolic link"
  | .dir es =>
    if ¬∀ e ∈ es, recordFile e then
      .error s!"accepted/ holds something that is not a record: {strays recordFile es}"
    else if names ".json" es = [] then .error "accepted/ holds no record to accept"
    else
      let ps := match plugins with
        | .dir ps => ps
        | _ => []
      if ¬∀ e ∈ ps, pluginFile e then
        .error s!"Plugins/ holds a nonregular Lean entry, subdirectory or invalid plugin name: {strays pluginFile ps}"
      else if names ".lean" ps ≠ names ".json" es then
        .error s!"Plugins/ holds [{spaced (names ".lean" ps)}] and accepted/ holds records for [{spaced (names ".json" es)}]"
      else .ok (names ".json" es)

theorem mem_names {ext q : String} {es : List Entry} :
    q ∈ names ext es ↔ ∃ e ∈ es, e.depth = 1 ∧ e.name = q ++ ext ∧ isIdent q = true := by
  simp only [names, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hd
      exact ⟨e, he, by simpa using hd, stem_eq_some.mp h⟩
    · cases h
  · rintro ⟨e, he, hd, hn⟩
    exact ⟨e, he, by simp [hd, stem_eq_some.mpr hn]⟩

/-- `names` lists the plugins in byte order, whatever order the walk gave. -/
theorem names_sorted (ext : String) (es : List Entry) : (names ext es).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by
      cases (Std.le_total : a ≤ b ∨ b ≤ a) with
      | inl h => simp [h]
      | inr h => simp [h])
    (es.filterMap fun e => if e.depth == 1 then stem ext e.name else none)
  simpa [names] using h

/-- What `discover` accepts: both folders are directories, each entry of `accepted/` is a record and
each of `Plugins/` a plugin, and the plugins are the records, in byte order, at least one. -/
theorem discover_eq_ok {accepted plugins : Folder} {rs : List String}
    (h : discover accepted plugins = .ok rs) :
    ∃ es ps, accepted = .dir es ∧ plugins = .dir ps ∧ (∀ e ∈ es, recordFile e = true) ∧
      (∀ e ∈ ps, pluginFile e = true) ∧ rs = names ".json" es ∧ rs = names ".lean" ps ∧
      rs ≠ [] := by
  have hn : names ".lean" [] = [] := by simp [names]
  cases accepted with
  | none => simp [discover] at h
  | link => simp [discover] at h
  | dir es =>
    simp only [discover] at h
    by_cases h1 : ∀ e ∈ es, recordFile e = true
    · rw [ite_eq_right (not_not_intro h1)] at h
      by_cases h2 : names ".json" es = []
      · rw [ite_eq_left h2] at h
        cases h
      · rw [ite_eq_right h2] at h
        cases plugins with
        | dir ps =>
          dsimp only at h
          by_cases h3 : ∀ e ∈ ps, pluginFile e = true
          · rw [ite_eq_right (not_not_intro h3)] at h
            by_cases h4 : names ".lean" ps = names ".json" es
            · rw [ite_eq_right (not_not_intro h4)] at h
              cases h
              exact ⟨es, ps, rfl, rfl, h1, h3, rfl, h4.symm, h2⟩
            · rw [ite_eq_left h4] at h
              cases h
          · rw [ite_eq_left h3] at h
            cases h
        | none =>
          dsimp only at h
          rw [ite_eq_right (by simp), ite_eq_left (by rw [hn]; exact Ne.symm h2)] at h
          cases h
        | link =>
          dsimp only at h
          rw [ite_eq_right (by simp), ite_eq_left (by rw [hn]; exact Ne.symm h2)] at h
          cases h
    · rw [ite_eq_left h1] at h
      cases h

/-! ## The records -/

/-- The value of `k` in `j`, when `j` is an object and the value is a string. -/
def field (k : String) (j : Json) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- The path of the record of plugin `p`, as the script printed it. -/
def recordPath (p : String) : String := "examples/acme/accepted/" ++ p ++ ".json"

/-- The script's three jq calls on the record of `p`, in its order, given the documents jq read
from it, or `none` when jq stopped on a parse error.

* `jq -e '.plugin == $name'` exits 0 when it read every document and the last answer is `true`:
  the last document is an object whose `plugin` is `p`.
* `jq -er '.model | select(. == $expected)'`, after that, when some document is an object whose
  `model` is `Models.<p>.model`.
* `jq -se 'length == 1'` when there is one document. -/
def checkRecord (p : String) (docs : Option (List Json)) : Except String String :=
  match docs with
  | none => .error s!"{recordPath p} does not name the plugin {p}"
  | some ds =>
    if (ds.getLast?.bind (field "plugin")) ≠ some p then
      .error s!"{recordPath p} does not name the plugin {p}"
    else if !ds.any (fun d => field "model" d == some (modelOf p)) then
      .error s!"{recordPath p} does not name the model {modelOf p}, the one plugin {p} is judged against"
    else if ds.length ≠ 1 then .error s!"{recordPath p} is not one JSON document"
    else .ok (modelOf p)

/-- The naming rule: the record of `p` passes when it is one document whose `plugin` is `p` and whose
`model` is `Models.<p>.model`, and `p` is then judged against that model. -/
theorem checkRecord_eq_ok {p m : String} {docs : Option (List Json)} :
    checkRecord p docs = .ok m ↔ m = modelOf p ∧
      ∃ d, docs = some [d] ∧ field "plugin" d = some p ∧ field "model" d = some (modelOf p) := by
  unfold checkRecord
  cases docs with
  | none => simp
  | some ds =>
    simp only
    rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩
    · simp
    · by_cases hp : field "plugin" d = some p
      · by_cases hm : field "model" d = some (modelOf p)
        · simp only [List.getLast?_singleton, Option.bind_some, hp, ne_eq, not_true_eq_false,
            ite_false, List.any_cons, List.any_nil, hm, beq_self_eq_true, Bool.or_false,
            Bool.not_true, Bool.false_eq_true, List.length_singleton, Except.ok.injEq,
            Option.some.injEq]
          constructor
          · intro h
            exact ⟨h.symm, d, rfl, hp, hm⟩
          · rintro ⟨h, -⟩
            exact h.symm
        · simp [hp, hm]
      · simp [hp]
    · constructor
      · intro h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hl
              simp at hl
      · rintro ⟨-, d₀, hd, -⟩
        cases hd

/-- Every record checked, in order, and each plugin with its model. -/
def checkAll : List (String × Option (List Json)) → Except String (List (String × String))
  | [] => .ok []
  | (p, d) :: rs =>
    match checkRecord p d with
    | .error e => .error e
    | .ok m =>
      match checkAll rs with
      | .error e => .error e
      | .ok plan => .ok ((p, m) :: plan)

theorem checkAll_eq_ok {rs : List (String × Option (List Json))} {plan : List (String × String)} :
    checkAll rs = .ok plan ↔ (∀ r ∈ rs, checkRecord r.1 r.2 = .ok (modelOf r.1)) ∧
      plan = rs.map fun r => (r.1, modelOf r.1) := by
  induction rs generalizing plan with
  | nil => simp [checkAll, eq_comm]
  | cons r rs ih =>
    obtain ⟨p, d⟩ := r
    simp only [checkAll]
    cases hc : checkRecord p d with
    | error e =>
      simp only [List.mem_cons, forall_eq_or_imp, hc, reduceCtorEq, false_and]
    | ok m =>
      have hm : m = modelOf p := (checkRecord_eq_ok.mp hc).1
      subst hm
      cases hr : checkAll rs with
      | error e =>
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall
        have := (@ih ((rs.map fun r => (r.1, modelOf r.1)))).mpr
          ⟨fun r hr' => hall r (List.mem_cons_of_mem _ hr'), rfl⟩
        rw [hr] at this
        cases this
      | ok plan' =>
        have := (@ih plan').mp hr
        simp only [Except.ok.injEq, List.mem_cons, forall_eq_or_imp, hc, true_and, List.map_cons]
        constructor
        · rintro rfl
          exact ⟨this.1, by rw [this.2]⟩
        · rintro ⟨-, rfl⟩
          rw [this.2]

/-- Every record checked, then the plugin `only` names, or all. -/
def select (rs : List (String × Option (List Json))) (only : Option String) :
    Except String (List (String × String)) :=
  match checkAll rs with
  | .error e => .error e
  | .ok plan =>
    if plan.filter (fun x => only.all (· == x.1)) = [] then
      .error s!"accepted/ holds no record for {only.getD ""}"
    else .ok (plan.filter fun x => only.all (· == x.1))

/-- What `select` picks: each record passed `checkRecord`, also the ones not picked, and each picked
plugin comes with `Models.<P>.model`. -/
theorem select_eq_ok {rs : List (String × Option (List Json))} {only : Option String}
    {plan : List (String × String)} (h : select rs only = .ok plan) :
    (∀ r ∈ rs, checkRecord r.1 r.2 = .ok (modelOf r.1)) ∧
      plan = (rs.map fun r => (r.1, modelOf r.1)).filter (fun x => only.all (· == x.1)) ∧
      plan ≠ [] := by
  unfold select at h
  split at h
  · cases h
  · rename_i plan₀ h₀
    obtain ⟨hall, rfl⟩ := checkAll_eq_ok.mp h₀
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨hall, rfl, hne⟩

/-- The naming rule over a whole plan: each plugin is judged against `Models.<P>.model`. -/
theorem select_model {rs : List (String × Option (List Json))} {only : Option String}
    {plan : List (String × String)} (h : select rs only = .ok plan) :
    ∀ x ∈ plan, x.2 = modelOf x.1 := by
  obtain ⟨-, rfl, -⟩ := select_eq_ok h
  intro x hx
  rw [List.mem_filter, List.mem_map] at hx
  obtain ⟨⟨r, -, rfl⟩, -⟩ := hx
  rfl

/-! ## Reading a record as jq 1.7.1 reads it -/

/-- An open container while `scan` reads: an array, or an object and whether a key and its `:` came
with no `,` or `}` after them. jq keeps that key on its parse stack above the object. -/
inductive Frame where
  | arr
  | obj (key : Bool)
  deriving DecidableEq, Repr

/-- How many entries of jq's parse stack the open containers hold. -/
def slots : List Frame → Nat
  | [] => 0
  | .arr :: fs => slots fs + 1
  | .obj k :: fs => slots fs + (if k then 2 else 1)

/-- jq 1.7.1 refuses a `[` or `{` when its parse stack holds this many entries (`MAX_PARSING_DEPTH`
in `src/jv_parse.c`). -/
def maxDepth : Nat := 256

/-- Where `scan` is in the text. -/
inductive At where
  /-- Between tokens. -/
  | between
  /-- In a run of the characters that jq gathers into one literal token: those read, last first. -/
  | literal (rev : List Char)
  | str
  | escape
  /-- In a `\u` escape: how many of its four hexadecimal digits were read, their value, and whether
  it is the second half of a surrogate pair. -/
  | hex (count value : Nat) (second : Bool)
  /-- After a high surrogate escape, which jq refuses unless a `\u` low surrogate follows. -/
  | pairSlash
  | pairU
  deriving DecidableEq, Repr

/-- The blanks between JSON tokens, for jq and for Lean's parser. -/
def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- The characters that end one of jq's literal tokens (`classify` in `src/jv_parse.c`). -/
def delimiter (c : Char) : Bool :=
  blank c || c == '"' || c == '[' || c == ',' || c == ']' || c == '{' || c == ':' || c == '}'

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- One or more ASCII digits, and what follows them. -/
def digits1 : List Char → Option (List Char)
  | c :: cs => if c.isDigit then some (cs.dropWhile Char.isDigit) else none
  | [] => none

/-- `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?`, JSON's number, which Lean's parser reads
whole. -/
def isNumber (cs : List Char) : Bool :=
  let unsigned := match cs with
    | '-' :: r => r
    | r => r
  let whole := match unsigned with
    | '0' :: r => some r
    | c :: r => if '1' ≤ c ∧ c ≤ '9' then some (r.dropWhile Char.isDigit) else none
    | [] => none
  let fraction := whole.bind fun
    | '.' :: r => digits1 r
    | r => some r
  let exponent := fraction.bind fun
    | 'e' :: r | 'E' :: r =>
      digits1 (match r with
        | '+' :: x | '-' :: x => x
        | x => x)
    | r => some r
  exponent == some []

/-- A literal token that Lean's parser reads whole, as one value. -/
def isLiteral (cs : List Char) : Bool :=
  cs == "true".toList || cs == "false".toList || cs == "null".toList || isNumber cs

/-- The open object, if the innermost container is one, with `key` set. -/
def setKey (key : Bool) : List Frame → List Frame
  | .obj _ :: fs => .obj key :: fs
  | fs => fs

/-- `scan` between tokens, on `c`. -/
def stepBetween (fs : List Frame) (c : Char) : Option (At × List Frame) :=
  if blank c then some (.between, fs)
  else if c == '"' then some (.str, fs)
  else if c == '[' then (if slots fs ≥ maxDepth then none else some (.between, .arr :: fs))
  else if c == '{' then (if slots fs ≥ maxDepth then none else some (.between, .obj false :: fs))
  else if c == ']' || c == '}' then some (.between, fs.tail)
  else if c == ':' then some (.between, setKey true fs)
  else if c == ',' then some (.between, setKey false fs)
  else some (.literal [c], fs)

/-- One character of `scan`: where it goes next, or `none` when jq refuses the text there. -/
def step (a : At) (fs : List Frame) (c : Char) : Option (At × List Frame) :=
  match a with
  | .between => stepBetween fs c
  | .literal rev =>
    if delimiter c then (if isLiteral rev.reverse then stepBetween fs c else none)
    else some (.literal (c :: rev), fs)
  | .str => if c == '"' then some (.between, fs) else if c == '\\' then some (.escape, fs) else some (.str, fs)
  | .escape =>
    if c == 'u' then some (.hex 0 0 false, fs)
    else if "\"\\/bfnrt".toList.contains c then some (.str, fs)
    else none
  | .hex n v second =>
    match hexValue c with
    | none => none
    | some d =>
      let v := 16 * v + d
      if n + 1 < 4 then some (.hex (n + 1) v second, fs)
      else if second then (if 0xDC00 ≤ v ∧ v ≤ 0xDFFF then some (.str, fs) else none)
      else if 0xD800 ≤ v ∧ v ≤ 0xDBFF then some (.pairSlash, fs)
      else some (.str, fs)
  | .pairSlash => if c == '\\' then some (.pairU, fs) else none
  | .pairU => if c == 'u' then some (.hex 0 0 true, fs) else none

/-- The end of the text: jq reads a literal token there, and refuses an unfinished string. -/
def finish : At → Bool
  | .between => true
  | .literal rev => isLiteral rev.reverse
  | _ => false

def scanFrom (a : At) (fs : List Frame) : List Char → Bool
  | [] => finish a
  | c :: cs =>
    match step a fs c with
    | some (a', fs') => scanFrom a' fs' cs
    | none => false

/-- `false` when jq 1.7.1 refuses the text for a reason that Lean's JSON parser does not have: a `[`
or `{` with `maxDepth` entries on jq's parse stack, a high surrogate escape that no low surrogate
escape follows, or a run of literal characters that is not one literal of JSON's grammar, such as
`truefalse`, which Lean's parser reads as two documents. It also refuses some text that jq
refuses and Lean's parser would too, such as an unknown escape, and number spellings that only
jq takes. On text it passes, the tokens of jq and of Lean's parser are the same. -/
def scan (cs : List Char) : Bool := scanFrom .between [] cs

example : scan "{\"plugin\": \"P\", \"model\": [1, -2.5e+3, true, null, {}]}\n".toList = true := by
  decide +kernel
example : scan "{} 1 \"a\"[] true{}".toList = true := by decide +kernel
example : scan "truefalse".toList = false := by decide +kernel
example : scan "1true".toList = false := by decide +kernel
example : scan "01".toList = false := by decide +kernel
example : scan "nan".toList = false := by decide +kernel
example : scan "-".toList = false := by decide +kernel
example : scan "1.".toList = false := by decide +kernel
example : scan "1e".toList = false := by decide +kernel
example : scan "\"\\ud800\"".toList = false := by decide +kernel
example : scan "\"\\ud800\\u0041\"".toList = false := by decide +kernel
example : scan "\"\\ud800\\udc00\\udc00\"".toList = true := by decide +kernel
example : scan "\"\\uD83D\\uDE00\"".toList = true := by decide +kernel
example : scan "\"\\udc00\"".toList = true := by decide +kernel
example : scan "\"\\x\"".toList = false := by decide +kernel
example : scan "\"\\u12\"".toList = false := by decide +kernel
example : scan "\"abc".toList = false := by decide +kernel
example : scan (List.replicate 256 '[' ++ List.replicate 256 ']') = true := by decide +kernel
example : scan (List.replicate 257 '[' ++ List.replicate 257 ']') = false := by decide +kernel
example : scan ("{\"a\":".toList ++ List.replicate 254 '[' ++ List.replicate 254 ']' ++ ['}']) =
    true := by decide +kernel
example : scan ("{\"a\":".toList ++ List.replicate 255 '[' ++ List.replicate 255 ']' ++ ['}']) =
    false := by decide +kernel
example : scan ("{\"a\":0,".toList ++ List.replicate 255 '[' ++ List.replicate 255 ']') =
    true := by decide +kernel
example : scan ("{\"a\":0,".toList ++ List.replicate 256 '[' ++ List.replicate 256 ']') =
    false := by decide +kernel
example : scan ('{' :: List.replicate 255 '[' ++ List.replicate 255 ']' ++ ['}']) = true := by
  decide +kernel
example : scan ('{' :: List.replicate 256 '[' ++ List.replicate 256 ']' ++ ['}']) = false := by
  decide +kernel
example : scan (List.replicate 256 '[' ++ ['{', '}'] ++ List.replicate 256 ']') = false := by
  decide +kernel
example : scan "\t{\r\n\"a\" :\t1 }\r\n".toList = true := by decide +kernel
example : scan "[false, 1.25, 90, 1e10, 9]".toList = true := by decide +kernel
example : scan "1\"a\"true[]{}".toList = true := by decide +kernel
example : scan "{\"a\":[1,true],\"b\":null}".toList = true := by decide +kernel
example : scan "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"".toList = true := by decide +kernel
example : scan "\"\\X\"".toList = false := by decide +kernel
example : scan "\"\\u0039\\uaAfF\"".toList = true := by decide +kernel
example : scan "\"\\uD800\"".toList = false := by decide +kernel
example : scan "\"\\uDBFF\"".toList = false := by decide +kernel
example : scan "\"\\uD7FF\"".toList = true := by decide +kernel
example : scan "\"\\uDBFF\\uDFFF\"".toList = true := by decide +kernel
example : scan "\"\\uD800\\uDBFF\"".toList = false := by decide +kernel
example : scan "\"\\uD800\\uE000\"".toList = false := by decide +kernel

open Std.Internal.Parsec.String in
/-- Parser API glue. Unlike `Json.parse`, this reads one value without requiring EOF.
Lean 4.37 asks for the remaining nesting depth. Give each document the same budget
as the preceding jq-compatible scan, which also accounts for object keys. -/
def oneDoc : Parser Json := by
  first
  | exact Lean.Json.Parser.anyCore
  | exact Lean.Json.Parser.anyCore maxDepth

open Std.Internal.Parsec Std.Internal.Parsec.String in
/-- The documents of a JSON text, one after another, as jq reads them. -/
partial def docsFrom (acc : Array Json) : Parser (Array Json) := do
  if ← isEof then return acc
  docsFrom (acc.push (← oneDoc))

/-- The documents of `text` as jq 1.7.1 reads them, or `none` when this reader refuses it. -/
def parseDocs (text : String) : Option (List Json) :=
  if scan text.toList then
    match Std.Internal.Parsec.String.Parser.run (Std.Internal.Parsec.String.ws *> docsFrom #[]) text with
    | .ok ds => some ds.toList
    | .error _ => none
  else none

/-! ## The command -/

inductive Mode where
  /-- Print the plugins and judge none. -/
  | list
  /-- Gates 0 and 1 only (`accept --lint-only`). -/
  | lintOnly
  /-- Every gate, and the record is written (`accept --record`). -/
  | record
  /-- Every gate, and no record is written. -/
  | noRecord
  deriving DecidableEq, Repr

structure Args where
  mode : Mode
  /-- The one plugin to judge, or all. -/
  only : Option String := none
  deriving DecidableEq, Repr

/-- The script's usage: `--list` and `--lint-only` alone, `--record` and `--no-record` with at most
one plugin name, which is not empty. -/
def parseArgs : List String → Option Args
  | ["--list"] => some { mode := .list }
  | ["--lint-only"] => some { mode := .lintOnly }
  | ["--record"] => some { mode := .record }
  | ["--no-record"] => some { mode := .noRecord }
  | ["--record", p] => if p = "" then none else some { mode := .record, only := some p }
  | ["--no-record", p] => if p = "" then none else some { mode := .noRecord, only := some p }
  | _ => none

example : parseArgs ["--record", "Docs"] = some { mode := .record, only := some "Docs" } := by
  decide +kernel
example : parseArgs ["--no-record"] = some { mode := .noRecord } := by decide +kernel
example : parseArgs ["--lint-only"] = some { mode := .lintOnly } := by decide +kernel
example : parseArgs ["--list"] = some { mode := .list } := by decide +kernel
example : parseArgs ["--record", ""] = none := by decide +kernel
example : parseArgs ["--list", "Docs"] = none := by decide +kernel
example : parseArgs ["--lint-only", "Docs"] = none := by decide +kernel
example : parseArgs ["--record", "Docs", "Notes"] = none := by decide +kernel
example : parseArgs ["--bogus"] = none := by decide +kernel
example : parseArgs [] = none := by decide +kernel

/-- The workspace whose plugins `accept --all` judges, from the repository root. -/
def workspace : String := "examples/acme"

/-- The arguments of Lake for judging plugin `p` against model `m`. -/
def childArgs (mode : Mode) (p m : String) : List String :=
  ["exe", "mitos-gate", "accept", "--workspace", workspace, "--plugin", p, "--model", m,
    "--paranoid"] ++
  match mode with
  | .record => ["--record"]
  | .lintOnly => ["--lint-only"]
  | .list | .noRecord => []

example : childArgs .record "P" "Models.P.model" = ["exe", "mitos-gate", "accept", "--workspace",
    "examples/acme", "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--record"] := by
  decide +kernel
example : childArgs .lintOnly "P" "M" = ["exe", "mitos-gate", "accept", "--workspace",
    "examples/acme", "--plugin", "P", "--model", "M", "--paranoid", "--lint-only"] := by
  decide +kernel
example : childArgs .noRecord "P" "M" = ["exe", "mitos-gate", "accept", "--workspace",
    "examples/acme", "--plugin", "P", "--model", "M", "--paranoid"] := by decide +kernel

/-- Every entry under `dir`, which `find` prints as `shown`: each directory, not followed through a
link, before what it holds, and the entries of one directory by name. -/
partial def walk (dir : System.FilePath) (shown : String) (depth : Nat) : IO (List Entry) := do
  let mut out : Array Entry := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let path := shown ++ "/" ++ e.fileName
    let kind := (← e.path.symlinkMetadata).type
    out := out.push { path, name := e.fileName, depth, regular := kind == .file }
    if kind == .dir then
      out := out ++ (← walk e.path path (depth + 1)).toArray
  return out.toList

def folder (path : String) : IO Folder := do
  let p : System.FilePath := path
  if !(← p.isDir) then return .none
  if (← p.symlinkMetadata).type == .symlink then return .link
  return .dir (← walk p path 1)

def readRecord (p : String) : IO (Option (List Json)) := do
  return (String.fromUTF8? (← IO.FS.readBinFile (recordPath p))).bind parseDocs

/-- Print `msg` as one `::error::` workflow command and give exit code 1. -/
def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"::error::{escapeData (oneLine s!"accept --all: {msg}")}"
  return 1

/-- Run `cmd` with the script's `LC_ALL=C`, its output on this process's, and give its exit code. -/
def runChild (cmd : String) (args : List String) : IO UInt32 := do
  flushParentStdoutBeforeChild
  (← IO.getStderr).flush
  let child ← IO.Process.spawn { cmd, args := args.toArray, env := #[("LC_ALL", some "C")] }
  child.wait

/-- Run Git with `LC_ALL=C` and give its exit code and what it printed. -/
def git (args : List String) : IO (UInt32 × String) := do
  flushParentStdoutBeforeChild
  let out ← IO.Process.output { cmd := "git", args := args.toArray, env := #[("LC_ALL", some "C")] }
  return (out.exitCode, out.stdout ++ out.stderr)

/-- The lines of `text` that are not empty. -/
def lines (text : String) : List String :=
  (Base.Text.linesOf text).filter (· ≠ "")

/-- After `--record`: the committed records are what the gate wrote. -/
def recordsCommitted : IO UInt32 := do
  let accepted := workspace ++ "/accepted"
  let (code, diff) ← git ["diff", "--exit-code", "--", accepted]
  for l in lines diff do IO.println (ciLine l)
  if code ≠ 0 then
    return ← fail "a committed record is not what accept --record writes for this tree; re-record it at the head, after the last rebase"
  let (code, status) ← git ["status", "--porcelain", "--untracked-files=all", "--", accepted]
  if code ≠ 0 then
    return ← fail s!"git status failed with exit {code}: {status}"
  let left := lines status
  if left ≠ [] then
    return ← fail s!"the gate left files that are not committed: {", ".intercalate left}"
  return 0

def run (a : Args) : IO UInt32 := do
  match discover (← folder s!"{workspace}/accepted") (← folder s!"{workspace}/Plugins") with
  | .error e => fail e
  | .ok found =>
    let rs ← found.mapM fun p => return (p, ← readRecord p)
    match select rs a.only with
    | .error e => fail e
    | .ok plan =>
      if a.mode = .list then
        IO.println (Json.arr (plan.map fun x => Json.str x.1).toArray).compress
        return 0
      for (p, m) in plan do
        let code ← runChild "lake" (childArgs a.mode p m)
        if code ≠ 0 then return code
      if a.mode = .record then recordsCommitted else return 0

def cli (args : List String) (usage : String) : IO UInt32 := do
  match parseArgs args with
  | none =>
    IO.eprintln usage
    return 2
  | some a =>
    try run a
    catch e => fail s!"stopped on an I/O error: {e}"

end MitosGate.AcceptAll
