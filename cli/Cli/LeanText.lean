module

public import Cli.Declared

public section

/-!
# Where each declaration of a Lean file is

The parser of Lean needs what the file imports, built, and its text can be ahead of the last build. So this goes by the text: a command starts with its
word at the margin, or a declaration with its own word, and it goes up to the next one. A notation that starts at the margin with a word of its own can be
read wrong. `CliTest/Suite/Show.lean` holds it against the ranges that Lean kept.
-/

namespace Cli.LeanText

/-- What the text of a comment before a declaration becomes, and that of a comment for a module. -/
def doc : UInt8 := 1
def note : UInt8 := 2
/-- The first sign of a `doc`. -/
def docStart : UInt8 := 3

private def space (b : UInt8) : Bool := b == 32 || b == 10 || b == 13 || b == 9
private def idByte (b : UInt8) : Bool := b ≥ 128 || b == 95 || b == 39 || b == 33 || b == 63 || (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- The text with the same length and the same lines. A comment is spaces, or `doc` or `note`. The inside of a text is quotes, so no word is in it. The
second part is where the first text or comment without an end starts. The third has the texts that go
over a line that `starts` something, and end where no text ends. With `force`
a text or a comment ends before such a line. -/
private def mask (b : ByteArray) (starts : Nat → Bool) (force : Bool) : ByteArray × Option Nat × List Nat := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  let at_ (i : Nat) : UInt8 := if h : i < b.size then b[i] else 10
  let mut i := 0
  let fill (out : ByteArray) (i j : Nat) (x : UInt8) : ByteArray := Id.run do
    let mut out := out
    for k in [i:j] do out := out.push (if at_ k == 10 then 10 else x)
    return out
  let mut lost := none
  let mut over := []
  let forced (j : Nat) : Bool := force && at_ j == 10 && starts (j + 1)
  while i < b.size do
    let c := at_ i
    let mut j := i + 1
    if c == 45 && at_ j == 45 then -- `--`
      while j < b.size && at_ j != 10 do j := j + 1
      out := fill out i j 32
    else if c == 47 && at_ j == 45 then -- `/-`
      let kind := if at_ (i + 2) == 33 then note else if at_ (i + 2) == 45 && at_ (i + 3) != 47 then doc else 32
      let mut depth := 1
      j := i + 2
      while j < b.size && depth > 0 && !forced j do
        if at_ j == 45 && at_ (j + 1) == 47 then (depth, j) := (depth - 1, j + 2)
        else if at_ j == 47 && at_ (j + 1) == 45 then (depth, j) := (depth + 1, j + 2)
        else j := j + 1
      if depth > 0 && lost.isNone then lost := some i
      j := min j b.size
      out := if kind == doc then fill (out.push docStart) (i + 1) j doc else fill out i j kind
    else if c == 34 then -- a text
      -- `r"…"` and `r#"…"#`. A backslash says nothing in it.
      let mut n := 0
      while n < i && at_ (i - 1 - n) == 35 do n := n + 1
      let raw := i > n && at_ (i - 1 - n) == 114 && !(i > n + 1 && idByte (at_ (i - 2 - n)))
      let mut on := true
      let mut (passed, inCommand) := (false, false)
      while j < b.size && on && !forced j do
        if at_ j == 10 then (passed, inCommand) := (passed || starts (j + 1), starts (j + 1))
        if !raw && at_ j == 92 then j := j + 2
        else if at_ j == 34 && (!raw || (List.range n).all fun k => at_ (j + 1 + k) == 35) then (on, j) := (false, if raw then j + 1 + n else j + 1)
        else j := j + 1
      if on && lost.isNone then lost := some i
      -- `"abc` in one line takes all up to the next `"`. That one starts a text, so it stands behind the start of a command, or before a word.
      if passed && (inCommand || !(space (at_ j) || [41, 93, 125, 44, 46, 59, 58, 124, 0xE2].contains (at_ j))) then over := i :: over
      j := min j b.size
      out := fill out i j 34
    else if c == 39 && !(i > 0 && idByte (at_ (i - 1))) then -- a letter such as `'"'`
      let mut k := i + 1
      if at_ k == 92 then
        k := k + 2
        while k < i + 12 && at_ k != 39 do k := k + 1
      else
        k := k + 1
        while at_ k ≥ 128 && at_ k < 192 do k := k + 1
      if at_ k == 39 then
        j := min (k + 1) b.size
        out := fill out i j 39
      else out := out.push c
    else out := out.push c
    i := j
  return (out, lost, over)

/-- Words before the word of a declaration. -/
def modifiers : List String := ["private", "protected", "public", "meta", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local"]

/-- Commands that can stand before another one, as in `open A in`. -/
def before : List String := ["open", "set_option", "variable", "omit", "include", "attribute", "universe", "unseal", "seal"]

/-- Commands that make a thing with a name. -/
def named : List String := ["def", "theorem", "lemma", "abbrev", "structure", "inductive", "coinductive", "class", "instance", "opaque", "axiom", "example", "alias", "irreducible_def",
  "proof_wanted", "initialize", "builtin_initialize", "register_option", "register_builtin_option", "declare_syntax_cat", "simproc", "dsimproc", "simproc_decl",
  "dsimproc_decl", "builtin_simproc", "builtin_dsimproc", "builtin_simproc_decl", "builtin_dsimproc_decl", "register_simp_attr", "register_label_attr", "declare_config_elab", "syntax", "macro", "elab", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
  "notation3", "binder_predicate", "unif_hint", "register_error_explanation", "declare_simp_like_tactic"]

/-- Those of them that can also be a name in a declaration, such as a constructor `prefix`. -/
def signs : List String := ["syntax", "macro", "elab", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "notation3", "alias"]

/-- Commands that say only how to read what comes after them. Nobody asks to see them. -/
def quiet : List String := before ++ ["namespace", "section", "end", "mutual", "import", "module", "prelude", "export", "assert_not_exists", "assert_not_imported"]

/-- Commands that make things without a name of their own. -/
def others : List String := ["macro_rules", "elab_rules", "run_cmd", "run_elab", "run_meta", "add_decl_doc", "library_note", "builtin_macro_rules", "deriving", "init_quot", "grind_pattern", "gen_injective_theorems%",
  "syntax_abbrev", "insert_to_additive_translation", "to_additive_dont_translate", "compile_inductive", "compile_def%", "suppress_compilation", "unsuppress_compilation", "recall", "show_panel_widgets", "initialize_simps_projections", "test_extern", "docs_rule", "tactic_extension"]

/-- Words that can go on with a declaration at the margin. -/
def goesOn : List String := ["where", "deriving", "termination_by", "decreasing_by", "partial_fixpoint", "inductive_fixpoint", "coinductive_fixpoint", "by", "fun", "with", "else", "then", "do", "at", "let", "have", "show", "from", "if", "match", "return", "finally", "in", "using", "extends"]

private structure Text where
  mask : ByteArray

private def Text.at_ (t : Text) (i : Nat) : UInt8 := if h : i < t.mask.size then t.mask[i] else 10

private def Text.skip (t : Text) (i : Nat) (p : UInt8 → Bool) : Nat := Id.run do
  let mut i := i
  while i < t.mask.size && p (t.at_ i) do i := i + 1
  return i

private def Text.linesIn (t : Text) (i j : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [i:j] do if t.at_ k == 10 then n := n + 1
  return n

private def Text.word (t : Text) (i : Nat) : String × Nat :=
  let j := t.skip i fun b => idByte b || b == 35 || b == 37
  ((String.fromUTF8? (t.mask.extract i j)).getD "", j)

/-- What starts at a place: the command, where its word starts, and where the text behind the word starts. -/
private structure Head where
  word : String
  from_ : Nat
  rest : Nat

/-- The first `in` that ends a command before another one, up to the next line at the margin. -/
private def Text.behindIn (t : Text) (i : Nat) : Option Nat := Id.run do
  let mut i := i
  while i < t.mask.size do
    let b := t.at_ i
    if b == 10 && !space (t.at_ (i + 1)) && !(t.at_ (i + 1) == 105 && t.at_ (i + 2) == 110) then return none
    if b == 105 && t.at_ (i + 1) == 110 && space (t.at_ (i + 2)) && space (t.at_ (i - 1)) then return some (i + 2)
    i := i + 1
  return none

/-- A comment without a declaration. -/
private def lonely := "/--"

/-- The command that starts here, behind its comment, its attributes and its modifiers. -/
private def Text.head (t : Text) (start : Nat) : Head := Id.run do
  let mut i := start
  let mut told := false
  for _ in [0:100] do
    i := t.skip i space
    let b := t.at_ i
    if b == docStart then
      -- A second comment belongs to another declaration, and this one has lost its own.
      if told then return ⟨lonely, start, i⟩
      told := true
      i := t.skip (i + 1) fun b => b == doc || space b
    else if b == 64 && t.at_ (i + 1) == 91 then -- `@[`
      let mut depth := 0
      while i < t.mask.size do
        let b := t.at_ i
        i := i + 1
        if b == 91 then depth := depth + 1
        if b == 93 then
          depth := depth - 1
          if depth == 0 then break
    else
      let (w, j) := t.word i
      if modifiers.contains w then i := j
      else if before.contains w then
        match t.behindIn j with
        | some k => i := k
        | none => return ⟨w, i, j⟩
      else return ⟨w, i, j⟩
  return ⟨"", i, i⟩

/-- A name, with what is in `«»`. It ends before `.{`. -/
private def Text.ident (t : Text) (i : Nat) : String × Nat := Id.run do
  let mut j := i
  while j < t.mask.size do
    if t.at_ j == 0xC2 && t.at_ (j + 1) == 0xAB then
      while j < t.mask.size && !(t.at_ j == 0xC2 && t.at_ (j + 1) == 0xBB) do j := j + 1
      j := j + 2
    -- `⟨`, `⦃` and other brackets are no part of a name.
    else if t.at_ j == 0xE2 && (t.at_ (j + 1) == 0x9F || t.at_ (j + 1) == 0xA6) then break
    else if idByte (t.at_ j) || t.at_ j == 46 && idByte (t.at_ (j + 1)) then j := j + 1
    else break
  return ((String.fromUTF8? (t.mask.extract i j)).getD "", j)

/-- The names that a command makes. -/
private def Text.names (t : Text) (h : Head) : List String := Id.run do
  let mut i := t.skip h.rest space
  if ["example", "infix", "infixl", "infixr", "prefix", "postfix"].contains h.word then return []
  if h.word == "class" then
    let (w, j) := t.word i
    if w == "inductive" || w == "abbrev" then i := t.skip j space
  -- `simproc [simp] f`
  if h.word.contains "simproc" && t.at_ i == 91 then i := t.skip (t.skip i (· != 93) + 1) space
  -- `(priority := low)`, `(name := x)` and a precedence such as `:max`.
  if h.word != "alias" then for _ in [0:4] do
    if t.at_ i == 58 && !space (t.at_ (i + 1)) then i := t.skip (t.skip i (!space ·)) space
    if t.at_ i != 40 then break
    let (w, j) := t.word (i + 1)
    let k := t.skip (t.skip j fun b => space b || b == 58 || b == 61) space
    if w == "name" then return [(t.ident k).1]
    i := t.skip (t.skip i (· != 41) + 1) space
  if ["syntax", "macro", "elab", "notation", "notation3", "binder_predicate", "unif_hint", "declare_simp_like_tactic", "register_error_explanation"].contains h.word then return []
  if h.word == "alias" && t.at_ i == 0xE2 then -- `alias ⟨a, b⟩ := c`
    let mut all := []
    let mut j := i + 3
    while j < t.mask.size && t.at_ j != 0xE2 && t.at_ j != 58 do
      let (n, k) := t.ident j
      if n != "" && n != "_" then all := n :: all
      j := max (j + 1) k
    return all.reverse
  let (n, j) := t.ident i
  -- `initialize` can run code and keep nothing.
  if n == "" || (h.word == "initialize" || h.word == "builtin_initialize") && t.at_ (t.skip j space) != 58 then return []
  return [n]

private structure Now where
  names : List String
  /-- The line with the word of the command. -/
  title : String
  first : Nat
  column : Nat

/-- The declarations, and whether each `` `( `` has its end. With `quotes` the commands in one start nothing. -/
private def read (file text : String) (masked : ByteArray) (quotes : Bool) : Array Decl × Bool := Id.run do
  let t : Text := ⟨masked⟩
  let lines := text.splitOn "\n" |>.toArray
  let mut out : Array Decl := #[]
  let mut now : Option Now := none
  let mut spaces : List String := [] -- the open namespaces, the last one first, and "" for a section
  let mut (line, start, last, depth, blank, past, waits) := (1, 0, 0, 0, true, 0, false)
  -- How many brackets were open at the first `` `( `` that is open.
  let mut quote : Option Nat := none
  let close (out : Array Decl) (now : Option Now) (last : Nat) : Array Decl := match now with
    | none => out
    | some n =>
      let last := max n.first last
      if n.names.isEmpty then out.push { kind := .unnamed, name := n.title, file, first := n.first, last }
      else n.names.foldl (init := out) fun out x => out.push { name := x, file, first := n.first, last }
  while start < t.mask.size do
    let stop := t.skip start (· != 10)
    let i := t.skip start fun b => b != 10 && space b
    if i < stop then
      let column := i - start
      let b := t.at_ i
      if i ≥ past && quote.isNone && b != 34 && b != doc then
        if b == note then
          (out, now) := (close out now last, none)
        else if column == 0 || depth == 0 then
          let h := t.head i
          let isNamed := named.contains h.word
          let margin := now.all fun n => column ≤ n.column
          let isOther := h.word == lonely || quiet.contains h.word || h.word.startsWith "#" && h.word.length > 1 ||
            others.contains h.word && (h.word != "deriving" || (t.word (t.skip h.rest space)).1 == "instance")
          -- A command of a library, with a word that nobody listed here.
          -- One of these has a `_`, or an empty line before it. A field of a structure has a `:` behind it.
          let custom := column == 0 && (blank || h.word.contains '_' && !waits) && h.word != "" && !h.word.startsWith "#" && !goesOn.contains h.word &&
            t.at_ (t.skip h.rest space) != 58
          if isNamed && (margin || !signs.contains h.word) || (isOther || custom) && margin then
            out := close out now last
            now := if h.word == lonely || quiet.contains h.word then none else
              let whole := ".".intercalate (spaces.reverse.filter (· != ""))
              let full (n : String) := match n.dropPrefix? "_root_." with
                | some n => n.copy
                | none => if whole == "" then n else whole ++ "." ++ n
              some ⟨if isNamed then (t.names h).map full else [], (lines.getD (line - 1 + t.linesIn i h.from_) "").trimAscii.copy, line, column⟩
            depth := 0
            past := h.rest
            if h.word == "namespace" || h.word == "section" || h.word == "end" then
              let j := t.skip h.rest fun b => b == 32
              let n := (t.ident j).1
              let parts := if n == "" then [""] else n.splitOn "."
              spaces := if h.word == "end" then spaces.drop parts.length
                else if h.word == "namespace" then parts.reverse ++ spaces else parts.map (fun _ => "") ++ spaces
            if h.word == "mutual" then spaces := "" :: spaces
      let code := (String.fromUTF8? (t.mask.extract i stop)).getD "" |>.trimAscii
      -- What comes next belongs to this, also at the margin.
      waits := [":=", " by", "=>", " do", " where", ",", "("].any (code.endsWith ·) || column == 0 && waits && now.any (·.first != line)
      for k in [i:stop] do
        let b := t.at_ k
        if quotes && quote.isNone && b == 40 && t.at_ (k - 1) == 96 then quote := some depth
        if b == 40 || b == 91 || b == 123 then depth := depth + 1
        if b == 41 || b == 93 || b == 125 then
          depth := depth - 1
          if quote.any (depth ≤ ·) then quote := none
        if !space b && b != note then last := line
      blank := false
    else blank := true
    line := line + 1
    start := stop + 1
  return (close out now last, quote.isNone)

private def readAll (file text : String) (masked : ByteArray) : Array Decl :=
  match read file text masked true with
  | (all, true) => all
  -- A bracket that somebody has still to close must not hide the rest of the file.
  | (_, false) => (read file text masked false).1

/-- The declarations of a file, and its commands that have something to show. -/
def decls (file text : String) : Array Decl :=
  let raw := text.toUTF8
  let t : Text := ⟨raw⟩
  let starts (i : Nat) : Bool := t.at_ i == 64 && t.at_ (i + 1) == 91 || let w := (t.word i).1; w != "" && [named, quiet, modifiers, others].any (·.contains w)
  let line (i : Nat) : Nat := 1 + t.linesIn 0 i
  match mask raw starts false with
  | (masked, none, over) =>
    let over := over.map line
    (readAll file text masked).map fun d => { d with broken := over.find? fun n => d.first ≤ n && n ≤ d.last }
  -- A text or a comment has no end. What is behind it can be wrong.
  | (_, some _, _) =>
    let (masked, lost, over) := mask raw starts true
    let n := line ((lost.toList ++ over).foldl min (lost.getD 0))
    (readAll file text masked).map fun d => if d.last < n then d else { d with broken := some n }

end Cli.LeanText
