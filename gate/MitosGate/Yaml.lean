import L4YAML.Parser.Composition
import MitosGate.Yaml.View
import MitosGate.CtorIdx
import Lean.CoreM
import Lean.Util.CollectAxioms
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InlineAttrs
import Lean.Meta.Constructions.CtorIdx
import Lean.AuxRecursor
import Lean.Elab.Command
import Lean.Meta

namespace MitosGate.Yaml

def maxBytes : Nat := 65536
def maxOpeners : Nat := 1024
private def maxStructureChars : Nat := 2048
private def maxLineWork : Nat := 16777216

private def sourceStructureCount (src : String) : Nat :=
  src.toList.countP fun c => c == '-' || c == '?' || c == ':' || c == ',' || c == '[' || c == '{'

private def sourceLineWork (src : String) : Nat :=
  (src.toByteArray.foldl (fun (offset, total) byte =>
    let next := offset + 1
    (next, if byte == 10 then total + next else total)) (0, 0)).2

inductive Refusal where
  | tooLarge (bytes : Nat) | char (line : Nat) (c : Char) | openers (n : Nat)
  | structureChars (n : Nat)
  | lineWork (prefixBytes : Nat)
  | parse (line : Option Nat) (what : String)
  | documents (n : Nat) | directive | rootNotMapping | blockIndicator (line : Nat)
  | anchor (path : List Seg) | alias (path : List Seg) | tag (path : List Seg)
  | complexKey (path : List Seg) | keyStyle (path : List Seg) | flow (path : List Seg)
  | view (path : List Seg) (p : Problem)
  | exprInComment (line : Nat) | conserve (inText inLeaves : Nat)
  deriving DecidableEq, Repr

private def pathText (path : List Seg) : String :=
  if path.isEmpty then "<root>" else
    path.foldl (fun s seg => match seg with
      | .key k => if s.isEmpty then k else s ++ "." ++ k
      | .idx i => s ++ s!"[{i}]") ""

private def hex (c : Char) : String :=
  let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
  String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

private def problemText : Problem → String
  | .duplicateKey k => s!"duplicate key {k} (ignoring ASCII case)"
  | .exprKey => "${{ in a key"
  | .mergeKey => "merge key"
  | .emptyKey => "empty key"
  | .char c => s!"decoded character U+{hex c} outside LF and printable ASCII"

def Refusal.render : Refusal → String
  | .tooLarge n => s!": refused: {n} bytes exceeds {maxBytes}"
  | .char line c => s!":{line}: refused: character U+{hex c} outside LF and printable ASCII"
  | .openers n => s!": refused: {n} opening brackets exceeds {maxOpeners}"
  | .structureChars n => s!": refused: {n} structural characters exceeds {maxStructureChars}"
  | .lineWork n => s!": refused: cumulative line-prefix bytes {n} exceeds {maxLineWork}"
  | .parse line what => (line.map (fun n => s!":{n}") |>.getD "") ++ ": refused: parse: " ++ what
  | .documents n => s!": refused: expected one document, found {n}"
  | .directive => ": refused: directive"
  | .rootNotMapping => ": refused: root is not a mapping"
  | .blockIndicator n => s!":{n}: refused: block indentation indicator"
  | .anchor path => s!": refused at {pathText path}: anchor"
  | .alias path => s!": refused at {pathText path}: alias"
  | .tag path => s!": refused at {pathText path}: tag"
  | .complexKey path => s!": refused at {pathText path}: complex or explicit key"
  | .keyStyle path => s!": refused at {pathText path}: non-plain key"
  | .flow path => s!": refused at {pathText path}: unsupported flow collection"
  | .view path p => s!": refused at {pathText path}: {problemText p}"
  | .exprInComment n => s!":{n}: refused: " ++ "${{ in a comment"
  | .conserve a b => s!": refused: expression count differs (text {a}, leaves {b})"

private def properties (path : List Seg) (anchor tag : Option String) : Except Refusal Unit :=
  if anchor.isSome then .error (.anchor path)
  else if tag.isSome then .error (.tag path) else .ok ()

private def flowScalar : L4YAML.YamlValue → Bool
  | .scalar s => !Base.Text.hasSub exprTok s.content.toList &&
      !(s.style == .plain && (s.content.contains '?' || s.content.startsWith ":"))
  | _ => false

private def ofL4 (path : List Seg) (v : L4YAML.YamlValue) : Except Refusal Node := do
  match v with
  | .alias _ => throw (.alias path)
  | .scalar s =>
    properties path s.anchor s.tag
    return .text s.content
  | .sequence style items tag anchor =>
    properties path anchor tag
    if style == .flow && !items.all flowScalar then throw (.flow path)
    return .seq (← ofItems path 0 items.toList)
  | .mapping style pairs tag anchor =>
    properties path anchor tag
    if style == .flow && !pairs.isEmpty then throw (.flow path)
    return .map (← ofPairs path pairs.toList)
where
  ofItems (path : List Seg) (i : Nat) : List L4YAML.YamlValue → Except Refusal (List Node)
    | [] => .ok []
    | v :: vs => do
      let n ← ofL4 (path ++ [.idx i]) v
      return n :: (← ofItems path (i + 1) vs)
  ofPairs (path : List Seg) : List (L4YAML.YamlValue × L4YAML.YamlValue) →
      Except Refusal (List (String × Node))
    | [] => .ok []
    | (k, v) :: es => do
      let .scalar s := k | throw (.complexKey path)
      let kp := path ++ [.key s.content]
      properties kp s.anchor s.tag
      if s.style != .plain then throw (.keyStyle kp)
      let n ← ofL4 kp v
      return (s.content, n) :: (← ofPairs path es)

private def firstCharProblem : List Char → Nat → Option Refusal
  | [], _ => none
  | c :: cs, line =>
    if !allowedChar c then some (.char line c)
    else firstCharProblem cs (if c == '\n' then line + 1 else line)

private def qualify (src : String) (tokens : Array (L4YAML.Positioned L4YAML.YamlToken)) :
    Except Refusal Unit := do
  let chars := src.toList
  for t in tokens do
    match t.val with
    | .key =>
      if chars[t.pos.offset]? == some '?' &&
          (chars[t.pos.offset + 1]?.isNone ||
            chars[t.pos.offset + 1]? == some ' ' ||
            chars[t.pos.offset + 1]? == some '\n') then throw (.complexKey [])
    | .scalar value style =>
      if style == .literal || style == .folded then
        let header := chars.drop t.pos.offset |>.takeWhile (fun c => c != '\n' && c != '#')
        if header.any (fun c => '1' ≤ c && c ≤ '9') then throw (.blockIndicator (t.pos.line + 1))
        if value.toList.all (· == '\n') then
          throw (.parse (some (t.pos.line + 1)) "empty block scalar is not supported at this parser pin")
    | _ => pure ()

private def parseDoc (src : String) : Except Refusal Doc := do
  if (src.splitOn "\n").any (·.startsWith "%") then throw .directive
  let structureChars := sourceStructureCount src
  if structureChars > maxStructureChars then throw (.structureChars structureChars)
  let lineWork := sourceLineWork src
  if lineWork > maxLineWork then throw (.lineWork lineWork)
  let (tokens, comments) ← (L4YAML.Scanner.scanWithComments src).mapError
    (fun e => match e with
      | .expectedNewline line => .parse (some (line + 1)) "expected newline after block scalar header"
      | _ => .parse none e.toString)
  let docs ← (L4YAML.TokenParser.parseStream tokens).mapError (fun e => .parse none e.toString)
  if docs.size != 1 then throw (.documents docs.size)
  let doc := docs[0]!
  if !doc.directives.isEmpty then throw .directive
  let .mapping .. := doc.value | throw .rootNotMapping
  qualify src tokens
  let n ← ofL4 [] doc.value
  let d ← (Doc.ofNode n).mapError fun (path, p) => .view path p
  for (pos, comment) in comments do
    if Base.Text.hasSub exprTok comment.toList then throw (.exprInComment (pos.line + 1))
  return d

def read (src : String) : Except Refusal Doc :=
  if src.utf8ByteSize > maxBytes then .error (.tooLarge src.utf8ByteSize)
  else if src.toList.all allowedChar = false then
    .error ((firstCharProblem src.toList 1).getD (.char 1 '\x00'))
  else
    let openers := src.toList.countP fun c => c == '[' || c == '{'
    if openers > maxOpeners then .error (.openers openers)
    else match parseDoc src with
      | .error e => .error e
      | .ok d =>
        let a := Base.Text.count exprTok src.toList
        let b := (d.leaves.map Leaf.exprCount).sum
        if a = b then .ok d else .error (.conserve a b)

private def valueLines : List (L4YAML.Positioned L4YAML.YamlToken) → Bool → List (String × Nat)
  | [], _ => []
  | token :: rest, key => match token.val with
    | .key => valueLines rest true
    | .scalar s _ =>
      if key || s.isEmpty then valueLines rest false
      else (s, token.pos.line + 1) :: valueLines rest false
    | _ => valueLines rest key

def textLines? (src : String) (d : Doc) : Option (List (List Seg × Nat)) := do
  let (tokens, _) ← (L4YAML.Scanner.scanWithComments src).toOption
  let values := valueLines tokens.toList false
  let texts := d.leaves.filterMap fun leaf => match leaf.value with
    | .text s => if s.isEmpty then none else some (leaf.path, s)
    | _ => none
  if values.map Prod.fst == texts.map Prod.snd then
    some (List.zipWith (fun (path, _) (_, line) => (path, line)) texts values)
  else none

private def changedExpressionLine? (src : List Char) :
    List (L4YAML.Positioned L4YAML.YamlToken) → Option Nat
  | [] => none
  | token :: rest =>
    match token.val with
    | .scalar s _ =>
      let stop := rest.head?.map (·.pos.offset) |>.getD src.length
      let raw := (src.drop token.pos.offset).take (stop - token.pos.offset)
      if Base.Text.count exprTok raw != Base.Text.count exprTok s.toList then
        some (token.pos.line + 1)
      else changedExpressionLine? src rest
    | _ => changedExpressionLine? src rest

private def refusalSourceLine? (r : Refusal) (src : String) : Option Nat := do
  match r with
  | .alias _ =>
    let (tokens, _) ← (L4YAML.Scanner.scanWithComments src).toOption
    let token ← tokens.toList.find? fun t => match t.val with
      | .alias _ => true
      | _ => false
    some (token.pos.line + 1)
  | .conserve _ _ =>
    let (tokens, _) ← (L4YAML.Scanner.scanWithComments src).toOption
    changedExpressionLine? src.toList tokens.toList
  | .parse none _ => match L4YAML.Scanner.scanWithComments src with
    | .error (.undefinedAlias _ line _) => some (line + 1)
    | _ => none
  | _ => none

def Refusal.sourceLine? (r : Refusal) (src : String) : Option Nat := refusalSourceLine? r src

theorem read_size (h : read src = .ok d) : src.utf8ByteSize ≤ maxBytes := by
  unfold read at h
  split at h <;> simp_all

theorem read_chars (h : read src = .ok d) : ∀ c ∈ src.toList, allowedChar c = true := by
  unfold read at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hc
  exact List.all_eq_true.mp (by simpa using hc)

theorem read_conserves (h : read src = .ok d) :
    Base.Text.count exprTok src.toList = (d.leaves.map Leaf.exprCount).sum := by
  unfold read at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> simp_all

private theorem read_structure (h : read src = .ok d) :
    sourceStructureCount src ≤ maxStructureChars := by
  by_cases hb : sourceStructureCount src ≤ maxStructureChars
  · exact hb
  · have hover : sourceStructureCount src > maxStructureChars := Nat.lt_of_not_ge hb
    have failure : ∃ e, parseDoc src = .error e := by
      by_cases hd : (src.splitOn "\n").any (·.startsWith "%") = true
      · exact ⟨.directive, by simp [parseDoc, hd, bind, Except.bind, throw, throwThe]; rfl⟩
      · exact ⟨.structureChars (sourceStructureCount src), by
          simp [parseDoc, hd, hover, bind, Except.bind, throw, throwThe]; rfl⟩
    obtain ⟨e, he⟩ := failure
    unfold read at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    simp [he] at h

private theorem read_lineWork (h : read src = .ok d) :
    sourceLineWork src ≤ maxLineWork := by
  by_cases hb : sourceLineWork src ≤ maxLineWork
  · exact hb
  · have hover : sourceLineWork src > maxLineWork := Nat.lt_of_not_ge hb
    have failure : ∃ e, parseDoc src = .error e := by
      by_cases hd : (src.splitOn "\n").any (·.startsWith "%") = true
      · exact ⟨.directive, by simp [parseDoc, hd, bind, Except.bind, throw, throwThe]; rfl⟩
      · by_cases hs : sourceStructureCount src > maxStructureChars
        · exact ⟨.structureChars (sourceStructureCount src), by
            simp [parseDoc, hd, hs, bind, Except.bind, throw, throwThe]; rfl⟩
        · exact ⟨.lineWork (sourceLineWork src), by
            simp [parseDoc, hd, hs, hover, bind, Except.bind, throw, throwThe]; rfl⟩
    obtain ⟨e, he⟩ := failure
    unfold read at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    simp [he] at h

private def refusal? (src : String) : Option Refusal :=
  match read src with
  | .ok _ => none
  | .error e => some e

#guard refusal? (String.ofList (List.replicate 65537 'a')) = some (.tooLarge 65537)
#guard refusal? "a: b\r\n" = some (.char 1 '\r')
#guard refusal? (String.ofList (List.replicate 1025 '[')) = some (.openers 1025)
#guard sourceStructureCount "-?:,[{" = 6
#guard sourceStructureCount " abc\n]}'\"#|>!&*%" = 0
#guard sourceStructureCount (String.ofList (List.replicate 2048 '-')) = maxStructureChars
#guard refusal? ("a:\n" ++ String.join (List.replicate 2048 "- ") ++ "x\n") =
  some (.structureChars 2049)
#guard refusal? ("a: \"" ++ String.ofList (List.replicate 2048 ',') ++ "\"\n") =
  some (.structureChars 2049)
#guard refusal? ("%FOO\na: " ++ String.ofList (List.replicate 2048 '-')) = some .directive
#guard (read "a: [\n").isOk = false
#guard refusal? "" = some (.documents 0)
#guard refusal? "a: b\n---\nc: d\n" = some (.documents 2)
#guard refusal? "%YAML 1.2\n---\na: b\n" = some .directive
#guard refusal? "%FOO bar\n---\na: b\n" = some .directive
#guard refusal? "%YAMLX 1.2\n---\na: b\n" = some .directive
#guard refusal? "%TAGX !x! x\n---\na: b\n" = some .directive
#guard refusal? "% ...\n---\na: b\n" = some .directive
#guard refusal? "%MITOS ${{ github.event.pull_request.title }}\n---\nname: demo\non: pull_request_target\njobs:\n  a:\n    runs-on: ubuntu-latest\n    steps:\n      - run: \"echo \\x24{{ github.event.pull_request.title }}\"\n" = some .directive
#guard refusal? "%FOO #${{ x }}\n---\na: \"\\x24{{ x }}\"\n" = some .directive
#guard refusal? "%FOO ${{ x }}\n%BAR ${{ y }}\n---\na: \"\\x24{{ x }}\"\nb: \"$\\x7b{ y }}\"\n" = some .directive
#guard refusal? "...\n%FOO ${{ x }}\n---\na: \"\\x24{{ x }}\"\n" = some .directive
#guard refusal? "a: \"x\n%FOO\ny\"\n" = some .directive
#guard refusal? "a: 'x\n%FOO\ny'\n" = some .directive
#guard (read "a: \"%FOO in a value\"\n").isOk
#guard (read "a: |\n  %FOO ${{ x }}\n").isOk
#guard (read "a: \"x\n  %FOO\n  y\"\n").isOk
#guard refusal? "a: ['${{ x }}']\n" = some (.flow [.key "a"])
#guard refusal? "a: [[x]]\n" = some (.flow [.key "a"])
#guard refusal? "- a\n" = some .rootNotMapping
#guard refusal? "a: |1\n  x\n" = some (.blockIndicator 1)
#guard refusal? "a: &x b\n" = some (.anchor [.key "a"])
#guard (ofL4 [] (.alias "x")).isOk = false
#guard refusal? "a: ! value\n" = some (.tag [.key "a"])
#guard refusal? "? a\n?\n: b\n" = some (.complexKey [])
#guard refusal? "'a': b\n" = some (.keyStyle [.key "a"])
#guard refusal? "a: {b: c}\n" = some (.flow [.key "a"])
#guard refusal? "a: b\nA: c\n" = some (.view [.key "a"] (.duplicateKey "a"))
#guard refusal? "a: b # ${{ x }}\n" = some (.exprInComment 1)
#guard refusal? "a: \"\\x24{{ x }}\"\n" = some (.conserve 0 1)
#guard refusal? "<<: x\n" = some (.view [.key "<<"] .mergeKey)
#guard refusal? ": x\n" = some (.view [.key ""] .emptyKey)
#guard refusal? "a${{ x }}: b\n" = some (.view [.key "a${{ x }}"] .exprKey)
#guard refusal? "---\na: 1 # keep\n---\nb: 2\n" = some (.documents 2)
#guard refusal? "---\na\n# keep\n---\nb\n" = some (.documents 2)
#guard (read "a: !foo.bar value\n").isOk = false
#guard (read "a: [b, c]\nempty: {}\nseq: []\n").isOk
#guard (read "?a: b\n").isOk
#guard (read "a: \"${{ \\x6eeeds.a.outputs.x }}\"\n").isOk
#guard (read "a: |+\n  x\nb: >-\n  y\n  z\n").isOk
#guard (read "a: \"one\n  two\"\nb: 'three\n  four'\n").isOk
#guard (read "a: >+\n\n").isOk = false
#guard (read "a: |\n\n").isOk = false
#guard (read "a: |++\n  x\n").isOk = false
#guard (read "a: |22\n  x\n").isOk = false
#guard (read "a: >+\n  \n#${{ e }}\n").isOk = false
#guard (read "a: b: |\n").isOk = false
#guard (read "- a: - |\n").isOk = false
#guard (read "- a: 1\n  b: |\n  x #${{ e }}\n").isOk = false

private def lineFixture : String :=
  "a:\nb: \"\"\nc: [same, same]\nd: {}\njobs:\n  a:\n    steps:\n      - run: \"\\x6eeeds.x\"\n# needs.x\n"

#guard match read lineFixture with
  | .ok d => textLines? lineFixture d == some [
      ([.key "c", .idx 0], 3), ([.key "c", .idx 1], 3),
      ([.key "jobs", .key "a", .key "steps", .idx 0, .key "run"], 8)]
  | _ => false
#guard match read "a: x\n" with
  | .ok d => textLines? "a: y\n" d == none
  | _ => false
#guard (Refusal.parse none "").sourceLine? "run: *answers\n" == some 1
#guard (Refusal.conserve 0 1).sourceLine? "run: \"\\x24{{ x }}\"\n" == some 1

#guard ["n", "\"", "/", "\\", " ", "x41", "u0041", "U00000041"].all fun escape =>
  (read ("a: \"\\" ++ escape ++ "\"\n")).isOk
#guard ["0", "a", "b", "t", "v", "f", "r", "e", "N", "_", "L", "P"].all fun escape =>
  match refusal? ("a: \"\\" ++ escape ++ "\"\n") with
  | some (.view [.key "a"] (.char _)) => true
  | _ => false
#guard ["[?x]", "[:x]", "[x?y]"].all fun value =>
  refusal? ("a: " ++ value ++ "\n") == some (.flow [.key "a"])
#guard match L4YAML.TokenParser.parseYamlRaw "a: &x b\nc: *x\n" with
  | .ok docs => match docs.toList with
    | [doc] => match doc.value with
      | .mapping _ pairs _ _ => match pairs.toList with
        | [(_, .scalar s), (_, .alias "x")] => s.anchor == some "x"
        | _ => false
      | _ => false
    | _ => false
  | _ => false

private def pipelineAgrees (src : String) : Bool :=
  let viaComments := (L4YAML.Scanner.scanWithComments src).bind fun (ts, _) =>
    L4YAML.TokenParser.parseStream ts
  match viaComments, L4YAML.TokenParser.parseYamlRaw src with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

#guard pipelineAgrees "a: \"${{ \\x6eeeds.x }}\" # retained\nb: [x, y]\n"
#guard pipelineAgrees "a: |+\n  x\n# tail\nb: {}\n"

section
open Lean MitosGate.CtorIdx

private def safetyReasons (info : ConstantInfo) (totalCompanion : Bool) : List String := Id.run do
  let mut r := []
  if info.isUnsafe then r := r ++ ["unsafe"]
  if info.isPartial && !totalCompanion then r := r ++ ["partial without total companion"]
  return r

private def overrideReasons (env : Environment) (n : Name) : CoreM (List String) := do
  let some info := env.find? n | return ["unknown declaration"]
  let companionName := Compiler.mkUnsafeRecName n
  let companion := env.find? companionName
  let totalCompanion := match Compiler.isUnsafeRecName? n with
    | some original => match env.find? original with
      | some (.defnInfo parent) => parent.safety == .safe
      | _ => false
    | none => false
  let mut r := safetyReasons info totalCompanion
  if companion.any (·.isUnsafe) then r := r ++ [s!"unsafe companion {companionName}"]
  if (info matches .opaqueInfo ..) && companion.isSome then
    r := r ++ [s!"opaque with companion {companionName}"]
  if let some t := Compiler.getImplementedBy? env n then
    unless (← generatedCtorIdxImpl env n t) do
      r := r ++ [s!"implemented_by {t}"]
  if (getExternAttrData? env n).isSome then r := r ++ ["extern"]
  return r

private structure CompiledAudit where
  reasons : List String
  replacement : Option Name

private def statesSwap (e : Compiler.CSimp.Entry) (type : Expr) : Bool :=
  match type.eq? with
  | some (_, .const src us, .const dst vs) =>
    src == e.fromDeclName && dst == e.toDeclName && us == vs && us.all Level.isParam &&
      us.eraseDups.length == us.length
  | _ => false

private def standardAxioms := [``propext, ``Classical.choice, ``Quot.sound]

private def proofReasons (e : Compiler.CSimp.Entry) (info : ConstantInfo)
    (axioms : Array Name) : List String := Id.run do
  let mut r := []
  unless info matches .thmInfo _ do
    r := r ++ [s!"csimp {e.thmName} is not a theorem"]
  unless statesSwap e info.type do
    r := r ++ [s!"csimp {e.thmName} does not state @{e.fromDeclName} = @{e.toDeclName}"]
  for a in axioms do
    unless standardAxioms.contains a do
      r := r ++ [s!"csimp {e.thmName} uses axiom {a}"]
  return r

private def compiledReasons (env : Environment) (n : Name) : CoreM CompiledAudit := do
  let mut r ← overrideReasons env n
  let csimps := (Compiler.CSimp.ext.getState env).map
  let some e := csimps.find? n | return { reasons := r, replacement := none }
  match env.find? e.thmName with
  | some info => r := r ++ proofReasons e info (← collectAxioms e.thmName)
  | none => r := r ++ [s!"csimp theorem {e.thmName} is missing"]
  for reason in ← overrideReasons env e.toDeclName do
    r := r ++ [s!"csimp replacement {e.toDeclName}: {reason}"]
  if (csimps.find? e.toDeclName).isSome then
    r := r ++ [s!"csimp replacement {e.toDeclName} is itself replaced by csimp"]
  return { reasons := r, replacement := some e.toDeclName }

private def vendorCSimpSources (inVendor : Name → Bool)
    (entries : List (Name × Compiler.CSimp.Entry)) : List Name :=
  (entries.filter fun row => inVendor row.2.thmName).map Prod.fst

private theorem mem_vendorCSimpSources {n : Name} :
    n ∈ vendorCSimpSources inVendor entries ↔
      ∃ e, (n, e) ∈ entries ∧ inVendor e.thmName = true := by
  simp only [vendorCSimpSources, List.mem_map, List.mem_filter, Prod.exists, and_assoc]
  constructor
  · rintro ⟨_, e, h, hv, rfl⟩
    exact ⟨e, h, hv⟩
  · rintro ⟨e, h, hv⟩
    exact ⟨n, e, h, hv, rfl⟩

private def vendorDecl (modules : Array Name) (owner : Name → Option ModuleIdx) (n : Name) : Bool :=
  (owner n).any fun idx => (`L4YAML).isPrefixOf modules[idx.toNat]!

private theorem vendorDecl_iff {modules : Array Name} {owner : Name → Option ModuleIdx} {n : Name} :
    vendorDecl modules owner n = true ↔
      ∃ i, owner n = some i ∧ (`L4YAML).isPrefixOf modules[i.toNat]! := Option.any_eq_true _ _

private def auditReach (env : Environment) (inVendor : Name → Bool)
    (roots : Array Name) : CoreM NameSet := do
  let sources := vendorCSimpSources inVendor (Compiler.CSimp.ext.getState env).map.toList
  let extra := NameSet.ofList sources
  let mut pending := roots ++ sources.toArray
  let mut seen : NameSet := {}
  let mut cursor := 0
  while cursor < pending.size do
    let n := pending[cursor]!
    cursor := cursor + 1
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.find? n | throwError "YAML audit: unknown declaration {n}"
      if inVendor n || extra.contains n then
        let audit ← compiledReasons env n
        unless audit.reasons.isEmpty do
          throwError "YAML audit: unsafe or overridden parser dependency {n}: {audit.reasons}"
        if let some twin := audit.replacement then pending := pending.push twin
        let companionName := Compiler.mkUnsafeRecName n
        if (env.find? companionName).isSome then pending := pending.push companionName
      pending := pending ++ info.type.getUsedConstants
      if let some value := info.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
  return seen

#guard standardAxioms == [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let env ← getEnv
  let imported := vendorDecl env.allImportedModuleNames env.getModuleIdxFor?
  unless imported ``L4YAML.YamlValue && !imported ``Nat.add do
    throwError "audit guard: imported module ownership"
  let entry : Compiler.CSimp.Entry := ⟨`Foreign.source, `Foreign.target, `Unprefixed.proof⟩
  let other : Compiler.CSimp.Entry := ⟨`Other.source, `Other.target, `L4YAML.unrelated⟩
  let entries := [(entry.fromDeclName, entry), (other.fromDeclName, other)]
  let owner (n : Name) : Option ModuleIdx := if n == entry.thmName then some (1 : Nat) else some (0 : Nat)
  let sources := vendorCSimpSources (vendorDecl #[`Init, `L4YAML.Fixture] owner) entries
  unless sources == [entry.fromDeclName] do
    throwError "audit guard: csimp sources {sources}"
  let type := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
    (mkConst entry.fromDeclName) (mkConst entry.toDeclName)
  let c : ConstantVal := { name := entry.thmName, levelParams := [], type }
  let value := mkRawNatLit 0
  let d : DefinitionVal := { toConstantVal := c, value, hints := .opaque, safety := .safe }
  let o : OpaqueVal := { toConstantVal := c, value, isUnsafe := false }
  for info in [ConstantInfo.defnInfo d, .opaqueInfo o] do
    unless proofReasons entry info #[] == [s!"csimp {entry.thmName} is not a theorem"] do
      throwError "audit guard: csimp proof kind {info.name}"
  let proof : ConstantInfo := .thmInfo { toConstantVal := c, value }
  unless proofReasons entry proof (standardAxioms.toArray.push `Lean.ofReduceBool) ==
      [s!"csimp {entry.thmName} uses axiom {`Lean.ofReduceBool}"] do
    throwError "audit guard: csimp proof axioms"
  let p := ConstantInfo.defnInfo { d with safety := .partial }
  unless safetyReasons p false == ["partial without total companion"] && (safetyReasons p true).isEmpty do
    throwError "audit guard: partial companion"

private def rawCtorIdx (env : Environment) (ind : InductiveVal) : Except String Expr := do
  if ind.numParams != 0 || ind.numIndices != 0 then
    throw s!"{ind.name} is not a parameter-free fixture"
  let motive := Expr.lam `x (mkConst ind.name) (mkConst ``Nat) .default
  let mut value := mkApp (mkConst (mkCasesOnName ind.name) [Level.succ .zero]) motive
  value := mkApp value (.bvar 0)
  for c in ind.ctors do
    let some (.ctorInfo ci) := env.find? c | throw s!"missing constructor {c}"
    if ci.numFields != 0 then throw s!"{c} has fields"
    value := mkApp value (mkRawNatLit ci.cidx)
  return Expr.lam `x (mkConst ind.name) value .default

private def tagReader (ind : InductiveVal) : Expr :=
  let domain := mkConst ind.name
  Expr.lam `x domain (mkApp2 (mkConst objTagNat [Level.succ .zero]) domain (.bvar 0)) .default

private def litZero (ind : InductiveVal) : Expr :=
  Expr.lam `x (mkConst ind.name) (mkRawNatLit 0) .default

private def installCtorIdx (indName : Name) (kernel impl : Expr) : CoreM Unit := do
  let type := mkForall `x .default (mkConst indName) (mkConst ``Nat)
  let idx := indName.str "ctorIdx"
  let imp := idx.str "_impl"
  Lean.addDecl <| .defnDecl {
    name := idx, levelParams := [], type, value := kernel
    hints := .regular 1, safety := .safe
  }
  Lean.addDecl <| .defnDecl {
    name := imp, levelParams := [], type, value := impl
    hints := .opaque, safety := .unsafe
  }
  Lean.setImplementedBy idx imp
  match Compiler.setInlineAttribute (← getEnv) imp .alwaysInline with
  | .ok env => setEnv env
  | .error e => throwError e
  modifyEnv fun env => addProtected (addProtected env idx) imp

private def installRootTag : CoreM Unit := do
  let u : Name := `u
  let sortU := Expr.sort (Level.param u)
  let type := Expr.forallE `α sortU (Expr.forallE `x (.bvar 0) (mkConst ``Nat) .default) .implicit
  let value := Expr.lam `α sortU (Expr.lam `x (.bvar 0) (mkRawNatLit 42) .default) .implicit
  Lean.addDecl <| .defnDecl {
    name := objTagNat, levelParams := [u], type, value
    hints := .regular 1, safety := .safe
  }

end

private def returnsSort (type : Lean.Expr) : Lean.CoreM Bool :=
  Lean.Meta.MetaM.run' <| Lean.Meta.forallTelescopeReducing type fun _ body => do
    return (← Lean.Meta.whnf body).isSort

open Lean in
private def auditExportType (env : Environment) (inVendor : Name → Bool) (n : Name)
    (type : Expr) : CoreM Unit := do
  let mut typePending := type.getUsedConstants
  let mut typeSeen : NameSet := {}
  let mut typeCursor := 0
  while typeCursor < typePending.size do
    let used := typePending[typeCursor]!
    typeCursor := typeCursor + 1
    unless typeSeen.contains used do
      typeSeen := typeSeen.insert used
      if inVendor used then
        throwError "YAML audit: exported declaration {n} exposes {used}"
      if let some aliasInfo := env.find? used then
        if ← returnsSort aliasInfo.type then
          typePending := typePending ++ aliasInfo.type.getUsedConstants
          if let some value := aliasInfo.value? (allowOpaque := true) then
            typePending := typePending ++ value.getUsedConstants

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``read, ``Doc.ofNode, ``read_size, ``read_chars, ``read_conserves, ``read_structure,
      ``read_lineWork] do
    for a in ← collectAxioms n do
      unless standardAxioms.contains a do
        throwError "YAML audit: {n} depends on axiom {a}"
  let inVendor := vendorDecl env.allImportedModuleNames env.getModuleIdxFor?
  unless inVendor ``L4YAML.Scanner.scanDoubleQuoted && !inVendor ``Nat.add &&
      (vendorCSimpSources inVendor (Compiler.CSimp.ext.getState env).map.toList).contains
        ``L4YAML.Scanner.scanDoubleQuoted do
    throwError "audit guard: real audit ownership"
  discard <| auditReach env inVendor #[``read]
  for (n, info) in env.constants.toList do
    if (`MitosGate.Yaml).isPrefixOf n && !isPrivateName n then
      auditExportType env inVendor n info.type
  let refused ← try
      auditExportType env (· == `Foreign.type) `exampleExport (mkConst `Foreign.type)
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  unless refused == some "YAML audit: exported declaration exampleExport exposes Foreign.type" do
    throwError "audit guard: exported type refusal {refused}"

private unsafe def auditEvil (_ : String) : Nat := 0

@[implemented_by auditEvil] private def auditHandWritten (_ : String) : Nat := 1

set_option genCtorIdx false in
private inductive AuditProbe where
  | a
  | b

private unsafe def AuditProbe.ctorIdx._impl (_ : AuditProbe) : Nat := 0

@[implemented_by AuditProbe.ctorIdx._impl] private def AuditProbe.ctorIdx : AuditProbe → Nat
  | .a => 0
  | .b => 1

private inductive AuditOk where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditReach where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditBody where
  | a
  | b

set_option genCtorIdx false in
private inductive AuditKernel where
  | a
  | b

section
open Lean MitosGate.CtorIdx
#guard implMirrors
  (.forallE `x (mkConst ``AuditOk) (mkConst ``Nat) .default)
  (.lam `x (mkConst ``AuditOk)
    (mkApp2 (mkConst objTagNat [Level.succ .zero]) (mkConst ``AuditOk) (.bvar 0)) .default)
#guard !implMirrors
  (.forallE `x (mkConst ``AuditOk) (mkConst ``Nat) .default)
  (.lam `x (mkConst ``AuditOk) (mkRawNatLit 0) .default)
end

open Lean Elab Command in
private def elabAudit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e

open Lean Elab Command in
local elab "audit_tag_lookalike" : command => do
  unless (← getEnv).contains (.str .anonymous "getObjTagNat") do
    return
  elabAudit "set_option genCtorIdx false"
  elabAudit "private inductive AuditTag where\n  | a\n  | b"
  elabAudit "private unsafe def AuditTag.ctorIdx._impl (x : AuditTag) : Nat := getObjTagNat x"
  elabAudit "@[implemented_by AuditTag.ctorIdx._impl] private def AuditTag.ctorIdx : AuditTag → Nat\n  | .a => 0\n  | .b => 1"
  elabAudit "set_option genCtorIdx true"

audit_tag_lookalike

open Lean MitosGate.CtorIdx in
#eval show CoreM Unit from do
  let env ← getEnv
  let expect (n : Name) (want : List String) : CoreM Unit := do
    let got ← overrideReasons env n
    unless got == want do
      throwError "audit guard: {n} reasons {got}"
  expect ``L4YAML.YamlValue.ctorIdx []
  expect ``AuditOk.ctorIdx []
  expect ``auditHandWritten [s!"implemented_by {``auditEvil}"]
  expect ``AuditProbe.ctorIdx [s!"implemented_by {``AuditProbe.ctorIdx._impl}"]
  let some ind := isCtorIdxCore? env ``AuditOk.ctorIdx | throwError "audit guard: AuditOk.ctorIdx"
  let some (.defnInfo d) := env.find? ``AuditOk.ctorIdx | throwError "audit guard: AuditOk.ctorIdx"
  let ty := stripMData d.type
  unless kernelOk env ind ty (stripMData d.value) do
    throwError "audit guard: generated kernel rejected"
  unless !kernelOk env ind ty (litZero ind) do
    throwError "audit guard: literal kernel accepted"
  unless inPrelude env ``Nat.add do
    throwError "audit guard: Nat.add is not Init.Prelude"
  unless !inPrelude env ``L4YAML.ScalarStyle do
    throwError "audit guard: L4YAML.ScalarStyle is Init.Prelude"
  if inPrelude env objTagNat then
    let hits := (env.constants.toList.map Prod.fst).filter fun n =>
      (privateToUserName n).toString == "MitosGate.Yaml.AuditTag.ctorIdx"
    match hits with
    | [n] => expect n [s!"implemented_by {n.str "_impl"}"]
    | other => throwError "audit guard: tag lookalike names {other}"
    let expectNow (n : Name) (want : List String) : CoreM Unit := do
      let got ← overrideReasons (← getEnv) n
      unless got == want do
        throwError "audit guard: {n} reasons {got}"
    let forge (user : String) (badKernel badBody : Bool) : CoreM Name := do
      let some indName := (env.constants.toList.map Prod.fst).find? fun n =>
          (privateToUserName n).toString == user
        | throwError "audit guard: missing {user}"
      let some (.inductInfo info) := env.find? indName | throwError "audit guard: {user} is not inductive"
      let table ← match rawCtorIdx env info with
        | .ok v => pure v
        | .error e => throwError "audit guard: {e}"
      installCtorIdx indName (if badKernel then litZero info else table)
        (if badBody then litZero info else tagReader info)
      return indName.str "ctorIdx"
    let reach ← forge "MitosGate.Yaml.AuditReach" false false
    expectNow reach []
    let body ← forge "MitosGate.Yaml.AuditBody" false true
    expectNow body [s!"implemented_by {body.str "_impl"}"]
    let kern ← forge "MitosGate.Yaml.AuditKernel" true false
    expectNow kern [s!"implemented_by {kern.str "_impl"}"]
  else
    let saved ← getEnv
    installRootTag
    let expectNow (n : Name) (want : List String) : CoreM Unit := do
      let got ← overrideReasons (← getEnv) n
      unless got == want do
        throwError "audit guard: {n} reasons {got}"
    let some indName := (env.constants.toList.map Prod.fst).find? fun n =>
        (privateToUserName n).toString == "MitosGate.Yaml.AuditReach"
      | throwError "audit guard: missing AuditReach"
    let some (.inductInfo info) := env.find? indName | throwError "audit guard: AuditReach is not inductive"
    let table ← match rawCtorIdx env info with
      | .ok v => pure v
      | .error e => throwError "audit guard: {e}"
    installCtorIdx indName table (tagReader info)
    expectNow (indName.str "ctorIdx") [s!"implemented_by {(indName.str "ctorIdx").str "_impl"}"]
    setEnv saved
    if (← getEnv).contains objTagNat then
      throwError "audit guard: root getObjTagNat was left in the environment"

private def auditSlow (x : Nat) : Nat := x + 0

private def auditFast (x : Nat) : Nat := x

@[csimp] private theorem auditSlow_eq : @auditSlow = @auditFast := by
  funext x
  rfl

private def auditSource (_ : String) : Nat := 1

private def auditTwin (_ : String) : Nat := 1

private theorem auditSource_eq_twin : @auditSource = @auditTwin := rfl

private theorem auditSource_eq_handWritten : @auditSource = @auditHandWritten := rfl

open Lean in
#eval show CoreM Unit from do
  let saved ← getEnv
  let expect (n : Name) (want : List String) (twin : Name) : CoreM Unit := do
    let got ← compiledReasons (← getEnv) n
    unless got.reasons == want && got.replacement == some twin do
      throwError
        "audit guard: {n} csimp reasons {got.reasons} replacement {got.replacement}, want {want}"
  let forge (src twin thm : Name) : CoreM Unit :=
    modifyEnv (Compiler.CSimp.ext.addEntry · { fromDeclName := src, toDeclName := twin, thmName := thm })
  let strNat := Expr.forallE `x (mkConst ``String) (mkConst ``Nat) .default
  let one := Expr.lam `x (mkConst ``String) (mkNatLit 1) .default
  let eqOf (lhs rhs : Expr) := mkApp3 (mkConst ``Eq [Level.succ .zero]) strNat lhs rhs
  let swap := eqOf (mkConst ``auditSource) (mkConst ``auditTwin)
  let def_ (n : Name) (type value : Expr) (safety : DefinitionSafety) : CoreM Unit :=
    Lean.addDecl <| .defnDecl {
      name := n, levelParams := [], type, value, hints := .opaque, safety }
  let thm (n : Name) (type value : Expr) : CoreM Unit :=
    withOptions (·.setBool `warn.sorry false) <| Lean.addDecl <| .thmDecl {
      name := n, levelParams := [], type, value }
  let seen ← auditReach saved (· == ``auditSlow_eq) #[]
  unless seen.contains ``auditSlow && seen.contains ``auditFast do
    throwError "audit guard: vendor theorem did not reach its external source and replacement"
  let reached ← auditReach saved (· == ``auditSlow) #[``auditSlow]
  let outside ← auditReach saved (fun _ => false) #[``auditSlow]
  unless reached.contains ``auditFast && !outside.contains ``auditFast do
    throwError "audit guard: reached declaration ownership"
  expect ``auditSlow [] ``auditFast
  expect ``L4YAML.Scanner.scanDoubleQuoted [] ``L4YAML.Scanner.scanDoubleQuotedFast
  let entry : Compiler.CSimp.Entry := { fromDeclName := `f, toDeclName := `g, thmName := `t }
  let u := Level.param `u
  let v := Level.param `v
  for (lhs, rhs, want) in [(mkConst `f [u, v], mkConst `g [u, v], true),
      (mkConst `g, mkConst `g, false), (mkConst `f, mkConst `f, false),
      (mkConst `f [u], mkConst `g [v], false), (mkConst `f [.zero], mkConst `g [.zero], false),
      (mkConst `f [u, u], mkConst `g [u, u], false)] do
    unless statesSwap entry (eqOf lhs rhs) == want do
      throwError "audit guard: statesSwap of f to g gave {!want} for {lhs}.{lhs.constLevels!} = \
        {rhs}.{rhs.constLevels!}"
  forge ``auditSource ``auditTwin ``Nat.add_comm
  expect ``auditSource [s!"csimp {``Nat.add_comm} does not state @{``auditSource} = @{``auditTwin}"]
    ``auditTwin
  setEnv saved
  let unsafeEq := `MitosGate.Yaml.auditUnsafeEq
  def_ unsafeEq swap (mkConst unsafeEq) .unsafe
  forge ``auditSource ``auditTwin unsafeEq
  expect ``auditSource [s!"csimp {unsafeEq} is not a theorem"] ``auditTwin
  setEnv saved
  let unsafeTwin := `MitosGate.Yaml.auditUnsafeTwin
  let unsafeTwinEq := `MitosGate.Yaml.auditUnsafeTwinEq
  def_ unsafeTwin strNat one .unsafe
  def_ unsafeTwinEq (eqOf (mkConst ``auditSource) (mkConst unsafeTwin)) (mkConst unsafeTwinEq)
    .unsafe
  forge ``auditSource unsafeTwin unsafeTwinEq
  expect ``auditSource
    [s!"csimp {unsafeTwinEq} is not a theorem", s!"csimp replacement {unsafeTwin}: unsafe"]
    unsafeTwin
  setEnv saved
  forge ``auditSource ``auditHandWritten ``auditSource_eq_handWritten
  expect ``auditSource [s!"csimp replacement {``auditHandWritten}: implemented_by {``auditEvil}"]
    ``auditHandWritten
  setEnv saved
  let sorryEq := `MitosGate.Yaml.auditSorryEq
  let viaSorry := `MitosGate.Yaml.auditViaSorryEq
  thm sorryEq swap (mkApp2 (mkConst ``sorryAx [Level.zero]) swap (toExpr false))
  forge ``auditSource ``auditTwin sorryEq
  expect ``auditSource [s!"csimp {sorryEq} uses axiom {``sorryAx}"] ``auditTwin
  thm viaSorry swap (mkConst sorryEq)
  forge ``auditSource ``auditTwin viaSorry
  expect ``auditSource [s!"csimp {viaSorry} uses axiom {``sorryAx}"] ``auditTwin
  setEnv saved
  let missingEq := `MitosGate.Yaml.auditMissingEq
  forge ``auditSource ``auditTwin missingEq
  expect ``auditSource [s!"csimp theorem {missingEq} is missing"] ``auditTwin
  setEnv saved
  forge ``auditSource ``auditTwin ``auditSource_eq_twin
  forge ``auditTwin ``auditSource ``auditSlow_eq
  expect ``auditSource [s!"csimp replacement {``auditTwin} is itself replaced by csimp"] ``auditTwin
  setEnv saved
  let src := `L4YAML.MitosAudit.src
  let twin := `L4YAML.MitosAudit.twin
  let dep := `L4YAML.MitosAudit.dep
  let walkEq := `L4YAML.MitosAudit.src_eq_twin
  def_ dep strNat one .safe
  setImplementedBy dep ``auditEvil
  def_ twin strNat (.lam `x (mkConst ``String) (mkApp (mkConst dep) (.bvar 0)) .default) .safe
  def_ src strNat one .safe
  thm walkEq (eqOf (mkConst src) (mkConst twin))
    (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) strNat (mkConst src))
  forge src twin walkEq
  expect src [] twin
  let refused ← try
      discard <| auditReach (← getEnv) ([src, twin, dep, walkEq].contains ·) #[src]
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  match refused with
  | some msg =>
    unless msg.startsWith "YAML audit: unsafe or overridden parser dependency" &&
        (msg.splitOn s!"{dep}").length > 1 do
      throwError "audit guard: the csimp walk refused with {msg}"
  | none => throwError "audit guard: the csimp walk admitted {dep} behind {twin}"
  setEnv saved
  for n in [unsafeEq, unsafeTwin, unsafeTwinEq, sorryEq, viaSorry, src, twin, dep, walkEq] do
    if (← getEnv).contains n then
      throwError "audit guard: {n} was left in the environment"

end MitosGate.Yaml
