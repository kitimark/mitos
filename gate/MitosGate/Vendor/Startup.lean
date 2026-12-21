module

@[expose] public section

namespace MitosGate.Vendor

/-! Review exact source lines, including line numbers and mentions in comments.
This inventory supplements the separate YAML audit. It does not evaluate, import
or expand anything from the files being checked. -/

def space (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

def word (c : Char) : Bool := c.isAlphanum || c == '_'

def commands : List String :=
  ["initialize", "builtin_initialize", "syntax", "macro", "macro_rules", "elab",
    "elab_rules", "run_cmd", "#eval", "notation", "infixl", "declare_syntax_cat"]

def modifiers : List String :=
  ["public", "private", "protected", "noncomputable", "meta", "scoped", "local"]

/-- A startup command may follow modifiers or the end of a block comment. -/
def command (s : String) : Bool :=
  let cs := s.toList.dropWhile space
  let attr := String.ofList (cs.takeWhile (· != ']'))
  let words := (s.splitToList space).filter (!·.isEmpty)
  let first := ((words.dropWhile modifiers.contains).headD "").splitOn ":"
  commands.contains (first.headD "") ||
    (attr.startsWith "@[" && ["macro", "elab", "csimp"].any fun a => attr.contains a)

def anywhere : List String :=
  ["csimp", "run_elab", "run_meta", "declare_decidable_uint_quantifiers",
    "declare_decidable_int_quantifiers"]

def tokens (prev : Bool) : List Char → Bool
  | [] => false
  | c :: cs =>
    let atWord := fun (s : String) =>
      s.toList.isPrefixOf (c :: cs) && !((c :: cs).drop s.length).head?.any word
    (!prev && word c && (anywhere.any atWord ||
      ("attribute".toList.isPrefixOf (c :: cs) &&
        let rest := cs.drop 8 |>.dropWhile space
        rest.isEmpty || rest.head? == some '['))) ||
    (c == '#' && "eval".toList.isPrefixOf cs &&
      let rest := cs.drop 4
      let after := if rest.head? == some '!' then rest.tail else rest
      !after.head?.any (fun d => word d || d == '!')) ||
    tokens (word c) cs

def startup (s : String) : Bool :=
  let cs := s.toList.dropWhile space
  (s.splitOn "-/").any command || tokens false cs ||
    ["command_elab", "term_elab"].any fun key =>
      key.toList.isPrefixOf cs && (cs.drop key.length).head?.any (fun c => space c || c == ']')

/-- Filenames here omit the common namespace directory. -/
def inventory (file text : String) : List String :=
  (text.splitOn "\n").zipIdx.filterMap fun (line, i) =>
    if startup line then some s!"{file}:{i+1}:{line}" else none

def reviewed : List String :=
  (r###"CapstoneAttr.lean:46:initialize capstoneAttr : TagAttribute ←
CapstoneAttr.lean:73:elab "#capstones" : command => do
CapstoneAttr.lean:84:elab "#assert_capstone_axioms" : command => do
Init.lean:40:syntax (name := lemmaCmd) (priority := default + 1) declModifiers
Init.lean:45:@[macro lemmaCmd] meta def expandLemma : Macro := fun stx =>
Scanner/ScalarFast.lean:28:registers the `scanX` equalities with `@[csimp]`, so compiled code (the Lean
Scanner/ScalarFast.lean:30:the specification loops.  Nothing observable changes: the `csimp` lemmas are
Scanner/ScalarFast.lean:594:@[csimp] lemma scanDoubleQuoted_eq_fast : @scanDoubleQuoted = @scanDoubleQuotedFast := by
Scanner/ScalarFast.lean:599:@[csimp] lemma scanSingleQuoted_eq_fast : @scanSingleQuoted = @scanSingleQuotedFast := by
Scanner/ScalarFast.lean:605:@[csimp] lemma scanPlainScalar_eq_fast : @scanPlainScalar = @scanPlainScalarFast := by
Spec/YamlSpec.lean:93:initialize yamlSpecExt :
Spec/YamlSpec.lean:111:syntax (name := yaml_spec) "yaml_spec" str (num str)? : attr
Spec/YamlSpec.lean:114:initialize registerBuiltinAttribute {
Spec/YamlSpec.lean:137:elab "#yaml_spec_coverage" : command => do
Token/Token.lean:211:attribute [yaml_spec "5.3" 4 "c-sequence-entry"] YamlToken.blockEntry
Token/Token.lean:212:attribute [yaml_spec "5.3" 5 "c-mapping-key"] YamlToken.key
Token/Token.lean:213:attribute [yaml_spec "5.3" 6 "c-mapping-value"] YamlToken.value
Token/Token.lean:214:attribute [yaml_spec "5.3" 7 "c-collect-entry"] YamlToken.flowEntry
Token/Token.lean:215:attribute [yaml_spec "5.3" 8 "c-sequence-start"] YamlToken.flowSequenceStart
Token/Token.lean:216:attribute [yaml_spec "5.3" 9 "c-sequence-end"] YamlToken.flowSequenceEnd
Token/Token.lean:217:attribute [yaml_spec "5.3" 10 "c-mapping-start"] YamlToken.flowMappingStart
Token/Token.lean:218:attribute [yaml_spec "5.3" 11 "c-mapping-end"] YamlToken.flowMappingEnd
Token/Token.lean:220:attribute [yaml_spec "6.6" 75 "c-nb-comment-text"] YamlToken.comment
Token/Token.lean:222:attribute [yaml_spec "6.8.1" 86 "ns-yaml-directive"] YamlToken.versionDirective
Token/Token.lean:223:attribute [yaml_spec "6.8.2" 88 "ns-tag-directive"] YamlToken.tagDirective
Token/Token.lean:225:attribute [yaml_spec "6.9" 97 "c-ns-tag-property"] YamlToken.tag
Token/Token.lean:226:attribute [yaml_spec "6.9" 101 "c-ns-anchor-property"] YamlToken.anchor
Token/Token.lean:228:attribute [yaml_spec "7.1" 104 "c-ns-alias-node"] YamlToken.alias
Token/Token.lean:230:attribute [yaml_spec "7.3.1" 109 "c-double-quoted",
Token/Token.lean:236:attribute [yaml_spec "9.1.2" 203 "c-directives-end"] YamlToken.documentStart
Token/Token.lean:237:attribute [yaml_spec "9.1.2" 204 "c-document-end"] YamlToken.documentEnd"###).splitOn "\n"

end MitosGate.Vendor
