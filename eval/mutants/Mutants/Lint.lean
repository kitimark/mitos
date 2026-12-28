module

public import MitosGate.Imports
public import MitosGate.Lint
public import Mutants.Manifest
meta import MitosGate.Lint
meta import Mutants.Manifest

@[expose] public section

namespace Mutants.Lint
open Lean

inductive Kind where
  | impl
  | proofs
  | refute (holes : List (List String))
  deriving Repr, DecidableEq

def Kind.imports : Kind → List String
  | .impl => MitosGate.Imports.Layer.impl.allowed
  | .proofs => MitosGate.Imports.Layer.proofs.allowed
  | .refute _ => MitosGate.Imports.libraryRoots ++ ["Mitos.Core", "Mitos.Impl"]

def Kind.ofPath? (path : String) : Option Kind :=
  match MitosGate.Imports.layerOf ((System.FilePath.mk "core") / path) with
  | .impl => some .impl
  | .proofs => some .proofs
  | _ => none

abbrev Pos := Nat × Nat

inductive Scoped where
  | ns (name : Option (List String))
  | sec (name : Option (List String))
  | close (name : Option (List String))
  | decl (name : Option (List String))
  deriving Repr, DecidableEq

structure Source where
  unparsed   : Option (Pos × String) := none
  header     : String := ""
  keywords   : List (Pos × String) := []
  imports    : List (Pos × String × Option (List String)) := []
  commands   : List (Pos × String × String) := []
  attributes : List (Pos × String) := []
  tokens     : List (Pos × String) := []
  scopes     : List (Pos × String × Scoped) := []
  opens      : List (Pos × String × Option (List String)) := []
  deriving Repr, DecidableEq

def allowedCommands : List String :=
  [``Parser.Command.moduleDoc, ``Parser.Command.namespace, ``Parser.Command.section,
    ``Parser.Command.end, ``Parser.Command.open, ``Parser.Command.definition,
    ``Parser.Command.theorem, ``Parser.Command.abbrev, ``Parser.Command.example].map toString

def runsCodeInTerm : List String := MitosGate.Lint.runsInTerm

def commandsInTerm : List String := ["set_option", "attribute"]

def addsInstance : List String := ["deriving", "instance"]

/-- Gate 1 no longer bans these words (the owner, 8 Dec 2026), and a case's Lean text still may not
hold them. -/
def declaresOpaque : List String := ["opaque", "irreducible_def"]

def declaresNestedAbsolute : List String := ["with_decl_name"]

/-- Gate 1 judges these commands by its closed list of commands, not by word (#461), and a case's
Lean text still may not hold them. -/
def declaresCommand : List String :=
  [ "notation", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax",
    "elab", "elab_rules", "declare_syntax_cat", "binder_predicate", "initialize",
    "builtin_initialize", "export", "run_cmd", "run_elab", "run_meta", "simproc",
    "builtin_simproc", "dsimproc", "builtin_dsimproc", "simproc_decl", "builtin_simproc_decl",
    "dsimproc_decl", "builtin_dsimproc_decl", "cbv_simproc", "builtin_cbv_simproc",
    "cbv_simproc_decl", "builtin_cbv_simproc_decl", "simproc_pattern", "builtin_simproc_pattern",
    "cbv_simproc_pattern", "builtin_cbv_simproc_pattern", "set_library_suggestions",
    "register_error_explanation", "register_try?_tactic", "lrat_proof", "test_extern", "notation3",
    "name_poly_vars", "name_power_vars", "reduction_notation", "lts_transition_notation",
    "compile_inductive", "compile_def", "suppress_compilation", "unsuppress_compilation",
    "register_simp_attr", "register_label_attr", "register_option", "register_builtin_option",
    "register_linter_set", "register_grind_attr", "register_sym_simp_attr",
    "declare_aesop_rule_sets", "declare_aesop_exception", "add_aesop_rules", "declare_config_elab",
    "declare_command_config_elab", "declare_core_config_elab", "declare_term_config_elab",
    "declare_config_elab_legacy", "declare_command_config_elab_legacy", "def_eval_config_item",
    "elab_stx_quot", "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred",
    "declare_sint_simprocs", "declare_uint_simprocs" ]

def bans : List String :=
  (MitosGate.Lint.tokenComponentRules.filterMap MitosGate.Lint.Rule.tokenComponent) ++
    runsCodeInTerm ++ commandsInTerm ++ addsInstance ++ declaresOpaque ++ declaresNestedAbsolute ++
    declaresCommand

def bannedComponent (c : String) : Bool :=
  bans.contains c || bans.any fun b => c == b ++ "%"

def tokenOk (t : String) : Bool :=
  !t.startsWith "#" && (MitosGate.Lint.components t).all fun c => !bannedComponent c

theorem tokenOk_iff {t : String} :
    tokenOk t = true ↔ t.startsWith "#" = false ∧
      ∀ c ∈ MitosGate.Lint.components t, c ∉ bans ∧ ∀ b ∈ bans, c ≠ b ++ "%" := by
  simp [tokenOk, bannedComponent]

inductive Found where
  | entered (ns : List String)
  | declared (name : List String)
  | unreadable
  | unbalanced
  deriving Repr, DecidableEq

def fullName (cur : List String) : List String → List String
  | "_root_" :: rest => rest
  | n => cur ++ n

def nsScopes (cur n : List String) : List (List String) :=
  ((List.range n.length).map fun i => cur ++ n.take (i + 1)).reverse

def walk : List (List String) → List (Pos × String × Scoped) → List (Pos × String × Found)
  | _, [] => []
  | st, (p, t, c) :: cs =>
    let cur := st.headD []
    match c with
    | .ns (some n) => (p, t, .entered (cur ++ n)) :: walk (nsScopes cur n ++ st) cs
    | .sec (some n) => walk (List.replicate (max 1 n.length) cur ++ st) cs
    | .close (some n) =>
      if max 1 n.length ≤ st.length then walk (st.drop (max 1 n.length)) cs
      else (p, t, .unbalanced) :: walk [] cs
    | .decl (some n) => (p, t, .declared (fullName cur n)) :: walk st cs
    | .ns none | .sec none | .close none | .decl none => (p, t, .unreadable) :: walk st cs

def balancedFrom : Nat → List Scoped → Bool
  | _, [] => true
  | d, .ns (some n) :: cs => balancedFrom (d + n.length) cs
  | d, .sec (some n) :: cs => balancedFrom (d + max 1 n.length) cs
  | d, .close (some n) :: cs => decide (max 1 n.length ≤ d) && balancedFrom (d - max 1 n.length) cs
  | d, .decl _ :: cs => balancedFrom d cs
  | _, .ns none :: _ => false
  | _, .sec none :: _ => false
  | _, .close none :: _ => false

theorem walk_balanced : ∀ {st : List (List String)} {cs : List (Pos × String × Scoped)},
    (∀ f ∈ walk st cs, f.2.2 ≠ .unbalanced ∧ f.2.2 ≠ .unreadable) →
      balancedFrom st.length (cs.map (·.2.2)) = true
  | _, [], _ => by simp [balancedFrom]
  | st, (p, t, c) :: cs, h => by
    cases c with
    | ns n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := nsScopes (st.headD []) n ++ st) (cs := cs)
          (fun f hf => h f (by simp only [walk]; exact List.mem_cons_of_mem _ hf))
        simp only [List.length_append, nsScopes, List.length_reverse, List.length_map,
          List.length_range] at ih
        simpa [balancedFrom, Nat.add_comm] using ih
    | sec n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := List.replicate (max 1 n.length) (st.headD []) ++ st) (cs := cs)
          (fun f hf => h f (by simpa [walk] using hf))
        simp only [List.length_append, List.length_replicate] at ih
        simpa [balancedFrom, Nat.add_comm] using ih
    | close n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        by_cases hk : max 1 n.length ≤ st.length
        · have ih := walk_balanced (st := st.drop (max 1 n.length)) (cs := cs)
            (fun f hf => h f (by simpa [walk, hk] using hf))
          simp only [List.length_drop] at ih
          simp [balancedFrom, hk, ih]
        · exact absurd rfl (h (p, t, .unbalanced) (by simp [walk, hk])).1
    | decl n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := st) (cs := cs)
          (fun f hf => h f (by simp only [walk]; exact List.mem_cons_of_mem _ hf))
        simpa [balancedFrom] using ih

def strictlyUnder (pre name : List String) : Bool :=
  pre.isPrefixOf name && pre.length < name.length

def nsOk (ns : List String) : Bool :=
  ns.head? == some "Mitos" && !ns.contains "_root_"

def Kind.declOk (k : Kind) (name : List String) : Bool :=
  !name.contains "_root_" &&
    match k with
    | .impl => strictlyUnder ["Mitos", "Impl"] name
    | .refute holes => strictlyUnder ["Mitos", "Refute"] name || holes.contains name
    | .proofs => strictlyUnder ["Mitos"] name

def Kind.foundOk (k : Kind) : Found → Bool
  | .entered ns => nsOk ns
  | .declared n => k.declOk n
  | .unreadable | .unbalanced => false

def openOk : Option (List String) → Bool
  | some ns => nsOk ns
  | none => false

def foundProblem (k : Kind) (t : String) : Found → String
  | .entered ns => s!"`{t}` enters `{".".intercalate ns}`; a case may enter only namespaces under `Mitos`, which hold no scoped syntax"
  | .declared n =>
    let where_ := match k with
      | .impl => "under `Mitos.Impl`"
      | .refute _ => "under `Mitos.Refute` (or an approved definition hole)"
      | .proofs => "under `Mitos`"
    s!"`{t}` declares `{".".intercalate n}`; this file may declare names only {where_}, with no `_root_` inside"
  | .unreadable => s!"`{t}`: a name with a component that is not a plain identifier is not allowed"
  | .unbalanced => s!"`{t}` closes more scopes than are open"

def importOk (k : Kind) : Option (List String) → Bool
  | some mod => MitosGate.Lint.moduleAllowed k.imports mod
  | none => false

def shortKind (k : String) : String :=
  ((k.splitOn ".").getLast?).getD k

def tokenProblem (t : String) : String :=
  if t.startsWith "#" then s!"`{t}`: no `#` command is allowed"
  else
    let c := ((MitosGate.Lint.components t).find? bannedComponent).getD t
    s!"`{c}` is not allowed in a case's Lean text"

def moduleWords : List String := ["module", "prelude", "public", "meta", "all"]

inductive Allowed where
  | sameAsApproved (header : String) (keywords : List (Pos × String))
  | noModuleWords
  deriving Repr, DecidableEq

def Allowed.ofApproved (s : Source) : Allowed := .sameAsApproved s.header s.keywords

def Allowed.keywords : Allowed → List (Pos × String)
  | .sameAsApproved _ ks => ks
  | .noModuleWords => []

def headerProblems : Allowed → String → List (Pos × String)
  | .sameAsApproved h _, got =>
    if got == h then []
    else [((1, 1), "the header (`module`, `prelude` and the imports) is not the approved file's; a case may not change it")]
  | .noModuleWords, _ => []

def keywordProblems (allowed got : List (Pos × String)) : List (Pos × String) :=
  if got == allowed then []
  else match got.filter (!allowed.contains ·) with
    | [] => [(((allowed.find? (!got.contains ·)).map (·.1)).getD (1, 1),
        "a `module`, `prelude`, `public`, `meta` or `all` of the approved file is gone or moved; a case may not change one")]
    | x :: xs => (x :: xs).map fun (p, t) =>
        (p, s!"`{t}` is not allowed here; a case may not add or change `module`, `prelude`, `public`, `meta` or `all`")

theorem keywordProblems_eq_nil {allowed got : List (Pos × String)} :
    keywordProblems allowed got = [] ↔ got = allowed := by
  unfold keywordProblems
  split
  · rename_i h; exact ⟨fun _ => eq_of_beq h, fun _ => rfl⟩
  · rename_i h
    refine ⟨fun hn => ?_, fun he => absurd (beq_iff_eq.mpr he) h⟩
    split at hn <;> simp at hn

theorem headerProblems_eq_nil {a : Allowed} {got : String} :
    headerProblems a got = [] ↔ ∀ h ks, a = .sameAsApproved h ks → got = h := by
  cases a with
  | noModuleWords => simp [headerProblems]
  | sameAsApproved h ks =>
    have hs : (∀ h' ks', Allowed.sameAsApproved h ks = .sameAsApproved h' ks' → got = h') ↔
        got = h := ⟨fun f => f h ks rfl, fun e h' ks' he => by cases he; exact e⟩
    rw [hs]
    simp only [headerProblems]
    split
    · rename_i hg; exact ⟨fun _ => eq_of_beq hg, fun _ => rfl⟩
    · rename_i hg; exact ⟨nofun, fun he => absurd (beq_iff_eq.mpr he) hg⟩

def problems (k : Kind) (a : Allowed) (s : Source) : List (Pos × String) :=
  match s.unparsed with
  | some (p, why) => [(p, s!"Lean's parser cannot read it to the end with Init's syntax alone: {why}")]
  | none =>
    headerProblems a s.header ++ keywordProblems a.keywords s.keywords ++
    s.imports.filterMap (fun (p, t, mod) =>
      if importOk k mod then none
      else some (p, s!"import `{t}` is not allowed; imports must lie under {", ".intercalate k.imports}")) ++
    s.commands.filterMap (fun (p, head, kind) =>
      if allowedCommands.contains kind then none
      else some (p, s!"command `{head}` ({shortKind kind}) is not allowed; only imports, namespace, section, open, end and def, theorem, abbrev and example declarations")) ++
    s.attributes.map (fun (p, t) => (p, s!"attribute `{t}` is not allowed")) ++
    s.tokens.filterMap (fun (p, t) => if tokenOk t then none else some (p, tokenProblem t)) ++
    (walk [] s.scopes).filterMap (fun (p, t, f) =>
      if k.foundOk f then none else some (p, foundProblem k t f)) ++
    s.opens.filterMap (fun (p, t, ns) =>
      if openOk ns then none
      else some (p, s!"`open {t}` is not allowed; a case may open only namespaces under `Mitos`, which hold no scoped syntax"))

theorem problems_eq_nil_iff {k : Kind} {a : Allowed} {s : Source} :
    problems k a s = [] ↔
      s.unparsed = none ∧ (∀ h ks, a = .sameAsApproved h ks → s.header = h) ∧
      s.keywords = a.keywords ∧
      (∀ i ∈ s.imports, ∃ mod, i.2.2 = some mod ∧ MitosGate.Lint.moduleAllowed k.imports mod = true) ∧
      (∀ c ∈ s.commands, c.2.2 ∈ allowedCommands) ∧ s.attributes = [] ∧
      (∀ t ∈ s.tokens, tokenOk t.2 = true) ∧
      (∀ f ∈ walk [] s.scopes, k.foundOk f.2.2 = true) ∧
      ∀ o ∈ s.opens, openOk o.2.2 = true := by
  obtain ⟨u, hd, kw, is, cs, as, ts, sc, os⟩ := s
  cases u with
  | some x => simp [problems]
  | none =>
    simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff,
      ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true, true_and, headerProblems_eq_nil,
      keywordProblems_eq_nil]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨hh, hm⟩, hi⟩, hc⟩, ha⟩, ht⟩, hw⟩, ho⟩
      refine ⟨hh, hm, fun i hi' => ?_, fun c hc' => ?_, ha, fun t ht' => ?_, fun f hf => ?_,
        fun o ho' => ?_⟩
      · obtain ⟨p, t, mod⟩ := i
        have := hi _ hi'
        cases mod with
        | none => simp [importOk] at this
        | some m => exact ⟨m, rfl, by simpa [importOk] using this⟩
      · have := hc _ hc'
        simpa using this
      · have := ht _ ht'
        simpa using this
      · have := hw _ hf
        simpa using this
      · have := ho _ ho'
        simpa using this
    · rintro ⟨hh, hm, hi, hc, ha, ht, hw, ho⟩
      refine ⟨⟨⟨⟨⟨⟨⟨hh, hm⟩, fun i hi' => ?_⟩, fun c hc' => ?_⟩, ha⟩, fun t ht' => ?_⟩,
        fun f hf => ?_⟩, fun o ho' => ?_⟩
      · obtain ⟨m, hm', ha'⟩ := hi i hi'
        obtain ⟨p, t, mod⟩ := i
        simp only at hm'
        subst hm'
        simp [importOk, ha']
      · simpa using hc c hc'
      · simpa using ht t ht'
      · simpa using hw f hf
      · simpa using ho o ho'

theorem problems_nil_balanced {k : Kind} {a : Allowed} {s : Source}
    (h : problems k a s = []) : balancedFrom 0 (s.scopes.map (·.2.2)) = true := by
  have hw := (problems_eq_nil_iff.mp h).2.2.2.2.2.2.2.1
  exact walk_balanced (st := []) fun f hf => by
    have := hw f hf
    constructor <;> intro he <;> rw [he] at this <;> simp [Kind.foundOk] at this

def wordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'

def flush (cur : List Char) : List String :=
  if cur.isEmpty then [] else [String.ofList cur.reverse]

def wordsGo : List Char → List Char → List String
  | [], cur => flush cur
  | c :: cs, cur => if wordChar c then wordsGo cs (c :: cur) else flush cur ++ wordsGo cs []

def words (s : String) : List String := wordsGo s.toList []

theorem wordsGo_word {rest cur : List Char} :
    ∀ {ws : List Char}, ws.all wordChar = true → wordsGo (ws ++ rest) cur = wordsGo rest (ws.reverse ++ cur)
  | [], _ => by simp
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.cons_append, wordsGo, h.1, ite_true, List.reverse_cons, List.append_assoc]
    exact wordsGo_word h.2

theorem wordsGo_after {rest : List Char} :
    ∀ {pre cur : List Char}, pre ≠ [] → wordChar (pre.getLast?.getD 'a') = false →
      ∃ ws, wordsGo (pre ++ rest) cur = ws ++ wordsGo rest []
  | [], _, h, _ => absurd rfl h
  | [c], cur, _, hc => by
    simp only [List.getLast?_singleton, Option.getD_some] at hc
    exact ⟨flush cur, by simp [wordsGo, hc]⟩
  | c :: d :: ds, cur, _, hl => by
    have hl' : wordChar ((d :: ds).getLast?.getD 'a') = false := by
      simpa [List.getLast?_cons_cons] using hl
    by_cases hc : wordChar c = true
    · obtain ⟨ws, h⟩ := wordsGo_after (rest := rest) (pre := d :: ds) (cur := c :: cur) (by simp) hl'
      exact ⟨ws, by rw [List.cons_append, wordsGo, ite_eq_left hc]; exact h⟩
    · obtain ⟨ws, h⟩ := wordsGo_after (rest := rest) (pre := d :: ds) (cur := []) (by simp) hl'
      refine ⟨flush cur ++ ws, ?_⟩
      rw [List.cons_append, wordsGo, ite_eq_right hc, h, List.append_assoc]

theorem mem_words {pre w post : List Char} (hw : w ≠ []) (hall : w.all wordChar = true)
    (hpre : wordChar (pre.getLast?.getD ' ') = false) (hpost : wordChar (post.head?.getD ' ') = false) :
    String.ofList w ∈ wordsGo (pre ++ w ++ post) [] := by
  have hsp : wordChar ' ' = false := by decide
  have hstart : ∃ ws, wordsGo (pre ++ (w ++ post)) [] = ws ++ wordsGo (w ++ post) [] := by
    cases pre with
    | nil => exact ⟨[], rfl⟩
    | cons c cs =>
      exact wordsGo_after (by simp) (by simpa [List.getLast?_cons] using hpre)
  obtain ⟨ws, hs⟩ := hstart
  rw [List.append_assoc, hs, wordsGo_word hall, List.append_nil]
  have hflush : flush w.reverse = [String.ofList w] := by
    simp [flush, hw]
  apply List.mem_append_right
  cases post with
  | nil => rw [wordsGo, hflush]; exact List.mem_singleton_self _
  | cons c cs =>
    simp only [List.head?_cons, Option.getD_some] at hpost
    rw [wordsGo, ite_eq_right (by simp [hpost]), hflush]
    exact List.mem_append_left _ (List.mem_singleton_self _)

/-- The bans `words` can find in a case's text: those made of word characters. A ban with another
character, such as Mathlib's `eval%`, is never one word of the text, and `tokenOk` finds it in the
edited file instead. -/
def wordBans : List String :=
  bans.filter (·.toList.all wordChar)

def replaceProblems (r : String) : List String :=
  (if r.toList.contains '#' then ["`#`: no `#` command is allowed"] else []) ++
  (if (splitFirst "@[".toList r.toList).isSome then ["`@[`: no attribute is allowed"] else []) ++
  ((words r).filter (wordBans.contains ·)).map fun w => s!"`{w}` is not allowed in a case's Lean text"

set_option maxRecDepth 4096 in
theorem bans_words : ∀ b ∈ wordBans, b.toList ≠ [] ∧ b.toList.all wordChar = true := by
  decide

-- Every ban but `eval%` is a word, so the word check misses no other.
#guard bans.filter (!wordBans.contains ·) == ["eval%"]

theorem replaceProblems_banned {r : String} (h : replaceProblems r = []) :
    '#' ∉ r.toList ∧ (∀ pre post, r.toList ≠ pre ++ "@[".toList ++ post) ∧
      ∀ b ∈ wordBans, ∀ pre post, r.toList = pre ++ b.toList ++ post →
        wordChar (pre.getLast?.getD ' ') = true ∨ wordChar (post.head?.getD ' ') = true := by
  simp only [replaceProblems, List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
    List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true] at h
  obtain ⟨⟨hhash, hat⟩, hw⟩ := h
  refine ⟨by simpa using hhash, fun pre post he => ?_, fun b hb pre post he => ?_⟩
  · have := splitFirst_isSome (pat := "@[".toList) (pre := pre) (post := post) he
    rw [hat] at this
    simp at this
  · apply Classical.byContradiction
    intro hc
    simp only [not_or, Bool.not_eq_true] at hc
    obtain ⟨hne, hall⟩ := bans_words b hb
    have hmem : String.ofList b.toList ∈ words r := by
      unfold words
      rw [he]
      exact mem_words hne hall hc.1 hc.2
    simp only [String.ofList_toList] at hmem
    have := hw b hmem
    simp [hb] at this

def targets (m : Mutant) : List (String × Option Kind) :=
  (m.edits.map (·.file)).eraseDups.map fun p => (p, Kind.ofPath? p)

theorem mem_targets {m : Mutant} {e : Edit} (he : e ∈ m.edits) :
    (e.file, Kind.ofPath? e.file) ∈ targets m := by
  simp only [targets, List.mem_map]
  exact ⟨e.file, List.mem_eraseDups.mpr (List.mem_map_of_mem he), rfl⟩

/-- The path of the Lean file at `rel` under `core/` without `.lean`: Lake writes the build outputs
of `Mitos/Core/Graph.lean` as `Mitos/Core/Graph.olean`, `Mitos/Core/Graph.trace` and so on. -/
def stemOf (rel : String) : String :=
  String.ofList (rel.toList.take (rel.length - 5))

/-- The module of the Lean file at `rel` under `core/`: `Mitos/Core/Graph.lean` is
`Mitos.Core.Graph`. -/
def moduleOf (rel : String) : String :=
  (stemOf rel).replace "/" "."

/-- The approved core files that no case may edit: each Lean file outside the Impl and Proofs
import layers, where `Kind.ofPath?` is `none`. The runner builds their modules once per run, and
every workspace starts from that build. -/
def sharedSources (files : List (String × String)) : List String :=
  (files.map (·.1)).filter fun rel => rel.endsWith ".lean" && (Kind.ofPath? rel).isNone

/-- The modules of `sharedSources`. -/
def sharedModules (files : List (String × String)) : List String :=
  (sharedSources files).map moduleOf

/-- No file that a case edits is a shared source: an edited file has a kind, and a shared source
has none. -/
theorem sharedSources_not_target {files : List (String × String)} {m : Mutant} {p : String}
    {k : Kind} (ht : (p, some k) ∈ targets m) : p ∉ sharedSources files := by
  intro hp
  simp only [sharedSources, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
  simp only [targets, List.mem_map] at ht
  obtain ⟨q, _, hq⟩ := ht
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, hk⟩ := hq
  rw [hp.2.2] at hk
  cases hk

#guard stemOf "Mitos/Core/Graph.lean" == "Mitos/Core/Graph"
#guard moduleOf "Mitos/Core/Graph.lean" == "Mitos.Core.Graph"
#guard sharedModules [("Mitos/Core/Graph.lean", ""), ("Mitos/Impl/Resolve.lean", ""),
  ("Mitos/Proofs/Resolve/Basic.lean", ""), ("lakefile.toml", ""), ("Mitos/Core.lean", "")] ==
  ["Mitos.Core.Graph", "Mitos.Core"]

def syntaxEnv : IO Environment := do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot)
  importModules #[{ module := `Init }] {} (loadExts := true)

private def posOf (fm : FileMap) (stx : Syntax) : Pos :=
  let p := fm.toPosition (stx.getPos?.getD 0)
  (p.line, p.column + 1)

private def headOf (fm : FileMap) (stx : Syntax) : String :=
  ((MitosGate.Lint.tokensOf fm stx #[])[0]?.map (·.text)).getD (toString stx.getKind)

@[no_expose]
partial def keywordsOf (fm : FileMap) (stx : Syntax) (acc : Array (Pos × String)) :
    Array (Pos × String) :=
  match stx with
  | .atom _ v => if moduleWords.contains v then acc.push (posOf fm stx, v) else acc
  | .node _ _ args => args.foldl (fun a s => keywordsOf fm s a) acc
  | _ => acc

@[no_expose]
partial def attributesOf (fm : FileMap) (stx : Syntax) (acc : Array (Pos × String)) :
    Array (Pos × String) :=
  match stx with
  | .node _ k args =>
    let acc := if k == ``Parser.Term.attrInstance then acc.push (posOf fm stx, headOf fm stx) else acc
    args.foldl (fun a s => attributesOf fm s a) acc
  | _ => acc

private def partsOf (stx : Syntax) : Option (List String) :=
  match stx with
  | .ident _ _ n _ => MitosGate.Lint.plainComponents n
  | _ => none

private def optName (opt : Syntax) : Option (List String) :=
  if MitosGate.Lint.isEmptyNode opt then some []
  else if opt[0].isIdent && (opt.getNumArgs == 1 || MitosGate.Lint.isEmptyNode opt[1]) then partsOf opt[0]
  else if opt.isIdent then partsOf opt
  else none

private def scopedOf (fm : FileMap) (cmd : Syntax) : Option (String × Scoped) :=
  let k := cmd.getKind
  let text (kw : String) (stx : Syntax) : String :=
    " ".intercalate (kw :: (MitosGate.Lint.tokensOf fm stx #[]).toList.map (·.text))
  if k == ``Parser.Command.namespace then some (text "namespace" cmd[1], .ns (partsOf cmd[1]))
  else if k == ``Parser.Command.section then some (text "section" cmd[2], .sec (optName cmd[2]))
  else if k == ``Parser.Command.end then some (text "end" cmd[1], .close (optName cmd[1]))
  else if k == ``Parser.Command.declaration then
    let d := cmd[1]
    if d.getKind == ``Parser.Command.definition || d.getKind == ``Parser.Command.theorem ||
        d.getKind == ``Parser.Command.abbrev then
      some (text (headOf fm d) d[1][0], .decl (partsOf d[1][0]))
    else none
  else none

private partial def identsOf (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
  match stx with
  | .ident .. => acc.push stx
  | .node _ _ args => args.foldl (fun a s => identsOf s a) acc
  | _ => acc

@[no_expose]
partial def opensOf (fm : FileMap) (stx : Syntax) (acc : Array (Pos × String × Option (List String))) :
    Array (Pos × String × Option (List String)) :=
  match stx with
  | .node _ k args =>
    let found : Array Syntax :=
      if k == ``Parser.Command.openSimple || k == ``Parser.Command.openScoped then identsOf stx #[]
      else if k == ``Parser.Command.openOnly || k == ``Parser.Command.openHiding ||
          k == ``Parser.Command.openRenaming then #[stx[0]]
      else #[]
    let acc := found.foldl (fun a i => a.push (posOf fm i, headOf fm i, partsOf i)) acc
    args.foldl (fun a s => opensOf fm s a) acc
  | _ => acc

@[no_expose]
def read (env : Environment) (src : String) : IO Source := do
  match ← MitosGate.Lint.parse env src with
  | .error v => return { unparsed := some ((v.line, v.col), v.msg) }
  | .ok (fm, header, cmds) =>
    let mut imports := #[]
    for imp in header[2].getArgs do
      let (text, mod) := match imp[4] with
        | .ident _ _ n _ => (n.toString, MitosGate.Lint.plainComponents n)
        | stx => (toString stx, none)
      imports := imports.push (posOf fm imp, text, mod)
    let commands := cmds.map fun cmd =>
      let kind := if cmd.getKind == ``Parser.Command.declaration then cmd[1].getKind else cmd.getKind
      (posOf fm cmd, headOf fm cmd, toString kind)
    let attributes := cmds.foldl (fun a c => attributesOf fm c a) #[]
    let tokens := (cmds.foldl (fun a c => MitosGate.Lint.tokensOf fm c a)
      (MitosGate.Lint.tokensOf fm header #[])).map fun t => ((t.line, t.col), t.text)
    let scopes := cmds.filterMap fun cmd => (scopedOf fm cmd).map fun (t, c) => (posOf fm cmd, t, c)
    let opens := cmds.foldl (fun a c => opensOf fm c a) #[]
    let keywords := cmds.foldl (fun a c => keywordsOf fm c a) (keywordsOf fm header #[])
    return { header := String.Pos.Raw.extract src 0 (header.getTailPos?.getD 0),
             keywords := keywords.toList, imports := imports.toList, commands := commands.toList,
             attributes := attributes.toList, tokens := tokens.toList, scopes := scopes.toList,
             opens := opens.toList }

def render (file : String) (ps : List (Pos × String)) : List String :=
  ps.map fun ((l, c), msg) => s!"{file}:{l}:{c}: {msg}"

def check (env : Environment) (k : Kind) (a : Allowed) (file src : String) : IO (List String) := do
  return render file (problems k a (← read env src))

#guard Kind.impl.imports == MitosGate.Imports.Layer.impl.allowed
#guard Kind.proofs.imports == MitosGate.Imports.Layer.proofs.allowed
#guard (Kind.refute []).imports == MitosGate.Imports.libraryRoots ++ ["Mitos.Core", "Mitos.Impl"]
#guard Kind.ofPath? "Mitos/Impl/Rules/Resolve.lean" == some .impl
#guard Kind.ofPath? "Mitos/Proofs/Resolve/Basic.lean" == some .proofs
#guard (Kind.ofPath? "Mitos/Core/Graph.lean").isNone
#guard importOk .impl (some ["Mathlib", "Data", "List", "Defs"]) &&
  importOk .proofs (some ["Mathlib", "Data", "List", "Dedup"])
#guard !importOk .impl (some ["Mitos", "Proofs", "Resolve"]) &&
  importOk .proofs (some ["Mitos", "Proofs", "Resolve"])
#guard !importOk .proofs (some ["MitosGate", "Lint"]) && !importOk .impl (some ["MathlibX"])
#guard importOk (.refute []) (some ["Mathlib", "Data", "List", "Defs"]) &&
  !importOk (.refute []) (some ["Mitos", "Proofs"])

#guard (walk [] [((1, 1), "namespace", .ns (some ["Mitos", "Impl"])), ((2, 1), "def", .decl (some ["f"])),
    ((3, 1), "section", .sec (some [])), ((4, 1), "def", .decl (some ["Refute", "g"])),
    ((5, 1), "end", .close (some [])), ((6, 1), "end", .close (some ["Impl"])),
    ((7, 1), "def", .decl (some ["h"])), ((8, 1), "end", .close (some ["Mitos"])),
    ((9, 1), "def", .decl (some ["Mitos", "Refute", "Mitos", "Spec", "X"])),
    ((10, 1), "def", .decl (some ["_root_", "Mitos", "Impl", "k"])),
    ((11, 1), "end", .close (some []))]).map (·.2.2) =
  [.entered ["Mitos", "Impl"], .declared ["Mitos", "Impl", "f"], .declared ["Mitos", "Impl", "Refute", "g"],
    .declared ["Mitos", "h"], .declared ["Mitos", "Refute", "Mitos", "Spec", "X"],
    .declared ["Mitos", "Impl", "k"], .unbalanced]
#guard (walk [] [((1, 1), "namespace", .ns (some ["Mitos"])), ((2, 1), "namespace", .ns (some ["Impl"])),
    ((3, 1), "def", .decl (some ["_root_", "Mitos", "Refute", "x"])), ((4, 1), "end", .close (some ["Mitos", "Impl"])),
    ((5, 1), "namespace", .ns none)]).map (·.2.2) =
  [.entered ["Mitos"], .entered ["Mitos", "Impl"], .declared ["Mitos", "Refute", "x"], .unreadable]
#guard balancedFrom 0 [.close (some [])] == false
#guard balancedFrom 0 [.ns (some ["Mitos", "Refute"]), .sec (some []), .close (some []),
  .close (some ["Mitos", "Refute"]), .decl (some ["x"])]
#guard !balancedFrom 0 [.ns (some ["Mitos"]), .close (some ["Mitos"]), .close (some [])]
#guard [Scoped.ns none, .sec none, .close none].all fun c => !balancedFrom 1 [c]
#guard Kind.impl.declOk ["Mitos", "Impl", "resolve"] && !Kind.impl.declOk ["Mitos", "Impl"] &&
  !Kind.impl.declOk ["Mitos", "Refute", "Mitos", "Spec", "X"] && !Kind.impl.declOk ["Mitos", "Mitos", "Impl", "resolve"] &&
  !Kind.impl.declOk ["Mitos", "Impl", "_root_", "x"]
#guard (Kind.refute [["Mitos", "Impl", "resolve"]]).declOk ["Mitos", "Impl", "resolve"] &&
  (Kind.refute [["Mitos", "Impl", "resolve"]]).declOk ["Mitos", "Refute", "Impl", "resolve"] &&
  !(Kind.refute [["Mitos", "Impl", "resolve"]]).declOk ["Mitos", "Impl", "helper"]
#guard Kind.proofs.declOk ["Mitos", "Impl", "resolve"] && !Kind.proofs.declOk ["Int", "x"]
#guard nsOk ["Mitos", "Impl"] && !nsOk ["Int"] && !nsOk ["Mitos", "_root_"] && !nsOk []
#guard tokenOk "Mitos.Impl.Rules.resolve" && tokenOk "decl_name%" && !tokenOk "with_decl_name%" &&
  !tokenOk "with_decl_name" && !tokenOk "macro_rules" && !tokenOk "Mitos.deriving" &&
  !tokenOk "include_str"
#guard replaceProblems "def a := with_decl_name% N (let rec x := 0; 0)" ==
  ["`with_decl_name` is not allowed in a case's Lean text"]
#guard keywordProblems [((1, 1), "module"), ((3, 1), "public")] [((1, 1), "module"), ((3, 1), "public")] == []
#guard (keywordProblems [((1, 1), "module"), ((3, 1), "public")]
    [((1, 1), "module"), ((3, 1), "public"), ((3, 8), "meta")]).map (·.1) == [(3, 8)]
#guard (keywordProblems [((1, 1), "module"), ((3, 1), "public"), ((5, 11), "public")]
    [((1, 1), "module"), ((3, 1), "public")]).map (·.1) == [(5, 11)]
#guard (keywordProblems [((1, 1), "module"), ((5, 11), "public")]
    [((1, 1), "module"), ((5, 1), "public")]).map (·.1) == [(5, 1)]
#guard (keywordProblems [] [((1, 1), "module")]).length == 1
#guard headerProblems .noModuleWords "import Mitos.Core" == [] &&
  headerProblems (.sameAsApproved "module" []) "module" == []
#guard (headerProblems (.sameAsApproved "module\n\npublic import Mitos.Core.Spec" [])
    "module\n\npublic import Mitos.Core.Spec\nimport Mathlib.Data.List.Basic").length == 1

end Mutants.Lint
