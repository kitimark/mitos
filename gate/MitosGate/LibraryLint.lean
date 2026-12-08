import Lean
import MitosGate.LibraryPolicy
import MitosGate.Util

/-! The facts the library policy is checked against, and the pin that records them
(`gate/library-pin.txt`).

The pin is written in a clean `lean` process (`gate/LibraryPin.lean`), because attributes, options
and deriving handlers live in tables of the process, and the gate links the libraries, so its own
tables hold the libraries' entries before `main` runs. So this file and what it imports stay
library-free. -/

namespace MitosGate.LibraryLint
open Lean

/-- The toolchain's environment (`Init` and `Std`), and that environment with the prelude's
imports added. -/
structure Envs where
  base : Environment
  lib  : Environment

def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

def fromToolchain (m : Name) : Bool := toolchainRoots.contains m.getRoot

def baseImports : Array Import := #[{ module := `Init }, { module := `Std }]

def libImports : Array Import :=
  baseImports ++ (LibraryPolicy.preludeImports.map fun m => { module := m }).toArray

/-- Imports `mods` as gate 1 does (`Lint.syntaxEnv`): with initializers enabled, so library code
that registers an attribute, an option or a deriving handler runs, as it does in `lean`. -/
def load (mods : Array Import) : IO Environment := do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot)
  importModules mods {} (loadExts := true)

/-- The names a process holds in its tables, read through `env` for attributes. -/
structure Tables where
  attrs   : Array Name
  options : Array Name
  derive  : Array (Name × Nat)

def sortNames (ns : Array Name) : Array Name := ns.qsort (·.toString < ·.toString)

def Tables.read (env : Environment) : IO Tables := do
  let attrs := (attributeExtension.getState env).map.fold (init := #[]) fun a n _ => a.push n
  let options := (← getOptionDecls).foldl (init := #[]) fun a n _ => a.push n
  let derive := (← Elab.derivingHandlersRef.get).foldl (init := #[]) fun a n hs => a.push (n, hs.length)
  return { attrs := sortNames attrs, options := sortNames options,
           derive := derive.qsort (·.1.toString < ·.1.toString) }

/-- A library macro or elaborator: an entry of one of the tables Lean's elaborators look up by the
syntax kind they elaborate. -/
structure Hook where
  table     : String
  kind      : Name
  decl      : Name
  «module»  : Name
  scope     : Option Name
  toolchain : Bool

def Hook.line (h : Hook) : String :=
  let on := if h.toolchain then "toolchain" else "library"
  let scope := match h.scope with | some ns => s!" scoped {ns}" | none => ""
  s!"hook {on} {h.table} {h.kind} {h.decl} {h.module}{scope}"

def entriesOf {γ} (table : String) (attr : KeyedDeclsAttribute γ) (env : Environment)
    (toolchainKind : Name → Bool) : Array Hook := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if fromToolchain m then continue
    for e in attr.ext.ext.getModuleEntries env i do
      let (scope, o) := match e with
        | .global o => (none, o)
        | .scoped ns o => (some ns, o)
      out := out.push { table, kind := o.key, decl := o.declName, «module» := m, scope,
                        toolchain := toolchainKind o.key }
  return out

/-- Every library entry of the tables a judged file's syntax is dispatched through: macros, and
the term, command, tactic, `do`-element, `try?`, `grind` and quotation-precheck elaborators. -/
def hooksOf (envs : Envs) : Array Hook :=
  let tk := Parser.isValidSyntaxNodeKind envs.base
  let env := envs.lib
  entriesOf "macro" Elab.macroAttribute env tk ++
  entriesOf "term_elab" Elab.Term.termElabAttribute env tk ++
  entriesOf "command_elab" Elab.Command.commandElabAttribute env tk ++
  entriesOf "tactic" Elab.Tactic.tacticElabAttribute env tk ++
  entriesOf "doElem_elab" Elab.Do.doElemElabAttribute env tk ++
  entriesOf "doElem_control_info" Elab.Do.controlInfoElemAttribute env tk ++
  entriesOf "try_tactic" Elab.Tactic.Try.tryTacticElabAttribute env tk ++
  entriesOf "grind_tactic" Elab.Tactic.Grind.grindTacElabAttribute env tk ++
  entriesOf "sym_simproc" Elab.Tactic.Grind.symSimprocElabAttribute env tk ++
  entriesOf "sym_dsimproc" Elab.Tactic.Grind.symDSimprocElabAttribute env tk ++
  entriesOf "sym_discharger" Elab.Tactic.Grind.symDischargerElabAttribute env tk ++
  entriesOf "quot_precheck" Elab.Term.Quotation.precheckAttribute env tk ++
  entriesOf "inductive_elab" Elab.Command.inductiveElabAttr env tk

def digestLine (label : String) (items : Array String) : IO String := do
  let sorted := items.qsort (· < ·)
  return s!"{label} {sorted.size} {← sha256 (String.join (sorted.toList.map (· ++ "\n")))}"

/-- The lines the pin holds that depend only on the environments: the modules the prelude loads,
the toolchain's syntax kinds and tokens, and the library hooks. A process that links a library
must compute them as the clean process does, or a library entry leaked into the tables an
environment is built from. -/
def localLines (envs : Envs) : IO (Array String) := do
  let kinds := (Parser.getSyntaxNodeKinds envs.base).toArray.map toString
  let tokens := (Parser.getTokenTable envs.base).values
  let hooks := (hooksOf envs).map Hook.line
  return #[s!"modules {envs.lib.header.moduleNames.size}", ← digestLine "base-kinds" kinds,
    ← digestLine "base-tokens" tokens] ++ hooks.qsort (· < ·)

def header : String :=
  "# The library pin. Generated by `lake exe mitos-gate libraries --write` in a clean `lean`\n" ++
  "# process; do not edit. `mitos-gate libraries --check` regenerates it and compares.\n"

/-- The pin, from the clean process: the toolchain and manifest it was written for, the prelude,
the toolchain's own attributes, deriving classes and options, what the prelude adds to them, and
`localLines`. -/
def generatePin (toolchain manifest : String) : IO String := do
  let base ← load baseImports
  let own ← Tables.read base
  let lib ← load libImports
  let all ← Tables.read lib
  let added := all.attrs.filter (!own.attrs.contains ·)
  let derived := all.derive.filter (!own.derive.contains ·)
  let options := all.options.filter (!own.options.contains ·)
  let lines :=
    #[s!"toolchain {toolchain}", s!"manifest {manifest}"] ++
    (LibraryPolicy.preludeImports.map (s!"prelude {·}")).toArray ++
    own.attrs.map (s!"attr {·}") ++ own.derive.map (fun (c, n) => s!"derive {c} {n}") ++
    own.options.map (s!"option {·}") ++
    added.map (s!"lib-attr {·}") ++ derived.map (fun (c, n) => s!"lib-derive {c} {n}") ++
    #[s!"lib-options {options.size}"] ++ (← localLines ⟨base, lib⟩)
  return header ++ String.join (lines.toList.map (· ++ "\n"))

/-- The pin as lines, comments and blank lines dropped. -/
structure Pin where
  lines : Array String

def Pin.parse (text : String) : Pin :=
  ⟨((text.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#").toArray⟩

def Pin.field (p : Pin) (key : String) : Option String :=
  (p.lines.find? (·.startsWith (key ++ " "))).map (·.drop (key.length + 1) |>.toString)

def Pin.withPrefix (p : Pin) (pre : String) : Array String := p.lines.filter (·.startsWith pre)

def pinFile : System.FilePath := "gate" / "library-pin.txt"

/-- The declaration a `hook` line names, and whether it is on a toolchain kind. -/
def hookDecl (line : String) : Option (Bool × Name) :=
  match line.splitOn " " with
  | "hook" :: on :: _ :: _ :: decl :: _ => some (on == "toolchain", decl.toName)
  | _ => none

/-- The declarations of the pin's library hooks on toolchain kinds, each with its line. -/
def toolchainHooks (pin : Pin) : List (Name × String) :=
  pin.lines.toList.filterMap fun l =>
    match hookDecl l with
    | some (true, d) => some (d, l)
    | _ => none

/-- What `hooks` leaves out or names in vain: each library hook on a toolchain kind in the pin must
be in `hooks`, and each entry of `hooks` must be such a hook. -/
def policyProblems (hooks : List LibraryPolicy.Reviewed) (pin : Pin) : List String :=
  (toolchainHooks pin).filterMap (fun (d, l) =>
    if d ∈ hooks.map (·.name) then none
    else some s!"unlisted library handler on a toolchain kind: {l}") ++
  hooks.filterMap fun r =>
    if (toolchainHooks pin).any (fun p => decide (p.1 = r.name)) then none
    else some s!"stale entry of hooks: {r.name} is no library handler on a toolchain kind"

theorem policyProblems_eq_nil {hooks : List LibraryPolicy.Reviewed} {pin : Pin} :
    policyProblems hooks pin = [] ↔
      (∀ p ∈ toolchainHooks pin, p.1 ∈ hooks.map (·.name)) ∧
      ∀ r ∈ hooks, ∃ p ∈ toolchainHooks pin, p.1 = r.name := by
  simp only [policyProblems, List.append_eq_nil_iff, List.filterMap_eq_nil_iff, Prod.forall]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun d l m => ?_, fun r m => ?_⟩
    · have := h₁ d l m
      split at this <;> simp_all
    · have := h₂ r m
      by_cases h : (toolchainHooks pin).any (fun p => decide (p.1 = r.name)) = true
      · obtain ⟨p, hp, e⟩ := List.any_eq_true.mp h
        exact ⟨p, hp, of_decide_eq_true e⟩
      · simp [h] at this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun d l m => by simp [h₁ d l m], fun r m => ?_⟩
    obtain ⟨p, hm, e⟩ := h₂ r m
    have : (toolchainHooks pin).any (fun p => decide (p.1 = r.name)) = true :=
      List.any_eq_true.mpr ⟨p, hm, decide_eq_true e⟩
    simp [this]

/-- The lines one list holds and the other does not, marked `-` and `+`. -/
def diffLines (was now : List String) : List String :=
  was.filterMap (fun l => if l ∈ now then none else some s!"- {l}") ++
    now.filterMap (fun l => if l ∈ was then none else some s!"+ {l}")

theorem diffLines_eq_nil {was now : List String} :
    diffLines was now = [] ↔ (∀ l ∈ was, l ∈ now) ∧ ∀ l ∈ now, l ∈ was := by
  simp only [diffLines, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun l m => by have := h₁ l m; split at this <;> simp_all,
      fun l m => by have := h₂ l m; split at this <;> simp_all⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun l m => by simp [h₁ l m], fun l m => by simp [h₂ l m]⟩

#guard hookDecl "hook toolchain tactic Lean.calcTactic A.b Mathlib.X" == some (true, `A.b)
#guard hookDecl "hook library macro K A.b Mathlib.X scoped Qq" == some (false, `A.b)
#guard hookDecl "modules 3" == none

/-- A pin that holds a toolchain hook for each declaration in `ds`. -/
def pinOf (ds : List Name) : Pin :=
  ⟨(ds.map fun d => s!"hook toolchain tactic Lean.calcTactic {d} Mathlib.X").toArray⟩

#guard policyProblems LibraryPolicy.hooks (pinOf (LibraryPolicy.hooks.map (·.name))) == []
#guard policyProblems LibraryPolicy.hooks.tail (pinOf (LibraryPolicy.hooks.map (·.name))) ==
  (pinOf (LibraryPolicy.hooks.take 1 |>.map (·.name))).lines.toList.map
    ("unlisted library handler on a toolchain kind: " ++ ·)
#guard policyProblems [⟨`A.b, ""⟩] (pinOf []) ==
  ["stale entry of hooks: A.b is no library handler on a toolchain kind"]
#guard policyProblems [] ⟨#["hook library macro K A.b Mathlib.X"]⟩ == []
#guard policyProblems [⟨`A.b, ""⟩] ⟨#["hook library macro K A.b Mathlib.X"]⟩ ==
  ["stale entry of hooks: A.b is no library handler on a toolchain kind"]
#guard diffLines ["a", "b"] ["b", "c"] == ["- a", "+ c"]

#eval show CoreM Unit from do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``policyProblems_eq_nil, ``diffLines_eq_nil, ``Imports.no_layer_admits_prelude] do
    for a in ← collectAxioms n do
      unless standard.contains a do throwError "{n} depends on the axiom {a}"

end MitosGate.LibraryLint
