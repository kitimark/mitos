module

public import Lean.Meta.AppBuilder
public import MitosGate.Lint
public import Mutants.CrossCheck
meta import MitosGate.Lint
meta import Mutants.CrossCheck

@[expose] public section

namespace Mutants.Output

open Lean CrossCheck

structure Cmd where
  line : Nat
  col  : Nat
  kind : String
  text : String
  deriving DecidableEq, Repr

def moduleDocKind : String := toString ``Parser.Command.moduleDoc
def declKind : String := toString ``Parser.Command.declaration

def declLinesFrom : Nat → List Line → List (Nat × String)
  | _, [] => []
  | k, .thm _ _ t :: ls => (k, t) :: declLinesFrom (k + 1) ls
  | k, .hole t :: ls => (k, t) :: declLinesFrom (k + 1) ls
  | k, _ :: ls => declLinesFrom (k + 1) ls

def declLines (ls : List Line) : List (Nat × String) := declLinesFrom 1 ls

def Cmd.isLine (c : Cmd) (l : Nat × String) : Bool :=
  c.kind == declKind && c.line == l.1 && c.col == 0 && c.text == l.2

def sectionKind : String := toString ``Parser.Command.section

def linesFrom (f : Line → Option String) : Nat → List Line → List (Nat × String)
  | _, [] => []
  | k, x :: ls => match f x with
    | some t => (k, t) :: linesFrom f (k + 1) ls
    | none => linesFrom f (k + 1) ls

theorem mem_linesFrom {f : Line → Option String} {l : Nat × String} : ∀ {k : Nat} {ls : List Line},
    l ∈ linesFrom f k ls ↔ ∃ i x t, ls[i]? = some x ∧ f x = some t ∧ l = (k + i, t)
  | _, [] => by simp [linesFrom]
  | k, x :: ls => by
    have ih := @mem_linesFrom f l (k + 1) ls
    have shift : ∀ {i : Nat}, k + 1 + i = k + (i + 1) := by omega
    constructor
    · intro hl
      simp only [linesFrom] at hl
      split at hl
      · rename_i t ht
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨0, x, t, rfl, ht, by simp⟩
        · obtain ⟨i, y, t', hi, hy, he⟩ := ih.mp hl
          exact ⟨i + 1, y, t', by simpa using hi, hy, by rw [he, shift]⟩
      · obtain ⟨i, y, t', hi, hy, he⟩ := ih.mp hl
        exact ⟨i + 1, y, t', by simpa using hi, hy, by rw [he, shift]⟩
    · rintro ⟨i, y, t, hi, hy, rfl⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [linesFrom, hy]
      | succ i =>
        have := ih.mpr ⟨i, y, t, by simpa using hi, hy, by rw [shift]⟩
        simp only [linesFrom]
        split <;> simp [this]

def headerText : Line → Option String
  | .moduleHeader t | .publicImport t => some t
  | _ => none

def sectionText : Line → Option String
  | .publicSection t => some t
  | _ => none

def headerLines (ls : List Line) : List (Nat × String) := linesFrom headerText 1 ls

def secLines (ls : List Line) : List (Nat × String) := linesFrom sectionText 1 ls

def Cmd.isSec (c : Cmd) (l : Nat × String) : Bool :=
  c.kind == sectionKind && c.line == l.1 && c.col == 0 && c.text == l.2

inductive ParseProblem where
  | command (c : Cmd)
  | missing (line : Nat) (text : String)
  | header (read lean : List (Nat × String))
  | imports (read lean : List String)
  deriving DecidableEq, Repr

def parseProblems (ls : List Line) (leanHeaderButPlainImports : List (Nat × String))
    (imps : List String) (cmds : List Cmd) : List ParseProblem :=
  let dl := declLines ls
  let sl := secLines ls
  (cmds.filter fun c => !(c.kind == moduleDocKind || dl.any c.isLine || sl.any c.isSec)).map .command ++
    (dl.filter fun l => !cmds.any (·.isLine l)).map (fun l => .missing l.1 l.2) ++
    (sl.filter fun l => !cmds.any (·.isSec l)).map (fun l => .missing l.1 l.2) ++
    (if leanHeaderButPlainImports == headerLines ls then []
      else [.header (headerLines ls) leanHeaderButPlainImports]) ++
    (if imps == importNames ls then [] else [.imports (importNames ls) imps])

theorem parseProblems_nil {ls : List Line} {leanHeaderButPlainImports : List (Nat × String)}
    {imps : List String} {cmds : List Cmd}
    (h : parseProblems ls leanHeaderButPlainImports imps cmds = []) :
    (∀ c ∈ cmds, c.kind = moduleDocKind ∨ (∃ l ∈ declLines ls, c.isLine l = true) ∨
        ∃ l ∈ secLines ls, c.isSec l = true) ∧
      (∀ l ∈ declLines ls, ∃ c ∈ cmds, c.isLine l = true) ∧
      (∀ l ∈ secLines ls, ∃ c ∈ cmds, c.isSec l = true) ∧
      leanHeaderButPlainImports = headerLines ls ∧ imps = importNames ls := by
  unfold parseProblems at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun c hc => ?_, fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · have := h1 c hc
    cases hk : c.kind == moduleDocKind
    · cases ha : (declLines ls).any c.isLine
      · cases hs : (secLines ls).any c.isSec
        · simp [hk, ha, hs] at this
        · exact .inr (.inr (List.any_eq_true.mp hs))
      · exact .inr (.inl (List.any_eq_true.mp ha))
    · exact .inl (by simpa using hk)
  · have := h2 l hl
    cases ha : cmds.any (·.isLine l)
    · simp [ha] at this
    · exact List.any_eq_true.mp ha
  · have := h3 l hl
    cases ha : cmds.any (·.isSec l)
    · simp [ha] at this
    · exact List.any_eq_true.mp ha
  · split at h4
    · rename_i hi; exact eq_of_beq hi
    · simp at h4
  · split at h5
    · rename_i hi; exact eq_of_beq hi
    · simp at h5

theorem mem_declLinesFrom {l : Nat × String} : ∀ {k : Nat} {ls : List Line},
    l ∈ declLinesFrom k ls ↔ ∃ i t, ((∃ n s, ls[i]? = some (.thm n s t)) ∨ ls[i]? = some (.hole t)) ∧
      l = (k + i, t)
  | _, [] => by simp [declLinesFrom]
  | k, x :: ls => by
    have ih := @mem_declLinesFrom l (k + 1) ls
    have shift : ∀ {i : Nat}, k + 1 + i = k + (i + 1) := by omega
    constructor
    · intro hl
      cases x with
      | thm n s t =>
        simp only [declLinesFrom, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨0, t, .inl ⟨n, s, rfl⟩, by simp⟩
        · obtain ⟨i, t', hi, he⟩ := ih.mp hl
          exact ⟨i + 1, t', by simpa using hi, by rw [he, shift]⟩
      | hole t =>
        simp only [declLinesFrom, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨0, t, .inr rfl, by simp⟩
        · obtain ⟨i, t', hi, he⟩ := ih.mp hl
          exact ⟨i + 1, t', by simpa using hi, by rw [he, shift]⟩
      | imp t | keep t | moduleHeader t | publicImport t | publicSection t =>
        obtain ⟨i, t', hi, he⟩ := ih.mp hl
        exact ⟨i + 1, t', by simpa using hi, by rw [he, shift]⟩
    · rintro ⟨i, t, hi, rfl⟩
      cases i with
      | zero =>
        rcases hi with ⟨n, s, hx⟩ | hx <;>
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; simp [declLinesFrom]
      | succ i =>
        have := ih.mpr ⟨i, t, by simpa using hi, by rw [shift]⟩
        cases x <;> simp [declLinesFrom, this]

inductive Want where
  | negated (n : String)
  | holes (defs : List String)
  deriving DecidableEq, Repr

structure Gen where
  what    : String
  text    : String
  wants   : List (String × Want)
  imports : List String
  deriving Repr

def refutationNames (defs ts : List String) : List String :=
  (if defs.isEmpty then [] else [holesName]) ++ ts.map ("Mitos.Refute." ++ ·)

def refutationGen (impls defs : List String) (ls : List Line) (ts : List String) :
    Except String Gen := do
  let out ← refutation impls defs ls ts
  return { what := s!"the refutation Challenge for {ts}", text := "\n".intercalate out,
           wants := (if defs.isEmpty then [] else [(holesName, .holes defs)]) ++
             ts.map fun n => ("Mitos.Refute." ++ n, .negated n),
           imports := impls ++ importNames ls }

theorem refutationGen_names {impls defs : List String} {ls : List Line} {ts : List String} {g : Gen}
    (h : refutationGen impls defs ls ts = .ok g) : g.wants.map (·.1) = refutationNames defs ts := by
  unfold refutationGen at h
  cases hr : refutation impls defs ls ts with
  | error e => simp [hr, bind, Except.bind] at h
  | ok out =>
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold refutationNames
    split <;> simp [Function.comp_def]

inductive OutProblem where
  | missing (name : String)
  | notTheorem (name : String)
  | differs (name : String)
  | extra (name : String)
  | imports (want lean : List String)
  deriving DecidableEq, Repr

def outProblems {α : Type} (same : α → α → Bool) (want : List (String × α))
    (wantImps imps : List String) (found : List (String × Option α)) : List OutProblem :=
  let ri := "Init" :: wantImps
  want.filterMap (fun (n, t) => match found.lookup n with
      | none => some (.missing n)
      | some none => some (.notTheorem n)
      | some (some t') => if same t t' then none else some (.differs n)) ++
    (found.filter fun f => !want.any (·.1 == f.1)).map (.extra ·.1) ++
    (if imps.all ri.contains && ri.all imps.contains then [] else [.imports ri imps])

theorem outProblems_nil {α : Type} {same : α → α → Bool} {want : List (String × α)}
    {wantImps imps : List String} {found : List (String × Option α)}
    (h : outProblems same want wantImps imps found = []) :
    (∀ n t, (n, t) ∈ want → ∃ t', found.lookup n = some (some t') ∧ same t t' = true) ∧
      (∀ f ∈ found, ∃ t, (f.1, t) ∈ want) ∧ ∀ m, m ∈ imps ↔ m ∈ "Init" :: wantImps := by
  unfold outProblems at h
  simp only [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun n t hn => ?_, fun f hf => ?_, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have := h1 (n, t) hn
    revert this
    cases hl : found.lookup n with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some t' => intro hx; exact ⟨t', rfl, by simpa using hx⟩
  · have := h2 f hf
    cases ha : want.any (·.1 == f.1)
    · simp [ha] at this
    · obtain ⟨⟨n, t⟩, hm, he⟩ := List.any_eq_true.mp ha
      have he' : n = f.1 := by simpa using he
      exact ⟨t, he' ▸ hm⟩
  · split at h3
    · rename_i hi
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hi
      exact hi.1 m hm
    · simp at h3
  · split at h3
    · rename_i hi
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hi
      exact hi.2 m hm
    · simp at h3

def normLevels (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const n (ls.map Level.normalize))
    | .sort l => some (.sort l.normalize)
    | _ => none

def sameType (a b : Expr) : Bool := Expr.eqv (normLevels a) (normLevels b)

/-- What a module's own record imports and declares, each theorem with its type. -/
def theoremsOf (md : ModuleData) : List String × List (String × Option Expr) :=
  (md.imports.toList.map (·.module.toString), md.constants.toList.map fun c =>
    (c.name.toString, match c with
      | .thmInfo t => if t.levelParams.isEmpty then some t.type else none
      | _ => none))

def builtTheorems (env : Environment) (m : Name) : Option (List String × List (String × Option Expr)) := do
  let i ← env.header.moduleNames.idxOf? m
  let md ← env.header.moduleData[i]?
  return theoremsOf md

/-- The record that `importModules #[m]` puts in `header.moduleData` for `m`, read without importing
what `m` imports: the private part of a module-system file, else the only part. The mapped region is
never freed, so the result may outlive the call. Only the small generated modules are read this way. -/
def readOwnData (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let priv := OLeanLevel.private.adjustFileName file
  let files := if ← priv.pathExists then #[file, OLeanLevel.server.adjustFileName file, priv] else #[file]
  let parts ← readModuleDataParts files
  let some (md, _) := parts.back? | throw <| IO.userError s!"{m}: no module data"
  unless md.isModule == (files.size == 3) do
    throw <| IO.userError s!"{m}: its .olean parts do not fit its header"
  return md

def approvedType (env : Environment) (m : Name) (n : String) : Except String Expr := do
  let some (_, cs) := builtTheorems env m | throw s!"{m} is not in its own environment"
  match cs.lookup ("Mitos.Proofs." ++ n) with
  | some (some t) => return t
  | some none => throw s!"the approved Challenge declares Mitos.Proofs.{n}, but not as a theorem without universe parameters"
  | none => throw s!"the approved Challenge as Lean built it declares no Mitos.Proofs.{n}"

def holesType (defs : List String) : MetaM Expr := do
  let cs ← defs.mapM fun d => do
    let n := d.toName
    let some c := (← getEnv).find? n | throwError "the approved Challenge has no definition hole {n}"
    unless c.levelParams.isEmpty do throwError "the definition hole {n} has universe parameters"
    pure (mkConst n)
  match cs.reverse with
  | [] => throwError "no definition holes"
  | c :: rest =>
    let t ← rest.foldlM (fun acc x => Meta.mkAppM ``Prod.mk #[x, acc]) c
    Meta.mkEq t t

def wantTypes (env : Environment) (m : Name) (wants : List (String × Want)) :
    IO (Except String (List (String × Expr))) := do
  let mut out := #[]
  for (n, w) in wants do
    let t ← match w with
      | .negated a => pure ((approvedType env m a).map mkNot)
      | .holes defs =>
        try
          let (t, _) ← (holesType defs).toIO { fileName := "<output check>", fileMap := default }
            { env }
          pure (.ok t)
        catch e => pure (.error s!"cannot state {n}: {e}")
    match t with
    | .ok t => out := out.push (n, t)
    | .error e => return .error e
  return .ok out.toList

def readParse (env : Environment) (src : String) :
    IO (Except String (List (Nat × String) × List String × List Cmd)) := do
  if let p :: ps := tokenProblems (Parser.getTokenTable env).values.toList then
    return .error s!"its token table breaks the line reader's assumptions: {"; ".intercalate (p :: ps)}"
  match ← MitosGate.Lint.parse env src with
  | .error v => return .error s!"line {v.line}, column {v.col}: {v.msg}"
  | .ok (fm, header, cmds) =>
    let empty := MitosGate.Lint.isEmptyNode
    let item (stx : Syntax) : Nat × String :=
      let start := stx.getPos?.getD 0
      ((fm.toPosition start).line, String.Pos.Raw.extract src start (stx.getTailPos?.getD start))
    let mut hdr := #[]
    if !empty header[0] then hdr := hdr.push (item header[0])
    if !empty header[1] then hdr := hdr.push (item header[1])
    let mut imps := #[]
    for imp in header[2].getArgs do
      unless empty imp[0] && empty imp[1] && empty imp[3] do
        hdr := hdr.push (item imp)
      imps := imps.push (match imp[4] with | .ident _ _ n _ => n.toString | stx => toString stx)
    let cs := cmds.toList.map fun cmd =>
      let start := cmd.getPos?.getD 0
      let p := fm.toPosition start
      { line := p.line, col := p.column, kind := toString cmd.getKind,
        text := String.Pos.Raw.extract src start (cmd.getTailPos?.getD start) : Cmd }
    return .ok (hdr.toList, imps.toList, cs)

def parseEnv (mods : List String) : IO Environment := do
  unsafe enableInitializersExecution
  importModules (mods.map fun m => ({ module := m.toName } : Import)).toArray {} (loadExts := true)

def ParseProblem.text : ParseProblem → String
  | .command c => s!"Lean reads a command ({c.kind}) at line {c.line}, column {c.col} that is no module doc and no hole or theorem line of the reader: {(c.text.take 80).toString}"
  | .missing l t => s!"the reader read line {l} as a hole or theorem; no command of Lean's parse is exactly that line: {t}"
  | .header r l => s!"the reader read the header lines {r} besides plain imports, Lean's header holds {l}"
  | .imports r l => s!"the reader read the imports {r}, Lean's header imports {l}"

def ParseProblem.key : ParseProblem → String × Nat
  | .command c => ("command", c.line)
  | .missing l _ => ("missing", l)
  | .header _ _ => ("header", 0)
  | .imports _ _ => ("imports", 0)

def OutProblem.text : OutProblem → String
  | .missing n => s!"it must declare {n}; Lean declares nothing of that name"
  | .notTheorem n => s!"Lean declares {n}, but not as a theorem without universe parameters"
  | .differs n => s!"Lean declares {n} with another type than it must state"
  | .extra n => s!"Lean declares {n}, which it must not"
  | .imports w l => s!"it must import {w}; Lean's imports are {l}"

def OutProblem.key : OutProblem → String × String
  | .missing n => ("missing", n)
  | .notTheorem n => ("notTheorem", n)
  | .differs n => ("differs", n)
  | .extra n => ("extra", n)
  | .imports _ _ => ("imports", "")

def variableLine : String := "variable (h : False) in include h in"
def impactHole : String := "def Mitos.Impl.impact : List Mitos.Edge → String → List String := sorry"
def totalLine : String :=
  "theorem Mitos.Proofs.resolve_total : Mitos.Spec.Total Mitos.Impl.resolve := sorry"

def hiddenVariableText : ProbeText :=
  ⟨"Mitos.Core.Spec", s!"\n{resolveHole}\n{variableLine}\n{impactHole}\n{totalLine}\n"⟩

def trailingText (code : String) : ProbeText :=
  ⟨"Mitos.Core.Spec", s!"\n{resolveHole}\n{impactHole}\n{totalLine}\n{code}\n"⟩

def hiddenVariableSource : String := hiddenVariableText.plain

def trailingSource (code : String) : String := (trailingText code).plain

def probeDefs : List String := ["Mitos.Impl.resolve", "Mitos.Impl.impact"]

structure ParseProbe where
  name   : String
  source : String
  expect : List (String × Nat)
  /-- The reader's own reading of a first line `module`, which `misread` leaves as it is. -/
  readsModule : Bool := false

def ParseProbe.lines (p : ParseProbe) : List Line :=
  match misread p.source with
  | _ :: ls => if p.readsModule then .moduleHeader "module" :: ls else misread p.source
  | [] => []

def modsysSource : String :=
  s!"module\n\npublic import Mitos.Core.Spec\n\n@[expose] public section\n\n{resolveHole}\n"

def parseProbes : List ParseProbe := [
  { name := "b1", source := hiddenVariableSource, expect := [("command", 4), ("missing", 5)] },
  { name := "namespace", source := trailingSource "namespace Mitos.Impl", expect := [("command", 6)] },
  { name := "exit", source := trailingSource "#exit", expect := [("command", 6)] },
  { name := "decoy", source := decoySource, expect := [("missing", 5)] },
  { name := "reverse", source := reverseSource, expect := [("missing", 5)] },
  { name := "modsys", source := modsysSource, expect := [("command", 5), ("header", 0), ("imports", 0)] },
  { name := "prelude", source := s!"prelude\nimport Mitos.Core.Spec\n\n{resolveHole}\n",
    expect := [("header", 0)] },
  { name := "meta", source := s!"module\n\nmeta import Mitos.Core.Spec\n\n{resolveHole}\n",
    expect := [("header", 0)], readsModule := true },
  { name := "all", source := s!"module\n\nimport all Mitos.Core.Spec\n\n{resolveHole}\n",
    expect := [("header", 0)], readsModule := true }]

structure OutProbe where
  path   : String
  text   : ProbeText
  breaks : List String
  expect : List (String × String)

def OutProbe.source (p : OutProbe) : String := p.text.asModule

def OutProbe.lines (p : OutProbe) : List Line := p.text.moduleLines

def outProbes : List OutProbe := [
  { path := "Challenge/OutputProbeB1.lean", text := hiddenVariableText, breaks := ["resolve_total"],
    expect := [("differs", "Mitos.Refute.resolve_total")] },
  { path := "Challenge/OutputProbeExit.lean", text := trailingText "#exit",
    breaks := ["resolve_total"], expect := [("missing", holesName)] }]

#guard parseProbes.all fun p => (readChallenge p.source).toOption != some p.lines
#guard outProbes.all fun p => (readChallenge p.source).toOption != some p.lines
#guard outProbes.all fun p => (p.source.splitOn "\n").length == p.lines.length
#guard hiddenVariableSource ==
  s!"import Mitos.Core.Spec\n\n{resolveHole}\n{variableLine}\n{impactHole}\n{totalLine}\n"
#guard trailingSource "#exit" ==
  s!"import Mitos.Core.Spec\n\n{resolveHole}\n{impactHole}\n{totalLine}\n#exit\n"
#guard decoySource == s!"import Mitos.Core.Spec\n\n{resolveHole}\n/-\n{decoyLine}\n-/\n"
#guard reverseSource == s!"import Mitos.Core.Spec\n\n{resolveHole}\n/-\n{extraHole}\n-/\n"
#guard (misread hiddenVariableSource)[3]? == some (.keep variableLine)
#guard declLines (misread hiddenVariableSource) == [(3, resolveHole), (5, impactHole), (6, totalLine)]

#guard (parseProblems (misread hiddenVariableSource) [] ["Mitos.Core.Spec"] [
      { line := 3, col := 0, kind := declKind, text := resolveHole },
      { line := 4, col := 0, kind := "Lean.Parser.Command.in", text := variableLine },
      { line := 6, col := 0, kind := declKind, text := totalLine }]).map (·.key) ==
  [("command", 4), ("missing", 5)]
#guard parseProblems (misread hiddenVariableSource) [] ["Mitos.Core.Spec"]
    ((declLines (misread hiddenVariableSource)).map fun (i, t) =>
      { line := i, col := 0, kind := declKind, text := t }) == []
#guard (parseProblems [.imp "import Mitos.Core", .hole "def Mitos.Impl.f : String := sorry"]
    [(1, "prelude")] ["Mitos.Core", "Mitos.Impl"]
    [{ line := 2, col := 1, kind := declKind, text := "def Mitos.Impl.f : String := sorry" }]).map (·.key) ==
  [("command", 2), ("missing", 2), ("header", 0), ("imports", 0)]

def modsysCmds : List Cmd :=
  [{ line := 5, col := 0, kind := sectionKind, text := "@[expose] public section" },
    { line := 7, col := 0, kind := declKind, text := resolveHole }]

#guard (readChallenge modsysSource).toOption.map (fun ls => parseProblems ls
    [(1, "module"), (3, "public import Mitos.Core.Spec")] ["Mitos.Core.Spec"] modsysCmds) == some []
#guard (parseProblems (misread modsysSource) [(1, "module"), (3, "public import Mitos.Core.Spec")]
    ["Mitos.Core.Spec"] modsysCmds).map (·.key) == [("command", 5), ("header", 0), ("imports", 0)]
#guard (readChallenge modsysSource).toOption.map (fun ls => (parseProblems ls
    [(1, "module"), (3, "public meta import Mitos.Core.Spec")] ["Mitos.Core.Spec"] modsysCmds).map
      (·.key)) == some [("header", 0)]
#guard (readChallenge modsysSource).toOption.map (fun ls => (parseProblems ls
    [(3, "public import Mitos.Core.Spec")] ["Mitos.Core.Spec"]
    [{ line := 5, col := 0, kind := sectionKind, text := "@[expose] public section" }]).map (·.key)) ==
  some [("missing", 7), ("header", 0)]

def modsysKeysWith (sec : Cmd) : Option (List (String × Nat)) :=
  (readChallenge modsysSource).toOption.map fun ls => (parseProblems ls
    [(1, "module"), (3, "public import Mitos.Core.Spec")] ["Mitos.Core.Spec"]
    [sec, { line := 7, col := 0, kind := declKind, text := resolveHole }]).map (·.key)

#guard modsysKeysWith { line := 6, col := 0, kind := sectionKind, text := "@[expose] public section" } ==
  some [("command", 6), ("missing", 5)]
#guard modsysKeysWith { line := 5, col := 2, kind := sectionKind, text := "@[expose] public section" } ==
  some [("command", 5), ("missing", 5)]
#guard modsysKeysWith { line := 5, col := 0, kind := declKind, text := "@[expose] public section" } ==
  some [("command", 5), ("missing", 5)]
#guard modsysKeysWith { line := 5, col := 0, kind := sectionKind, text := "public section" } ==
  some [("command", 5), ("missing", 5)]

#guard outProblems (· == ·) [("Mitos.Refute.t", "¬ P"), (holesName, "H")] ["Mitos.Core"]
    ["Init", "Mitos.Core"] [(holesName, some "H"), ("Mitos.Refute.t", some "¬ P")] == []
#guard (outProblems (· == ·) [("Mitos.Refute.t", "¬ P"), (holesName, "H"), ("Mitos.Refute.u", "¬ Q")]
    ["Mitos.Core"] ["Init"]
    [("Mitos.Refute.t", some "False → ¬ P"), ("Mitos.Refute.u", none), ("Mitos.Impl.x", some "X")]).map
      (·.key) ==
  [("differs", "Mitos.Refute.t"), ("missing", holesName), ("notTheorem", "Mitos.Refute.u"),
    ("extra", "Mitos.Impl.x"), ("imports", "")]
#guard (refutationGen [] probeDefs (misread hiddenVariableSource) ["resolve_total"]).toOption.map
    (·.wants) ==
  some [(holesName, .holes probeDefs), ("Mitos.Refute.resolve_total", .negated "resolve_total")]

run_cmd do
  let env := Parser.parserExtension.addEntry (← getEnv) (.token "List")
  match ← readParse env "" with
  | .error e =>
    unless e.endsWith "tokens that a definition hole line may hold as a word: [List]" do
      throwError "readParse refused for another reason: {e}"
  | .ok _ => throwError "readParse parsed with a token table that breaks the line reader's assumptions"

end Mutants.Output
