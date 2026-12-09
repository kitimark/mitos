module

public import Mutants.Challenge
public import Mutants.Lint
meta import Mutants.Challenge
meta import Mutants.Lint

@[expose] public section

namespace Mutants

def moduleNames (s : Lint.Source) : List String :=
  s.imports.filterMap fun (_, _, mod) => mod.map (".".intercalate ·)

theorem mem_moduleNames {s : Lint.Source} {m : String} :
    m ∈ moduleNames s ↔ ∃ p t mod, (p, t, some mod) ∈ s.imports ∧ m = ".".intercalate mod := by
  unfold moduleNames
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨p, t, mod⟩, hi, mod', hm, rfl⟩
    simp only at hm
    subst hm
    exact ⟨p, t, mod', hi, rfl⟩
  · rintro ⟨p, t, mod, hi, rfl⟩
    exact ⟨(p, t, some mod), hi, mod, rfl, rfl⟩

theorem moduleNames_length {k : Lint.Kind} {a : Lint.Allowed} {s : Lint.Source}
    (h : Lint.problems k a s = []) : (moduleNames s).length = s.imports.length :=
  List.filterMap_length_eq_length.mpr fun ⟨_, _, _⟩ hi => by
    obtain ⟨m, hm, -⟩ := (Lint.problems_eq_nil_iff.mp h).2.2.2.1 _ hi
    simp only at hm
    simp [hm]

/-- A case's `Refute.lean` that the lint passed: the import names the lint read, and the text after
its header. Only `ofSource` builds one. -/
structure CaseModule where
  private mk ::
  imports : List String
  body : String

/-- `@[no_expose]`, because an exposed body may not name the private constructor. -/
@[no_expose]
def CaseModule.ofSource (holes : List (List String)) (s : Lint.Source) (src : String) :
    Except (List (Lint.Pos × String)) CaseModule :=
  match Lint.problems (.refute holes) .noModuleWords s with
  | p :: ps => .error (p :: ps)
  | [] =>
    if s.header.toList.isPrefixOf src.toList then
      .ok ⟨moduleNames s, String.ofList (src.toList.drop s.header.length)⟩
    else .error [((1, 1), "the lint's header is not the start of the text")]

theorem CaseModule.ofSource_ok_iff {holes : List (List String)} {s : Lint.Source} {src : String}
    {c : CaseModule} :
    CaseModule.ofSource holes s src = .ok c ↔
      Lint.problems (.refute holes) .noModuleWords s = [] ∧ s.header.toList <+: src.toList ∧
      c.imports = moduleNames s ∧ c.body = String.ofList (src.toList.drop s.header.length) := by
  unfold CaseModule.ofSource
  split
  · rename_i p ps hp
    simp [hp]
  · rename_i hp
    split
    · rename_i hpre
      obtain ⟨ci, cb⟩ := c
      simp only [Except.ok.injEq, CaseModule.mk.injEq, hp, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨List.isPrefixOf_iff_prefix.mp hpre, h1.symm, h2.symm⟩,
        fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · rename_i hpre
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun _ hpf => absurd (List.isPrefixOf_iff_prefix.mpr hpf) hpre

theorem CaseModule.ofSource_problems {holes : List (List String)} {s : Lint.Source} {src : String}
    (h : Lint.problems (.refute holes) .noModuleWords s ≠ []) :
    CaseModule.ofSource holes s src = .error (Lint.problems (.refute holes) .noModuleWords s) := by
  unfold CaseModule.ofSource
  split
  · rename_i p ps hp; rw [hp]
  · rename_i hp; exact absurd hp h

theorem CaseModule.ofSource_balanced {holes : List (List String)} {s : Lint.Source} {src : String}
    {c : CaseModule} (h : CaseModule.ofSource holes s src = .ok c) :
    Lint.balancedFrom 0 (s.scopes.map (·.2.2)) = true :=
  Lint.problems_nil_balanced (CaseModule.ofSource_ok_iff.mp h).1

/-- What the runner writes as `Mitos/Proofs/RefuteCase.lean`. -/
def CaseModule.text (c : CaseModule) : String := moduleHead c.imports ++ c.body

theorem CaseModule.text_def (c : CaseModule) : c.text = moduleHead c.imports ++ c.body := rfl

def CaseModule.check (env : Lean.Environment) (defs : List String) (src : String) :
    IO (Except (List String) CaseModule) := do
  let s ← Lint.read env src
  return (CaseModule.ofSource (defs.map (·.splitOn ".")) s src).mapError (Lint.render "Refute.lean")

private def sampleSrc : String :=
  "import Mitos.Impl.Resolve\nimport Mitos.Impl.Impact\n\nnamespace Mitos.Refute\nend Mitos.Refute\n"

private def sample : Lint.Source :=
  { header := "import Mitos.Impl.Resolve\nimport Mitos.Impl.Impact",
    imports := [((1, 1), "Mitos.Impl.Resolve", some ["Mitos", "Impl", "Resolve"]),
      ((2, 1), "Mitos.Impl.Impact", some ["Mitos", "Impl", "Impact"])],
    commands := [((4, 1), "namespace", toString ``Lean.Parser.Command.namespace),
      ((5, 1), "end", toString ``Lean.Parser.Command.end)],
    tokens := [((1, 8), "Mitos.Impl.Resolve"), ((2, 8), "Mitos.Impl.Impact"),
      ((4, 11), "Mitos.Refute"), ((5, 5), "Mitos.Refute")],
    scopes := [((4, 1), "namespace Mitos.Refute", .ns (some ["Mitos", "Refute"])),
      ((5, 1), "end Mitos.Refute", .close (some ["Mitos", "Refute"]))] }

#guard (CaseModule.ofSource [] sample sampleSrc).toOption.map (fun c => (c.imports, c.body)) ==
  some (["Mitos.Impl.Resolve", "Mitos.Impl.Impact"], "\n\nnamespace Mitos.Refute\nend Mitos.Refute\n")
#guard (CaseModule.ofSource [] sample sampleSrc).toOption.map (·.text) ==
  some ("module\n\npublic import Mitos.Impl.Resolve\npublic import Mitos.Impl.Impact\n\n@[expose] public section\n" ++
    "\n\nnamespace Mitos.Refute\nend Mitos.Refute\n")
#guard (match CaseModule.ofSource [] { sample with keywords := [((1, 1), "module")] } sampleSrc with
  | .error ps => ps.map (·.1) == [(1, 1)] | .ok _ => false)
#guard (match CaseModule.ofSource [] sample ("-- x\n" ++ sampleSrc) with
  | .error ps => ps.map (·.1) == [(1, 1)] | .ok _ => false)
#guard (CaseModule.ofSource [] {} "theorem Mitos.Refute.t : True := trivial\n").toOption.map
    (fun c => (c.imports, c.body)) == some ([], "theorem Mitos.Refute.t : True := trivial\n")
#guard (match CaseModule.ofSource [] { sample with
      commands := sample.commands ++ [((6, 1), "end", toString ``Lean.Parser.Command.end)],
      scopes := sample.scopes ++ [((6, 1), "end", .close (some []))] } (sampleSrc ++ "end\n") with
  | .error ps => ps == [((6, 1), "`end` closes more scopes than are open")] | .ok _ => false)

end Mutants
