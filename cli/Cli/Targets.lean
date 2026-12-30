module

public import Std.Data.HashSet
public import Cli.Closure
public import Cli.Package
meta import Cli.Package
meta import Cli.Repo

public section

/-!
# What a build of some targets starts from
-/

namespace Cli

/-- How many packages are still to come. -/
private def left (ps out : List Package) : Nat := ps.countP fun p => !out.any (·.dir == p.dir)

private theorem left_lt {ps out : List Package} {p : Package} (hp : p ∈ ps) (h : ¬ out.any (·.dir == p.dir) = true) :
    left ps (p :: out) < left ps out := by
  have key : ∀ l : List Package, (left l (p :: out) ≤ left l out) ∧ (p ∈ l → left l (p :: out) < left l out) := by
    intro l
    induction l with
    | nil => simp [left]
    | cons q l ih =>
      have e (o : List Package) : left (q :: l) o = left l o + if (!o.any (·.dir == q.dir)) = true then 1 else 0 := by
        simp only [left, List.countP_cons]
      rw [e, e]
      have a : (!(p :: out).any (·.dir == q.dir)) = true → (!out.any (·.dir == q.dir)) = true := by
        simp only [List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff]; exact And.right
      refine ⟨by split <;> split <;> simp_all <;> omega, fun hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · have h1 : (!(p :: out).any (·.dir == p.dir)) = false := by simp
        have h2 : (!out.any (·.dir == p.dir)) = true := by simpa using h
        rw [h1, h2]; have := ih.1; simp; omega
      · have := ih.2 hq; split <;> split <;> simp_all <;> omega
  exact (key ps).2 hp

/-- A package after the other, with what is done in `out`. -/
def closureGo (ps : List Package) (todo : List String) (out : List Package) : List Package :=
  match todo with
  | [] => out.reverse
  | d :: ds =>
    if _h : out.any (·.dir == d) then closureGo ps ds out else
    match _hf : ps.find? (·.dir == d) with
    | none => closureGo ps ds out
    | some p => closureGo ps (ds ++ p.deps) (p :: out)
termination_by (left ps out, todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ (left_lt (List.mem_of_find?_eq_some _hf) ?_)
    have := List.find?_some _hf
    simp only [beq_iff_eq] at this
    rwa [this]

/-- A package and all that it requires by path. -/
def closure (ps : List Package) (dir : String) : List Package := closureGo ps [dir] []

abbrev FileSet := Std.HashSet String

def moduleFile (src mod : String) : String := join src (mod.replace "." "/" ++ ".lean")

/-- The files that a glob names. -/
def globFiles (files : List String) (has : FileSet) (src glob : String) : List String :=
  let base := glob.dropEnd 2 |>.copy
  let self (m : String) := (fun f => if has.contains f then [f] else []) (moduleFile src m)
  let under := files.filter fun f => f.endsWith ".lean" && below (join src (base.replace "." "/")) f
  if glob.endsWith ".+" then under else if glob.endsWith ".*" then self base ++ under else self glob

/-- What a build of some targets starts from. -/
structure Build where
  roots : List String := []
  /-- Patterns of files that it reads and does not compile. -/
  reads : List String := []
  /-- Targets that nothing here defines. -/
  unknown : List String := []
  /-- The targets that make more than their modules, such as a program, which can fail to link. -/
  makes : List String := []
  deriving Inhabited

def Build.add (a b : Build) : Build := ⟨a.roots ++ b.roots, a.reads ++ b.reads, a.unknown ++ b.unknown, a.makes ++ b.makes⟩

/-- The files of a module that these packages can build. -/
private def modulesOf (qs : List Package) (has : FileSet) (mod : String) : List String :=
  (qs.flatMap fun q => q.targets.map (moduleFile ·.src mod)).eraseDups.filter has.contains

/-- A package by a name that Lake knows in `p`: its own, or the one of a `require`. No name is `p` itself. -/
private def named? (qs : List Package) (p : Package) (name : String) : Option Package :=
  if name == "" then some p else
    (qs.find? (·.name == name)).or (qs.find? fun q => qs.any fun r => r.depNames.contains (name, q.dir))

/-- A name of a target, with the folder of the package in which it is looked up. -/
abbrev Goal := String × String

/-- What one name says by itself, and the names that it leads to. `lake help build` has the forms. `@default`, `@test` and `@lint` are
what `lake build`, `lake test` and `lake lint` build. -/
def target (ps : List Package) (files : List String) (has : FileSet) (g : Goal) : Build × List Goal :=
  match ps.find? (·.dir == g.1) with
  | none => ({ unknown := [g.2] }, [])
  | some p =>
    let raw := g.2
    let name := plain ((raw.splitOn ":").headD "")
    -- Without default targets, `lake build` builds nothing and still exits with 0.
    if name == "@default" then ({}, p.defaults.map (p.dir, ·))
    else if name == "@test" then match p.testDriver with
      | some d => ({}, [(p.dir, d)])
      | none => ({ unknown := ["a test driver"] }, [])
    -- The driver often reads what the default targets build, and the linter of Lean always does.
    else if name == "@lint" then
      (if p.lintDriver.isNone && p.defaults.isEmpty then { unknown := ["a lint driver"] } else {}, (p.lintDriver.toList ++ p.defaults).map (p.dir, ·))
    else
      -- Lake looks in the package first, and then in those that it requires.
      let qs := closure ps p.dir
      let foreign := qs.any (·.outside)
      -- What comes before each module, also before one of another package that is imported.
      let extra := qs.flatMap fun q => q.extra.map (q.dir, ·)
      let package (q name : String) : Build × List Goal := match named? qs p q with
        | some q => ({}, [(q.dir, if name == "" then "@default" else name)])
        -- A package from outside the repository has no file here that can change.
        | none => (if foreign then {} else { unknown := [raw] }, [])
      -- With a sign it is a package, as in `@a/A`.
      if name.startsWith "@" then match (name.drop 1).copy.splitOn "/" with
        | [q] => package q ""
        | [q, rest] => package q rest
        | _ => ({ unknown := [raw] }, [])
      else if let some (q, t) := qs.findSome? fun q => (q.targets.find? (·.name == name)).map (q, ·) then
        ({ roots := t.globs.flatMap (globFiles files has t.src), makes := if t.makes then [s!"{q.dir}/{t.name}"] else [] }, t.needs.map (q.dir, ·) ++ extra)
      else if let some i := (qs.flatMap (·.inputs)).find? (·.1 == name) then ({ reads := [i.2] }, [])
      else if name.startsWith "+" then
        let fs := modulesOf qs has (name.drop 1).copy
        ({ roots := fs, unknown := if fs.isEmpty && !foreign then [raw] else [] }, extra)
      -- The path of a source, from the root or, after a `cd`, from the package.
      else if let fs@(_ :: _) := if name.endsWith ".lean" then ([join p.dir name, clean name].eraseDups).filter has.contains else [] then
        ({ roots := fs }, extra)
      else match name.splitOn "/" with
        | [q, rest] => package q rest
        | _ =>
          if name != "" && (named? qs p name).isSome then package name "" else
          -- `lake build Some.Module` names a module without a sign.
          let fs := modulesOf qs has name
          (if fs.isEmpty then { unknown := [name] } else { roots := fs }, extra)

/-- Follow the names of targets. -/
def buildOf (ps : List Package) (files : List String) (has : FileSet) (p : Package) (names : List String) : Build :=
  let size := (ps.map fun p => 5 +  p.defaults.length + p.extra.length * (1 + ps.length) + (p.targets.map fun t => 1 + t.needs.length).sum).sum
  match reachAll (fun g => (target ps files has g).2) (names.length + 8 * size * (1 + ps.length)) (names.map (p.dir, ·)) [] with
  | some gs => gs.foldl (init := {}) fun b g => b.add (target ps files has g).1
  | none => { unknown := ["more targets than can be followed"] }

section
private def lib (name : String) (globs : List String) (needs : List String := []) : Target := { name, src := "a", globs, needs }
private def a : Package := { dir := "a", name := "a", defaults := ["A"], targets := [lib "A" ["A.*"] ["B", "data"], lib "B" ["B"]], inputs := [("data", "a/data/")] }
private def q : Package := { dir := "q", name := "q", deps := ["a"], depNames := [("aa", "a")] }
private def all := ["a/A.lean", "a/A/Base.lean", "a/B.lean"]
private def built (p : Package) (name : String) : List String × List String × List String :=
  let b := buildOf [a, q] all (.ofList all) p [name]
  (b.roots.mergeSort, b.reads, b.unknown)

-- `A.*` is the module itself and all below it. What a target needs is built and read too.
#guard ["@default", "A", "@a", "@/A", "a/A"].all fun n => built a n == (all, ["a/data/"], [])
#guard ["a", "@aa", "aa/A", "@a/A:docs"].all fun n => built q n == (all, ["a/data/"], [])
#guard ["+B", "@a/+B", "aa/B", "a/B.lean", "@aa/B"].all fun n => built q n == (["a/B.lean"], [], [])
#guard built a "B.lean" == (["a/B.lean"], [], [])
-- A name that nothing defines is said, but for one that can be from outside.
#guard ["Gone", "+Gone", "@gone", "@gone/A", "gone/A"].all fun n => built q n == ([], [], [n])
#guard ["+Gone", "@gone/A"].all fun n => (buildOf [a, { q with outside := true }] all (.ofList all) { q with outside := true } [n]).unknown == []
#guard (built a "@test").2.2 == ["a test driver"]
private def linted (p : Package) := let b := buildOf [p] all (.ofList all) p ["@lint"]; (b.roots.mergeSort, b.unknown)
#guard linted { a with lintDriver := some "B", defaults := [] } == (["a/B.lean"], []) && linted a == (all, []) && linted { a with defaults := [] } == ([], ["a lint driver"])
end

end Cli
