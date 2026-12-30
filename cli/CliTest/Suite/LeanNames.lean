module

public import CliTest.Kit
import Cli.Reader

public section

/-! The reader for Lean says that it lists every name. A `no` of `mitos ask A --to B` can rest on that. Here the compiled files are asked which names they have. -/

namespace CliTest.Suite

/-- Each name of these compiled files, and of the code that was made from them, with the name that a person writes for a private one. -/
private def lister : String := r#"import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  for f in args do
    let base := (f.dropEnd 6).copy
    let has (e : String) : IO Bool := System.FilePath.pathExists (base ++ e)
    let parts ← [".olean", ".olean.server", ".olean.private"].filterM has
    for files in [parts, if ← has ".ir" then [".ir.sig", ".ir"] else []] do
      unless files.isEmpty do
        for (m, _) in ← readModuleDataParts (files.map fun e => System.FilePath.mk (base ++ e)).toArray do
          let code := (m.entries.filter (·.1 == ``Lean.IR.declMapExt)).flatMap fun (_, es) => es.map fun e => (unsafeCast e : IR.Decl).name
          for n in m.constNames ++ code do IO.println s!"{n}\t{(privateToUserName? n).getD n}"
"#

private def files (module : String) : List (String × String) := [
  ("lakefile.toml", "name = \"names\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\nglobs = [\"A.+\"]\n"), (".gitignore", ".lake/\n"),
  ("mitos.toml", "use = [\"lean\"]\n"),
  ("A/One.lean", (if module == "" then "" else module ++ "public ") ++ "import Lean
" ++ (if module == "" then "" else "public section
") ++ "open Lean
namespace One
private def hidden : Nat → Nat | 0 => 1 | n + 1 => hidden n
def shows := hidden 3
structure P where
  a : Nat := 2
  b : List Nat
  deriving Repr, BEq, DecidableEq, Hashable, Ord, Inhabited
structure Q extends P where
  c : Nat
inductive T | leaf | node (l r : T) deriving Repr
mutual
inductive Ev | zero | next (o : Od)
inductive Od | next (e : Ev)
end
class C (α : Type) where
  v : α
instance : C Nat := ⟨1⟩
def T.size : T → Nat | leaf => 1 | node l r => size l + size r
theorem size_pos (t : T) : 0 < t.size := by induction t <;> simp [T.size] <;> omega
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
mutual
def even : Nat → Bool | 0 => true | n + 1 => odd n
def odd : Nat → Bool | 0 => false | n + 1 => even n
end
partial def loop (n : Nat) : Nat := if n > 9 then n else loop (n + 1)
unsafe def un := 1
opaque op : Nat
axiom ax : op = op
def outer (n : Nat) : Nat := go n
where go : Nat → Nat | 0 => 0 | n + 1 => go n
def sum (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + (fun y => y + 1) x
  return s
syntax \"twice \" term : term
macro_rules | `(twice $x) => `($x + $x)
notation \"⟪\" x \"⟫\" => twice x
elab \"tac_one\" : tactic => do Elab.Tactic.evalTactic (← `(tactic| trivial))
initialize counter : IO.Ref Nat ← IO.mkRef 0
register_option one.flag : Bool := { defValue := true }
@[simp] theorem out (n : Nat) : n + 0 = n := rfl
def «odd name» := ⟪3⟫
instance (priority := low) : Monad List := { pure := (List.cons · []), bind := fun xs f => xs.flatMap f }
example : True := by tac_one
end One
"),
  ("A/Two.lean", (if module == "" then "" else module ++ "public ") ++ "import A.One
" ++ (if module == "" then "" else "public section
") ++ "namespace Two
private def hidden := 1
def f (p : One.P) : Nat := match p with | { a := 0, .. } => hidden | { b := x :: _, .. } => x | _ => One.sum p.b
theorem f_eq : f ⟨0, []⟩ = 1 := by unfold f; rfl
def One.T.depth : One.T → Nat | .leaf => 0 | .node l _ => depth l + 1
theorem depth_leaf : One.T.depth .leaf = 0 := by simp [One.T.depth]
end Two
def twoMain : IO Unit := IO.println One.shows
")]

/-- Whether the list has the name, or the declaration that it is a part of. A name that two files have is listed with its file. -/
private def listed (names : Std.HashSet String) (file : String) (n : String) : Bool :=
  -- Code that is made for one use, as in `X._at_.Y`, is a part of the user.
  let n := ((n.splitOn "._at_.").getLast!.replace "«_@»" "_@")
  let n := if n.startsWith "_private." then ((n.splitOn ".0.").drop 1 |> ".0.".intercalate) else n
  -- The compiler splits a constant value or a second form off, also in the middle of a name that a macro made.
  let parts := (n.splitOn ".").filter fun w => !w.startsWith "_closed_" && w != "_boxed"
  (List.range parts.length).any fun k => let p := ".".intercalate (parts.take (k + 1)); names.contains p || names.contains s!"{file}/{p}"

private def lists (c : Context) (name module : String) : CheckM Unit := do
  let p ← c.project name (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: files module)
  discard <| must p.dir "lake" #["build"]
  let some r := Cli.readers.find? (·.name == "lean") | throw (.userError "no reader for Lean")
  let root := (← IO.FS.realPath p.dir).toString
  let found ← r.read root (← Cli.files root) []
  group name do
    expect "the reader works, and says that the list is whole" (found.failed.isNone && found.whole)
    let names := Std.HashSet.ofList (found.names.map (·.2))
    IO.FS.writeFile (c.tmp / s!"{name}.lean") lister
    for m in ["One", "Two"] do
      let out ← must p.dir "lean" #["--run", (c.tmp / s!"{name}.lean").toString, s!".lake/build/lib/lean/A/{m}.olean"]
      let all := (Cli.lines out).map (·.splitOn "\t")
      expect s!"{m} has names" (all.length > if m == "One" then 300 else 30) s!"{all.length}"
      expectEq s!"each name of A/{m}.lean is in the list" ((all.filter fun ns => !ns.any (listed names s!"A/{m}.lean")).map (·.headD "")) []

def leanNames : Suite where
  name := "LeanNames"
  run c := do
    lists c "names-plain" ""
    lists c "names-module" "module\n"

end CliTest.Suite
