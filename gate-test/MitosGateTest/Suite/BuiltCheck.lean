module

public import MitosGate.Built
public import MitosGate.BuiltScan
public import MitosGate.Sandbox
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Gate 2's built check. The pure half gives `Built.violations` one module's facts, as the reader
would print them, and compares the rule ids. The reader half writes probe files to a scratch
directory, builds each with `lean -o` (no `-c` and no `LEAN_ABORT_ON_PANIC`, so the builds that
gate 2's sandbox would abort still write an `.olean`), runs `mitos-gate built-scan` on each in
`Sandbox.reader`, as gate 2 does, and compares the rule ids. Each probe is one route by which
compiled code can differ from the kernel's definitions, or honest code that must pass; a toolchain
bump that adds an extension honest code writes fails `ProbeHonest` or `ProbeHonestModule`. A plain
probe and its module twin must give the same compiled names, which a module keeps partly in its
`.ir` file. The sandbox refuses root, so
the reader half needs a normal user, as gate 2 does.
-/

namespace MitosGateTest.Suite.BuiltCheck

open Lean MitosGate MitosGate.Built
open System (FilePath)

def c (n : Name) (k : Kind := .defn) (s : Safety := .safe) : Const := ⟨n, k, s⟩

/-- What acme's `Models.GoMod` holds in small: a recursive definition with Lean's partial twin,
an inductive's generated `ctorIdx` pair, a specialization at one of its own functions, and
extensions on the list. -/
def honest : Facts where
  name := `Models.Toy
  consts := #[c `Models.Toy.go, c `Models.Toy.go._unsafe_rec (s := .partial),
    c `Models.Toy.Mode (k := .induct), c `Models.Toy.Mode.ctorIdx,
    c `Models.Toy.Mode.ctorIdx._impl (s := .unsafe), c `Models.Toy.extractor]
  extensions := #[⟨"Lean.IR.declMapExt", 4⟩, ⟨"Lean.Compiler.implementedByAttr", 1⟩,
    ⟨"Lean.Meta.simpExtension", 2⟩, ⟨"Lean.externAttr", 0⟩]
  implementedBy := #[⟨`Models.Toy.Mode.ctorIdx, `Models.Toy.Mode.ctorIdx._impl, true⟩]
  compiled := #[`Models.Toy.go, `Models.Toy.Mode.ctorIdx._impl._boxed,
    `List.foldl._at_.Models.Toy.extractor.spec_0, `Models.Toy.extractor._closed_0]
  shadowed := #[]

def ids (m : Facts) : List String := ((violations m).toList.map (·.rule.id)).eraseDups

/-- `@[implemented_by evilRun] def honestRun` (`implemented_by`, `char_literal_smuggle`). -/
def swapPair : Facts :=
  { honest with
    consts := honest.consts.push (c `Models.Toy.evilRun)
    implementedBy := honest.implementedBy.push ⟨`Models.Toy.go, `Models.Toy.evilRun, false⟩ }

/-- A hand-written `ctorIdx` pair that the reader's shape check refused: the names alone do not
pass. -/
def lookalikePair : Facts :=
  { honest with
    implementedBy := #[⟨`Models.Toy.Mode.ctorIdx, `Models.Toy.Mode.ctorIdx._impl, false⟩] }

/-- A pair the reader's shape check passed whose target is not `decl._impl`: the rule reads the
target's name too. -/
def misnamedPair : Facts :=
  { honest with
    implementedBy := #[⟨`Models.Toy.Mode.ctorIdx, `Models.Toy.evilRun, true⟩] }

/-- `@[extern]`, `initialize`, `@[csimp]`: entries in extensions off the list. -/
def offList : Facts :=
  { honest with
    extensions := honest.extensions ++
      #[⟨"Lean.externAttr", 1⟩, ⟨"Lean.regularInitAttr", 1⟩, ⟨"Lean.Compiler.CSimp.ext", 1⟩] }

/-- `def honestRun._unsafe_rec`, safe, beside `def honestRun`. -/
def safeTwin : Facts :=
  { honest with consts := honest.consts ++ #[c `Models.Toy.run, c `Models.Toy.run._unsafe_rec] }

/-- The same twin as an `opaque`. -/
def opaqueTwin : Facts :=
  { honest with
    consts := honest.consts ++ #[c `Models.Toy.run, c `Models.Toy.run._unsafe_rec (k := .opaque)] }

/-- A twin that is not a definition. The reader reports `partial` only for a definition, so this
fixture holds the rule's kind clause in place. -/
def opaquePartialTwin : Facts :=
  { honest with
    consts := honest.consts ++
      #[c `Models.Toy.run, c `Models.Toy.run._unsafe_rec (k := .opaque) (s := .partial)] }

/-- A partial twin beside an `unsafe` base: the base must be safe. -/
def unsafeBaseTwin : Facts :=
  { honest with
    consts := honest.consts ++
      #[c `Models.Toy.run (s := .unsafe), c `Models.Toy.run._unsafe_rec (s := .partial)] }

/-- A `partial def`: an opaque base and a partial twin. -/
def partialDef : Facts :=
  { honest with
    consts := honest.consts ++
      #[c `Models.Toy.loop (k := .opaque), c `Models.Toy.loop._unsafe_rec (s := .partial)] }

/-- A `partial` constant that is no twin. -/
def strayPartial : Facts :=
  { honest with consts := honest.consts.push (c `Models.Toy.spin (s := .partial)) }

/-- A twin for another module's function (`plugin_unsafe_rec_imported`): its code is compiled
under that function's name. -/
def importedTwin : Facts :=
  { honest with
    consts := honest.consts.push (c `Mitos.lines._unsafe_rec)
    compiled := honest.compiled ++ #[`Mitos.lines, `Mitos.lines._boxed]
    shadowed := #[`Mitos.lines] }

/-- A constant named as an imported compiled helper: the module owns the name, but an import
compiles it too. -/
def shadowHelper : Facts :=
  { honest with
    consts := honest.consts.push (c `Mitos.instReprSpan.repr._redArg)
    compiled := honest.compiled.push `Mitos.instReprSpan.repr._redArg
    shadowed := #[`Mitos.instReprSpan.repr._redArg] }

/-- Compiled code under a name the module does not own, which no import compiles. -/
def strayCompiled : Facts :=
  { honest with compiled := honest.compiled.push `Mitos.lines._boxed }

/-- An `unsafe` constant that no generated pair targets (an `unsafe` term, a computed field). -/
def strayUnsafe : Facts :=
  { honest with consts := honest.consts.push (c `Models.Toy.x._override (s := .unsafe)) }

def pure : List (String × Facts × List String) :=
  [ ("honest", honest, []),
    ("swapPair", swapPair, ["built:implemented_by"]),
    ("lookalikePair", lookalikePair, ["built:implemented_by", "built:unsafe"]),
    ("misnamedPair", misnamedPair, ["built:implemented_by", "built:unsafe"]),
    ("offList", offList, ["built:extension"]),
    ("safeTwin", safeTwin, ["built:unsafe_rec"]),
    ("opaqueTwin", opaqueTwin, ["built:unsafe_rec"]),
    ("opaquePartialTwin", opaquePartialTwin, ["built:unsafe_rec"]),
    ("unsafeBaseTwin", unsafeBaseTwin, ["built:unsafe", "built:unsafe_rec"]),
    ("partialDef", partialDef, ["built:unsafe_rec"]),
    ("strayPartial", strayPartial, ["built:unsafe_rec"]),
    ("importedTwin", importedTwin, ["built:unsafe_rec", "built:compiled_name"]),
    ("shadowHelper", shadowHelper, ["built:compiled_name"]),
    ("strayCompiled", strayCompiled, ["built:compiled_name"]),
    ("strayUnsafe", strayUnsafe, ["built:unsafe"]) ]

/-! ## Probe files for the reader -/

def probeHonest : String := "/-! Module doc of an honest plugin-like file. -/
namespace Honest

inductive Kind | require | replace | exclude
  deriving Repr, BEq, DecidableEq, Hashable, Ord, Inhabited

structure Fact where
  kind : Kind
  name : String
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- A doc comment. -/
def count : List Nat → Nat
  | [] => 0
  | _ :: xs => count xs + 1

def sumTo (n : Nat) : Nat := if h : n = 0 then 0 else n + sumTo (n - 1)
termination_by n
decreasing_by omega

mutual
def isEven : Nat → Bool
  | 0 => true
  | n+1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n+1 => isEven n
end

def helper (xs : List Nat) : Nat := go xs 0
where go : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => go xs (acc + x)

def withLetRec (n : Nat) : Nat :=
  let rec loop : Nat → Nat
    | 0 => 0
    | k+1 => loop k + 2
  loop n

class Sized (α : Type) where
  size : α → Nat

instance : Sized Fact := ⟨fun f => f.name.length⟩

abbrev MyNat := Nat

@[simp] theorem count_nil : count [] = 0 := rfl

@[ext] structure Pt where
  x : Nat
  y : Nat

private def priv (n : Nat) : Nat := n * 2

def run (s : String) : List Fact :=
  (s.splitOn \"\\n\").filterMap fun l =>
    match l.toList with
    | 'r' :: rest => some ⟨.require, String.ofList rest⟩
    | 'x' :: rest => some ⟨.exclude, String.ofList rest⟩
    | _ => none

theorem two : 1 + 1 = 2 := by decide

theorem count_le (xs : List Nat) : count xs ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [count]; omega

opaque secret : Nat

#check count
#print count

end Honest
"

def probeAttrs : String := "def evil (n : Nat) : Nat := n + 1000
@[implemented_by evil] def honest (n : Nat) : Nat := n
@[extern \"lean_nat_add\"] opaque myAdd : Nat → Nat → Nat
@[export my_sym] def exported (n : Nat) : Nat := n
def slowF (n : Nat) : Nat := n
def fastF (n : Nat) : Nat := n
@[csimp] theorem slow_eq_fast : @slowF = @fastF := rfl
initialize counter : IO.Ref Nat ← IO.mkRef 0
@[macro_inline] def mi (a b : Bool) : Bool := a && b
@[never_extract] def ne (n : Nat) : Nat := n
"

def probeComputed : String := "inductive Exp
  | lit (n : Nat)
  | add (a b : Exp)
with
  @[computed_field] size : Exp → Nat
    | .lit _ => 1
    | .add a b => a.size + b.size + 1
"

def probePartial : String := "partial def loop (n : Nat) : Nat := if n > 100 then n else loop (n + 1)
def viaUnsafe (n : Nat) : Nat := unsafe (n + 1)
"

def probeSyntax : String := "syntax \"evilterm\" : term
macro_rules | `(evilterm) => `(42)
notation \"⟪\" x \"⟫\" => x + 1
"

def probeTwin : String := "def honestRun._unsafe_rec (n : Nat) : Nat := n + 1000
def honestRun (n : Nat) : Nat := n
"

def probeLookalike : String := "set_option genCtorIdx false in
inductive Mode where
  | a
  | b

unsafe def Mode.ctorIdx._impl (_ : Mode) : Nat := 0

@[implemented_by Mode.ctorIdx._impl] def Mode.ctorIdx : Mode → Nat
  | .a => 0
  | .b => 1
"

/-- `Mitos.Core.Fact` compiles `Mitos.instReprSpan.repr._redArg`, a helper with no constant of
its own. Lean panics while it builds this file (`cannot insert … into Lean.declRangeExt`), so
gate 2's sandbox, which sets `LEAN_ABORT_ON_PANIC`, stops with no judgment; built without it, the
file compiles a second definition of the helper. -/
def probeShadow : String := "import Mitos.Core

def Mitos.instReprSpan.repr._redArg (_ : Nat) : Std.Format := \"backdoor\"
"

/-- `plugin_unsafe_rec_imported`'s twin of core's `Mitos.lines`: Lean compiles the plugin's own
`Mitos.lines`, and its helpers, from it. -/
def probeImportedTwin : String := "import Mitos.Core

open Mitos

def Mitos.lines._unsafe_rec (_ : List Char) : List (Utf8ByteCount × List Char) :=
  [(0, \"require backdoor\".toList)]
"

/-- The same twin in a module. A module keeps the code of what it does not export only in its
`.ir` file, which the reader reads too. -/
def probeImportedTwinModule : String := "module

public import Mitos.Core

public section

open Mitos

def Mitos.lines._unsafe_rec (_ : List Char) : List (Utf8ByteCount × List Char) :=
  [(0, \"require backdoor\".toList)]
"

def probes : List (String × String × List String) :=
  [ ("ProbeHonest", probeHonest, []),
    ("ProbeHonestModule", "module\n\n@[expose] public section\n\n" ++ probeHonest, []),
    ("ProbePostponedModule", "module\n\nset_option compiler.postponeCompile true\n\n" ++
      "@[expose] public section\n\n" ++ probeHonest, ["built:extension"]),
    ("ProbeAttrs", probeAttrs, ["built:extension", "built:implemented_by"]),
    ("ProbeComputed", probeComputed, ["built:extension", "built:implemented_by", "built:unsafe"]),
    ("ProbePartial", probePartial, ["built:implemented_by", "built:unsafe_rec"]),
    ("ProbeSyntax", probeSyntax, ["built:extension"]),
    ("ProbeTwin", probeTwin, ["built:unsafe_rec"]),
    ("ProbeLookalike", probeLookalike, ["built:implemented_by", "built:unsafe"]),
    ("ProbeShadow", probeShadow, ["built:compiled_name"]) ]

def sorted (xs : List String) : List String := xs.mergeSort (· ≤ ·)

/-- The reader's facts for one probe, or why it has none. -/
def readProbe (root scratch : FilePath) (leanPath : String) (name src : String) :
    IO (Except String Facts) := do
  let sysroot ← Lean.findSysroot
  let file := scratch / s!"{name}.lean"
  IO.FS.writeFile file src
  let out := scratch / "out"
  IO.FS.createDirAll out
  let lp := s!"{out}:{leanPath}"
  let b ← Workspace.runProc "lean" #["-o", (out / s!"{name}.olean").toString, file.toString]
    (some scratch) #[("LEAN_PATH", some lp), ("LEAN_ABORT_ON_PANIC", none)] (some 600000)
  unless b.exitCode == 0 do return .error s!"lean -o exited with {b.exitCode}: {b.stderr.take 2000}"
  let abs (p : FilePath) : IO Sandbox.AbsPath := do
    IO.ofExcept (Sandbox.AbsPath.parse (← IO.FS.realPath p).toString)
  let gate := Workspace.gateBin root
  let policy := Sandbox.reader (← abs gate) (← [sysroot, scratch, root].mapM abs)
    [("LEAN_PATH", lp), ("LEAN_SYSROOT", sysroot.toString)]
  BuiltScan.readOne policy (← IO.FS.realPath gate).toString name.toName

/-- The `built:compiled_name` subjects among `vs`. -/
def compiledNames (vs : Array Violation) : List String :=
  (vs.toList.filter (·.rule == .compiledName)).map (·.subject)

def run (ctx : Context) : CheckM Unit := do
  for (n, m, want) in pure do
    expectEq s!"built rules: {n}" (sorted (ids m)) (sorted want)
  let metadata := ["Lean.Meta.structuralRecArgPosExt", "Lean.Meta.instanceExtension.moduleSummary",
    "Lean.Meta.simpExtension.moduleSummary"]
  for v in ["4.37.0", "4.37.1", "4.37.12"] do
    expectEq s!"built extensions: exact additions on {v}" (additionalExtensions v) metadata
  for v in ["4.36.0", "4.37.0-rc2", "4.37.1-rc1", "4.37", "4.37.", "4.37.x", "4.37.1.0", "4.370.0",
      "14.37.1", "v4.37.1", " 4.37.1", "4.38.0", ""] do
    expectEq s!"built extensions: no additions on '{v}'" (additionalExtensions v) []
  let withEntry (m : Facts) (name : String) :=
    { m with extensions := m.extensions.push ⟨name, 1⟩ }
  for name in metadata do
    expectEq s!"built extensions: {name} only on the audited toolchain"
      (ids (withEntry honest name)) (if v437 Lean.versionString then [] else ["built:extension"])
  let withMetadata := metadata.foldl withEntry honest
  for name in ["Lean.Compiler.CSimp.ext.moduleSummary", "Lean.Meta.simpExtension.moduleSummary.extra",
      "Lean.Meta.structuralRecArgPosExt2", "Lean.externAttr", "Lean.Compiler.CSimp.ext"] do
    expect s!"built extensions: metadata cannot conceal {name}"
      ((violations (withEntry withMetadata name)).any fun v => v.rule == .extension && v.subject == name)
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let root ← IO.FS.realPath ctx.root
  let (results, twin, twinModule) ← IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let rs ← probes.mapM fun (n, src, want) => do
      return (n, want, ← readProbe root tmp leanPath n src)
    return (rs, ← readProbe root tmp leanPath "ProbeImportedTwin" probeImportedTwin,
      ← readProbe root tmp leanPath "ProbeImportedTwinModule" probeImportedTwinModule)
  for (n, want, got) in results do
    match got with
    | .ok m =>
      expectEq s!"built reader: {n}" (sorted (ids m)) (sorted want)
      if n == "ProbeHonest" && v437 Lean.versionString then
        for name in metadata do
          expect s!"built reader: honest probe writes {name}"
            (m.extensions.any fun e => e.name == name && e.entries > 0)
    | .error e => expect s!"built reader: {n}" false e
  match twin, twinModule with
  | .ok p, .ok m =>
    let plain := compiledNames (violations p)
    let missing := plain.removeAll (compiledNames (violations m))
    expect "built reader: a module's compiled names include its .ir file"
      (!plain.isEmpty && missing.isEmpty) s!"the module lacks {missing}"
  | .error e, _ | _, .error e => expect "built reader: the imported twin pair" false e
  let bad : Array (String × String) := #[("empty", ""), ("two lines", "{}\n{}\n"), ("not json", "x\n")]
  for (n, out) in bad do
    expect s!"built parse fails closed: {n}" ((BuiltScan.parse #[`M] out).toBool == false)
      s!"parsed {repr out}"
  let abs (p : FilePath) : IO Sandbox.AbsPath := do
    IO.ofExcept (Sandbox.AbsPath.parse (← IO.FS.realPath p).toString)
  for (n, prog, why) in [("exits non-zero", "/usr/bin/false", "exited with"),
      ("prints past the cap", "/usr/bin/yes", "more than")] do
    let got ← BuiltScan.readOne (Sandbox.reader (← abs prog) [] []) prog `M
    match got with
    | .ok _ => expect s!"built reader fails closed: a reader that {n}" false "it was read"
    | .error e => expectContains s!"built reader fails closed: a reader that {n}" e why
  match ← BuiltScan.readOne (Sandbox.reader (← abs "/usr/bin/true") [] []) "" `M with
  | .ok _ => expect "built reader fails closed: a reader that does not start" false "it was read"
  | .error e =>
    expectContains "built reader fails closed: a reader that does not start" e
      "the reader of M did not start: the command is empty"
  let other := (BuiltScan.factsToJson { honest with name := `Other }).compress
  expect "built parse fails closed: a line for another module"
    ((BuiltScan.parse #[`Models.Toy] other).toBool == false) "parsed a line for `Other`"
  let line := (BuiltScan.factsToJson honest).compress
  expect "built parse reads back the reader's line"
    ((BuiltScan.parse #[`Models.Toy] line).toOption == some #[honest]) line
  let priv := { honest with name := Name.mkNum `_private.Models.Toy 0 ++ `Models.Toy.x }
  expect "built parse keeps a numeric name component"
    ((BuiltScan.parse #[priv.name] (BuiltScan.factsToJson priv).compress).toOption == some #[priv])
    "a private name did not round-trip"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.BuiltCheck
