module

public import Lean
public import MitosGate.Built
public import MitosGate.Cheats
public import MitosGate.CoreBuild
public import MitosGate.CtorIdx
public import MitosGate.Sandbox
import all Lean.Data.Json.Basic

@[expose] public section

/-!
# The built check's reader and its caller

`mitos-gate built-scan MOD` is the reader. Gate 2 starts it in a sandbox of its own
(`Sandbox.reader`: no network, nothing writable, the judging directory read-only) after the
comparator passed, with `LEAN_PATH` set to the judging directory's build and core's packages. It
imports the module with `Lean.importModules` (`loadExts := false`, so no `[init]` of any module
runs) and prints one `Built.Facts` as one line of JSON. The verdict process never maps an `.olean`
that the judged build wrote: it parses the reader's line and applies `Built.violations`.
-/

namespace MitosGate.BuiltScan

open Lean Built

def kindOf : ConstantInfo → Kind
  | .defnInfo _ => .defn
  | .thmInfo _ => .thm
  | .opaqueInfo _ => .opaque
  | .axiomInfo _ => .axiom
  | .inductInfo _ => .induct
  | .ctorInfo _ => .ctor
  | .recInfo _ => .recursor
  | .quotInfo _ => .quot

def safetyOf : ConstantInfo → Safety
  | .defnInfo v => match v.safety with
    | .safe => .safe
    | .partial => .partial
    | .unsafe => .unsafe
  | c => if c.isUnsafe then .unsafe else .safe

/-- The names of `compiled` that a module other than `self` compiles too, by its `.olean` entries
or its `.ir` file. Importing at the private level loads every imported module's `.ir`. -/
def shadowedNames (env : Environment) (self : ModuleIdx) (compiled : Array Name) : Array Name :=
  Id.run do
    let own : Std.HashSet Name := compiled.foldl (·.insert ·) {}
    let mut found : Std.HashSet Name := {}
    for i in [0:env.header.moduleNames.size] do
      if i != self.toNat then
        for d in IR.declMapExt.getModuleEntries env i (level := .private) do
          if own.contains d.name then found := found.insert d.name
        for d in IR.declMapExt.getModuleIREntries env i do
          if own.contains d.name then found := found.insert d.name
    return compiled.filter found.contains

/-- What the reader reports for one judged module of `env`. -/
def observe (env : Environment) (mod : Name) : CoreM Facts := do
  let some idx := env.getModuleIdx? mod | throwError "built-scan: {mod} was not imported"
  let some data := env.header.moduleData[idx.toNat]? | throwError "built-scan: no data for {mod}"
  let pairs := Compiler.implementedByAttr.ext.getModuleEntries env idx (level := .private)
  let implementedBy ← pairs.mapM fun (d, t) => do
    return { decl := d, target := t, generated := ← CtorIdx.generatedCtorIdxImpl env d t }
  let compiled := (IR.declMapExt.getModuleEntries env idx (level := .private)).map (·.name)
  -- A module's `.olean` holds the compiled code of its `meta` closure and of what it exports;
  -- the rest is only in its `.ir` file. A plain file's two lists hold the same names.
  let compiled := compiled ++
    ((IR.declMapExt.getModuleIREntries env idx).map (·.name)).filter (!compiled.contains ·)
  return {
    name := mod
    consts := data.constants.map fun c => ⟨c.name, kindOf c, safetyOf c⟩
    extensions := data.entries.filterMap fun (n, es) =>
      if es.isEmpty then none else some ⟨n.toString, es.size⟩
    implementedBy
    compiled
    shadowed := shadowedNames env idx compiled }

/-! ## The line format -/

def kindTag : Kind → String
  | .defn => "defn" | .thm => "thm" | .opaque => "opaque" | .axiom => "axiom"
  | .induct => "induct" | .ctor => "ctor" | .recursor => "rec" | .quot => "quot"

def safetyTag : Safety → String
  | .safe => "safe" | .partial => "partial" | .unsafe => "unsafe"

def kinds : List Kind := [.defn, .thm, .opaque, .axiom, .induct, .ctor, .recursor, .quot]
def safeties : List Safety := [.safe, .partial, .unsafe]

def kindOfTag? (s : String) : Option Kind := kinds.find? (kindTag · == s)
def safetyOfTag? (s : String) : Option Safety := safeties.find? (safetyTag · == s)

theorem kindOfTag?_kindTag (k : Kind) : kindOfTag? (kindTag k) = some k := by
  cases k <;> rfl

theorem safetyOfTag?_safetyTag (s : Safety) : safetyOfTag? (safetyTag s) = some s := by
  cases s <;> rfl

def constToJson (c : Const) : Json :=
  Json.mkObj [("name", nameToJson c.name), ("kind", kindTag c.kind), ("safety", safetyTag c.safety)]

def constFromJson? (j : Json) : Except String Const := do
  let name ← nameFromJson? (← j.getObjVal? "name")
  let some kind := kindOfTag? (← (← j.getObjVal? "kind").getStr?) | throw "unknown constant kind"
  let some safety := safetyOfTag? (← (← j.getObjVal? "safety").getStr?) | throw "unknown safety"
  return { name, kind, safety }

def extToJson (e : ExtEntries) : Json := Json.mkObj [("name", e.name), ("entries", e.entries)]

def extFromJson? (j : Json) : Except String ExtEntries := do
  return { name := ← (← j.getObjVal? "name").getStr?, entries := ← (← j.getObjVal? "entries").getNat? }

def pairToJson (p : ImplPair) : Json :=
  Json.mkObj [("decl", nameToJson p.decl), ("target", nameToJson p.target), ("generated", p.generated)]

def pairFromJson? (j : Json) : Except String ImplPair := do
  return { decl := ← nameFromJson? (← j.getObjVal? "decl")
           target := ← nameFromJson? (← j.getObjVal? "target")
           generated := ← (← j.getObjVal? "generated").getBool? }

def factsToJson (m : Facts) : Json :=
  Json.mkObj
    [ ("module", nameToJson m.name),
      ("consts", .arr (m.consts.map constToJson)),
      ("extensions", .arr (m.extensions.map extToJson)),
      ("implemented_by", .arr (m.implementedBy.map pairToJson)),
      ("compiled", .arr (m.compiled.map nameToJson)),
      ("shadowed", .arr (m.shadowed.map nameToJson)) ]

def factsFromJson? (j : Json) : Except String Facts := do
  let name ← nameFromJson? (← j.getObjVal? "module")
  let consts ← (← (← j.getObjVal? "consts").getArr?).mapM constFromJson?
  let extensions ← (← (← j.getObjVal? "extensions").getArr?).mapM extFromJson?
  let implementedBy ← (← (← j.getObjVal? "implemented_by").getArr?).mapM pairFromJson?
  let compiled ← (← (← j.getObjVal? "compiled").getArr?).mapM nameFromJson?
  let shadowed ← (← (← j.getObjVal? "shadowed").getArr?).mapM nameFromJson?
  return { name, consts, extensions, implementedBy, compiled, shadowed }

theorem okBind {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

private theorem getStr?_str (x : String) : (Json.str x).getStr? = .ok x := rfl

private theorem getArr?_arr (xs : Array Json) : (Json.arr xs).getArr? = .ok xs := rfl

theorem constFromJson_constToJson (c : Const) : constFromJson? (constToJson c) = .ok c := by
  obtain ⟨n, k, s⟩ := c
  have g1 : (constToJson ⟨n, k, s⟩).getObjVal? "name" = .ok (nameToJson n) := rfl
  have g2 : (constToJson ⟨n, k, s⟩).getObjVal? "kind" = .ok (Json.str (kindTag k)) := rfl
  have g3 : (constToJson ⟨n, k, s⟩).getObjVal? "safety" = .ok (Json.str (safetyTag s)) := rfl
  simp only [constFromJson?, g1, g2, g3, okBind, getStr?_str, nameFromJson_nameToJson,
    kindOfTag?_kindTag, safetyOfTag?_safetyTag]
  rfl

private theorem extFromJson_extToJson (e : ExtEntries) : extFromJson? (extToJson e) = .ok e := rfl

theorem pairFromJson_pairToJson (p : ImplPair) : pairFromJson? (pairToJson p) = .ok p := by
  obtain ⟨d, t, g⟩ := p
  have g1 : (pairToJson ⟨d, t, g⟩).getObjVal? "decl" = .ok (nameToJson d) := rfl
  have g2 : (pairToJson ⟨d, t, g⟩).getObjVal? "target" = .ok (nameToJson t) := rfl
  have g3 : (pairToJson ⟨d, t, g⟩).getObjVal? "generated" = .ok (Json.bool g) := rfl
  have gb : (Json.bool g).getBool? = .ok g := rfl
  simp only [pairFromJson?, g1, g2, g3, gb, okBind, nameFromJson_nameToJson]
  rfl

theorem arrayMapM_map_ok {α β : Type} {f : β → Except String α} {g : α → β} {xs : Array α}
    (h : ∀ x ∈ xs, f (g x) = .ok x) : (xs.map g).mapM f = .ok xs := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_map,
    Cheats.mapM_map_ok (fun x hx => h x (Array.mem_toList_iff.mp hx))]
  rfl

/-- The verdict process reads back exactly the facts the reader printed. -/
theorem factsFromJson_factsToJson (m : Facts) : factsFromJson? (factsToJson m) = .ok m := by
  obtain ⟨n, cs, es, ps, comp, sh⟩ := m
  have hc := arrayMapM_map_ok (xs := cs) (fun c _ => constFromJson_constToJson c)
  have he := arrayMapM_map_ok (xs := es) (fun e _ => extFromJson_extToJson e)
  have hp := arrayMapM_map_ok (xs := ps) (fun p _ => pairFromJson_pairToJson p)
  have hcomp := arrayMapM_map_ok (xs := comp) (fun x _ => nameFromJson_nameToJson x)
  have hsh := arrayMapM_map_ok (xs := sh) (fun x _ => nameFromJson_nameToJson x)
  let j := factsToJson ⟨n, cs, es, ps, comp, sh⟩
  have g1 : j.getObjVal? "module" = .ok (nameToJson n) := rfl
  have g2 : j.getObjVal? "consts" = .ok (.arr (cs.map constToJson)) := rfl
  have g3 : j.getObjVal? "extensions" = .ok (.arr (es.map extToJson)) := rfl
  have g4 : j.getObjVal? "implemented_by" = .ok (.arr (ps.map pairToJson)) := rfl
  have g5 : j.getObjVal? "compiled" = .ok (.arr (comp.map nameToJson)) := rfl
  have g6 : j.getObjVal? "shadowed" = .ok (.arr (sh.map nameToJson)) := rfl
  simp only [factsFromJson?, j, g1, g2, g3, g4, g5, g6, okBind, getArr?_arr, nameFromJson_nameToJson,
    hc, he, hp, hcomp, hsh]
  rfl

/-! ## The reader (runs inside the sandbox) -/

/-- Reads the one module `mod` names, in the environment of its own imports, as it was built. One
import of all judged modules together fails when two of them declare one name, which each builds
alone (`golden_adequacy_own_model`), and that case must still reach gate 6. -/
def readerMain (mods : List String) : IO UInt32 := do
  let [mod] := mods | do
    IO.eprintln "usage: mitos-gate built-scan <module>"
    return 2
  initSearchPath (← findSysroot)
  let m := mod.toName
  let env ← importModules #[{ module := m }] {} (trustLevel := 0) (loadExts := false)
    (level := .private)
  let o ← (observe env m).toIO' { fileName := "<built-scan>", fileMap := default } { env }
  IO.println (factsToJson o).compress
  return 0

/-! ## The caller (the verdict process) -/

/-- The reader's facts for `n` from its line `l`; `.error` unless the line parses and names `n`. -/
def parseLine (l : String) (n : Name) : Except String Facts :=
  match Json.parse l >>= factsFromJson? with
  | .ok m => if m.name == n then .ok m else .error s!"the reader answered {m.name} for {n}"
  | .error e => .error s!"the reader's line for {n} does not parse: {e}"

theorem parseLine_name {l : String} {n : Name} {m : Facts} (h : parseLine l n = .ok m) :
    m.name = n := by
  unfold parseLine at h
  split at h
  · split at h
    · rename_i hn; cases h; exact eq_of_beq hn
    · cases h
  · cases h

/-- One line per module asked, in order. Anything else fails closed. -/
def parseLines : List String → List Name → Except String (List Facts)
  | [], [] => .ok []
  | l :: ls, n :: ns =>
    match parseLine l n, parseLines ls ns with
    | .ok m, .ok ms => .ok (m :: ms)
    | .error e, _ => .error e
    | _, .error e => .error e
  | ls, ns => .error s!"the reader printed {ls.length} more or {ns.length} fewer lines than the modules asked"

theorem parseLines_names : ∀ {ls : List String} {ns : List Name} {ms : List Facts},
    parseLines ls ns = .ok ms → ms.map (·.name) = ns
  | [], [], ms, h => by simp only [parseLines] at h; cases h; rfl
  | [], _ :: _, _, h => by simp [parseLines] at h
  | _ :: _, [], _, h => by simp [parseLines] at h
  | l :: ls, n :: ns, ms, h => by
    simp only [parseLines] at h
    split at h
    · rename_i m ms' hm hms
      cases h
      simp [parseLine_name hm, parseLines_names hms]
    · cases h
    · cases h

def parse (asked : Array Name) (out : String) : Except String (Array Facts) :=
  (parseLines ((out.splitOn "\n").filter (!·.isEmpty)) asked.toList).map List.toArray

/-- A parse names exactly the modules asked, in order: a reader cannot answer for another
module, or leave one out. -/
theorem parse_names {asked : Array Name} {out : String} {ms : Array Facts}
    (h : parse asked out = .ok ms) : ms.map (·.name) = asked := by
  unfold parse at h
  cases hp : parseLines ((out.splitOn "\n").filter (!·.isEmpty)) asked.toList with
  | error e => simp [hp, Except.map] at h
  | ok l =>
    simp only [hp, Except.map, Except.ok.injEq] at h
    subst h
    apply Array.ext'
    simp [parseLines_names hp]

/-- The most bytes of reader output the caller reads. -/
def outputCap : Nat := 64 * 1024 * 1024

/-- `Sandbox.reader` over the judging directory: `LEAN_PATH` is the judged build, then the shared
build of core, then each of core's packages, then the toolchain. -/
def readerPolicy (dir : System.FilePath) (b : Builds) : IO Sandbox.Policy := do
  let sysroot ← findSysroot
  let abs (p : System.FilePath) : IO Sandbox.AbsPath := do
    IO.ofExcept (Sandbox.AbsPath.parse (← IO.FS.realPath p).toString)
  let dir ← IO.FS.realPath dir
  let packages ← IO.FS.realPath b.packages
  let core ← IO.FS.realPath b.core
  let pkgs := (← packages.readDir).qsort (·.fileName < ·.fileName)
  let libs := #[dir / ".lake" / "build" / "lib" / "lean", core / ".lake" / "build" / "lib" / "lean"] ++
    pkgs.map (fun p => p.path / ".lake" / "build" / "lib" / "lean") ++ #[sysroot / "lib" / "lean"]
  let reads ← [sysroot, dir, core, packages].mapM abs
  return Sandbox.reader (← abs (← IO.appPath)) reads
    [("LEAN_PATH", ":".intercalate (libs.toList.map toString)), ("LEAN_SYSROOT", sysroot.toString)]

/-- Reads `h` until its end or until more than `cap` bytes came, whichever is first. -/
partial def readCapped (h : IO.FS.Handle) (cap : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size > cap then return acc
  let chunk ← h.read 65536
  if chunk.isEmpty then return acc
  readCapped h cap (acc ++ chunk)

/-- Reads `h` to its end and keeps its first `keep` bytes. -/
partial def drainKeep (h : IO.FS.Handle) (keep : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return acc
  drainKeep h keep (if acc.size < keep then acc ++ chunk.extract 0 (keep - acc.size) else acc)

/-- Runs `exe built-scan mod` under `policy`, started by `Sandbox.spawn`, and parses its line. One
reader process per judged module keeps memory that of one import, and no module's import can
disturb another's. The caller reads at most `outputCap` bytes of output and kills a reader that
prints more. A launch that `Sandbox.spawn` refuses is an error, as a reader that fails is. -/
def readOne (policy : Sandbox.Policy) (exe : String) (mod : Name) : IO (Except String Facts) := do
  let child ← match ← Sandbox.spawn policy exe #["built-scan", mod.toString (escape := false)] with
    | .ok child => pure child
    | .error rs => return .error s!"the reader of {mod} did not start: {Sandbox.Refusal.describe rs}"
  let err ← IO.asTask (drainKeep child.stderr 2000) .dedicated
  let out ← readCapped child.stdout outputCap
  if out.size > outputCap then
    child.kill
    let _ ← child.wait
    return .error s!"the reader of {mod} printed more than {outputCap} bytes"
  let code ← child.wait
  let err := match ← IO.wait err with
    | .ok b => (String.fromUTF8? b).getD "(stderr is not UTF-8)"
    | .error e => toString e
  if code != 0 then return .error s!"the reader of {mod} exited with {code}: {err}"
  let some text := String.fromUTF8? out | return .error s!"the reader of {mod} printed bytes that are not UTF-8"
  return (parse #[mod] text).map (·[0]!)

/-- The built check for `Accept.builtGate`: every violation of every judged module, or `.error`
(no judgment) when a reader failed. -/
def check (dir : System.FilePath) (b : Builds) (mods : Array Name) :
    IO (Except String (Array Violation)) := do
  let policy ← readerPolicy dir b
  let exe := (← IO.appPath).toString
  let mut vs := #[]
  for mod in mods do
    match ← readOne policy exe mod with
    | .ok m => vs := vs ++ violations m
    | .error e => return .error e
  return .ok vs

end MitosGate.BuiltScan
