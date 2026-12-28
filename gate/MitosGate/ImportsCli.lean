module

public import MitosGate.Imports
public import MitosGate.Lint
public import MitosGate.Util

@[expose] public section

namespace MitosGate.ImportsCli

open Imports (allowedFor)

def checkSource (allowed : List String) (src : String) : IO (Array Lint.Violation) := do
  match ← Lint.headerSyntax src with
  | .error v => return #[v]
  | .ok (fm, header) => return Lint.importRules fm header allowed .infrastructure

def checkFile (file : System.FilePath) (allowed : List String) : IO (Array String) := do
  return (← checkSource allowed (← IO.FS.readFile file)).map (·.render file.toString)

/-- The modules that `src` imports, read from its header as Lake reads it. -/
def headerModules (src : String) : IO (Except String (Array Lean.Name)) := do
  match ← Lint.headerSyntax src with
  | .error _ => return .error "its header does not parse"
  | .ok (_, header) =>
    let mut ns : Array Lean.Name := #[]
    for imp in header[2].getArgs do
      if let .ident _ _ n _ := imp[4] then
        ns := ns.push n
    return .ok ns

def check (dir : System.FilePath)
    (skipDirs : List System.FilePath := []) : IO (Array String) := do
  if !(← dir.isDir) then return #[]
  let files ← dir.walkDir fun path => pure (!skipDirs.contains path)
  let files := (files.filter (·.extension == some "lean")).qsort (·.toString < ·.toString)
  let mut out := #[]
  for f in files do
    out := out ++ (← checkFile f (allowedFor f))
  return out

/-- The files under `dir` that name the vendored parser, except those `exempt` (by their path
components below `dir`) lets name it. -/
def mentionsVendor (dir : System.FilePath) (exempt : List String → Bool) : IO (Array String) := do
  let mut out := #[]
  for f in ← leanFiles dir do
    let rel := f.components.drop dir.components.length
    unless exempt rel do
      if (← IO.FS.readFile f).contains Imports.vendorName then
        out := out.push
          s!"{f}: {Imports.vendorName} may appear only under gate/vendor/ or in {Imports.seamFile}"
  return out

def checkSeam (gateDir : System.FilePath) : IO (Array String) :=
  mentionsVendor gateDir fun rel =>
    rel.head? == some "vendor" || rel == Imports.seamFile.components.drop 1

/-- `gate-test/` has no vendored copy and no seam, so none of its files may name the parser. -/
def checkTestSeam (testDir : System.FilePath) : IO (Array String) :=
  mentionsVendor testDir fun _ => false

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | [] =>
    let vs ← check "core" ["core" / ".lake"]
    let vs := vs ++ (← check "gate")
    let vs := vs ++ (← checkSeam "gate")
    let vs := vs ++ (← check "gate-test")
    let vs := vs ++ (← checkTestSeam "gate-test")
    let vs := vs ++ (← check "tools")
    let vs ← if ← (System.FilePath.mk "tools").isDir then do
      pure (vs ++ (← checkTestSeam "tools"))
    else pure vs
    for v in vs do IO.println (ciLine v)
    IO.println s!"{vs.size} import violation(s) in core/, gate/, gate-test/ and tools/"
    return if vs.isEmpty then 0 else 1
  | ["--policy"] =>
    for line in Imports.describe do IO.println line
    return 0
  | _ => IO.eprintln usage; return 2

end MitosGate.ImportsCli
