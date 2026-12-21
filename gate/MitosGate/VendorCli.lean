module

public import Lean.Parser.Module
public import MitosGate.Util
public import MitosGate.Vendor

@[expose] public section

namespace MitosGate.Vendor

open System (FilePath)
open Imports (vendorName)

def plain (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: cs => !c.isDigit && word c && cs.all word

/-- The pinned parser handles comments, including nesting. Restrict its grammar to
one import per line, optional public/meta, and the reviewed external modules.
Do not load the imported modules or run the body. -/
def imports (ctx : Lean.Parser.InputContext) (header : Lean.Syntax)
    (stop : String.Pos.Raw) : Except String (List String) := do
  let line := fun p => (ctx.fileMap.toPosition p).line
  let bad := fun i => s!"{ctx.fileName}:{i}: unsupported import header"
  unless header[0].getNumArgs == 1 && header[1].getNumArgs == 0 do throw (bad 1)
  let mut last := line (header[0].getTailPos?.getD 0)
  let mut localFiles := []
  for imp in header[2].getArgs do
    let n := line (imp.getPos?.getD 0)
    let .ident _ raw name _ := imp[4] | throw (bad n)
    let text := raw.toString
    unless last < n && n == line (imp.getTailPos?.getD 0) &&
        imp[3].getNumArgs == 0 && plain text && text == name.toString do
      throw (bad n)
    if text.startsWith (vendorName ++ ".") then
      localFiles := modulePath text :: localFiles
    else unless ["Lean", "Lean.Elab.Declaration", "Std.Data.HashMap", "Std.Data.HashSet"].contains text do
      throw (bad n)
    last := n
  -- The header parser can leave an incomplete modifier at the start of the body.
  if stop < ctx.endPos then
    let some pos := ctx.inputString.pos? stop | throw (bad last)
    let body := ctx.inputString.sliceFrom pos
    let next := (body.takeWhile word).copy
    if line stop == last || body.startsWith "/-" ||
        ["module", "prelude", "public", "meta", "import"].contains next then
      throw (bad (line stop))
  return localFiles.reverse

def readImports (path text : String) : IO (List String) := do
  let ctx := Lean.Parser.mkInputContext text path
  let (header, state, messages) ← Lean.Parser.parseHeader ctx
  if let some m := messages.toList.find? (·.severity == .error) then
    let err ← m.data.toString
    let reason := if err.contains "unterminated comment" then "unterminated header comment"
      else s!"unsupported import header: {err}"
    throw <| IO.userError s!"{path}:{m.pos.line}: {reason}"
  IO.ofExcept (imports ctx header.raw state.pos)

/-- Traverse without following symlinks. The metadata exclusion covers all of
gate/vendor, including siblings of the pinned library. -/
partial def walk (dir : FilePath) : IO (List String) := do
  let mut files := []
  for e in ← dir.readDir do
    if e.fileName == "lean-toolchain" || e.fileName.startsWith "lakefile." ||
        e.fileName == "lake-manifest.json" then
      throw <| IO.userError s!"forbidden build metadata {e.path}"
    match (← e.path.symlinkMetadata).type with
    | .symlink => throw <| IO.userError s!"symlink {e.path}"
    | .dir => files := (← walk e.path) ++ files
    | .file =>
      if e.path.toString.startsWith (root ++ "/") then
        files := relativeTo root e.path :: files
    | _ => throw <| IO.userError s!"nonregular file {e.path}"
  return files

def readText (path : FilePath) : IO String := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile path)
    | throw <| IO.userError s!"invalid UTF-8 in {path}"
  if text.contains '\x00' then throw <| IO.userError s!"NUL in {path}"
  return text

def observe (name : String) : IO File := do
  let path := root ++ "/" ++ name
  unless (← runOutput "test" #["-x", path]).exitCode == 1 do
    throw <| IO.userError s!"{path} is missing or executable"
  let text ← readText path
  let hash ← runOutput "git" #["hash-object", "--no-filters", "--stdin"] none (some text)
  let id := hash.stdout.trimAscii.copy
  unless hash.exitCode == 0 && objectId id do throw <| IO.userError s!"cannot hash {path}"
  if name == "LICENSE" then return ⟨(name, id), [], []⟩
  return ⟨(name, id), ← readImports path text, inventory (name.drop (vendorName.length + 1)).copy text⟩

def cli : IO UInt32 := do
  try
    for dir in ["gate", "gate/vendor", root] do
      unless (← (FilePath.mk dir).symlinkMetadata).type == .dir do
        throw <| IO.userError s!"{dir} is missing or linked"
    let files ← walk "gate/vendor"
    for name in ["PIN", "MANIFEST", "LICENSE"] do
      unless files.contains name do throw <| IO.userError s!"{root}/{name} is missing"
    let branch ← IO.ofExcept (pin (← readText (root ++ "/PIN")))
    unless (← runOutput "git" #["check-ref-format", "refs/heads/" ++ branch]).exitCode == 0 do
      throw <| IO.userError s!"{root}/PIN has an invalid branch"
    let declared ← IO.ofExcept (manifest (← readText (root ++ "/MANIFEST")))
    let names := (files.filter fun p => p != "PIN" && p != "MANIFEST").mergeSort
    unless names == declared.files.map Prod.fst do
      throw <| IO.userError (difference (declared.files.map Prod.fst) names)
    let observed ← names.mapM observe
    if let some msg := check declared observed then throw <| IO.userError msg
    IO.println s!"vendor: {(graph observed).paths.length} modules, bytes and startup inventory checked"
    return 0
  catch e =>
    IO.eprintln (ciLine s!"vendor: {e}")
    return 1

end MitosGate.Vendor
