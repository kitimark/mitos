import Text

/-!
# The files of a Lean project, as Lean built them

This finds the compiled files of each source, says whether they are fresh, and which file can import which.
-/

set_option autoImplicit false

open Lean

/-- One Lean file of the project. `base` is its compiled files without their last extension. -/
structure Source where
  path : String
  base : Option String

structure Read where
  path : String
  package : String
  mod : ModuleData
  index : Server.Ilean
  /-- Why it is not to be trusted. -/
  old : Option String
  text : String
  /-- The text without its comments. -/
  code : String
  /-- The hash of the text that it was built from. -/
  of : String

def run (root cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args, cwd := some root }
  if out.exitCode != 0 then throw (.userError s!"{cmd}: {out.stderr}")
  return out.stdout

/-- Lake's trace of a file: the path and the hash of the source that it was built from. -/
def traced (trace : Json) : Option (String × String) := do
  let inputs ← (trace.getObjVal? "inputs").toOption.bind (·.getArr?.toOption)
  inputs.findSome? fun i => do
    let .arr #[.str p, .str h] := i | none
    if p.endsWith ".lean" then some (p, h) else none

/-- The file that a trace is about. It has the whole path, and the build can come from a folder of another place. So this is the file
with this path, or else the one with the longest path that `path` ends with. -/
def builtFrom (root path : String) (files : List String) : Option String :=
  (files.find? fun f => s!"{root}/{f}" == path).orElse fun _ =>
    (files.filter fun f => path.endsWith s!"/{f}").foldl (init := none) fun best f => if best.any (·.length ≥ f.length) then best else some f

#guard builtFrom "/r" "/r/sub/Lone.lean" ["Lone.lean", "sub/Lone.lean"] == some "sub/Lone.lean"
#guard builtFrom "/r" "/r/sub/Lone.lean" ["Lone.lean"] == some "Lone.lean"
#guard builtFrom "/x/sub" "/x/sub/Lone.lean" ["sub/Lone.lean", "Lone.lean"] == some "Lone.lean"
#guard builtFrom "/r" "/ci/sub/Lone.lean" ["Lone.lean", "sub/Lone.lean"] == some "sub/Lone.lean"

/-- The compiled files that Lake made from `rel`, a path below its package. The source folder of a library is not
known, so each end of the path is tried, and the trace says whether it is the right one. `files` are all of the project. -/
def compiled (root package rel : String) (files : List String) : IO (Option (String × String)) := do
  let full := if package == "" then rel else s!"{package}/{rel}"
  let mut parts := rel.splitOn "/"
  while !parts.isEmpty do
    let base := s!"{root}/{if package == "" then "" else package ++ "/"}.lake/build/lib/lean/{((("/".intercalate parts).dropEnd 5).copy)}"
    if ← System.FilePath.pathExists (base ++ ".trace") then
      if let some (p, h) := (Json.parse (← IO.FS.readFile (base ++ ".trace"))).toOption.bind traced then
        if builtFrom root p files == some full then return some (base, h)
    parts := parts.tail
  return none

/-- As Lake makes it: line ends do not count. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- The nearest package that a file is in. `packages` has the nearest first. -/
def packageOf (packages : List String) (path : String) : Option String :=
  packages.find? fun p => p == "" || path.startsWith (p ++ "/")

def load (root : String) (packages files : List String) (path : String) : IO (Except String Read) := do
  let some package := packageOf packages path | return .error "is not built"
  let rel := if package == "" then path else (path.drop (package.length + 1)).copy
  let some (base, h) ← compiled root package rel files | return .error "is not built"
  try
    let parts ← [".olean", ".olean.server", ".olean.private"].filterMapM fun e => do
      let f := System.FilePath.mk (base ++ e)
      return if ← f.pathExists then some f else none
    let mods ← readModuleDataParts parts.toArray
    let some mod := mods.back? | return .error "is not built"
    let index ← Server.Ilean.load (base ++ ".ilean")
    let text ← IO.FS.readFile s!"{root}/{path}"
    return .ok ⟨path, package, mod.1, index, if textHash text == h then none else some "changed since it was built", text, bare text, h⟩
  catch e => return .error s!"cannot be read: {((toString e).take 200).copy}"
