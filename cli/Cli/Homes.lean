module

public import Cli.Wired
meta import Cli.Repo
meta import Cli.Found

public section

/-!
# Which names are in a folder

`Mitos/Direct.lean` asks that no name of the folder is left out. So a name that nobody can place counts as one of it.
-/

namespace Cli
open Mitos

/-- A folder or a file, from the root of the repository. The empty name is all of it. -/
structure Scope where
  at_ : String := ""
  isFile : Bool := false
  deriving Repr

/-- A path as its names, so that a folder above another one is a prefix. -/
abbrev Path := List String

def pathOf (s : String) : Path := if s == "" then [] else s.splitOn "/"

/-- The path without the ending of the file. A module of TypeScript has this name. -/
def Path.stem (f : Path) : Path := match f.getLast? with
  | none => []
  | some n => f.dropLast ++ [match n.splitOn "." with | [] | [_] => n | ps => ".".intercalate ps.dropLast]

def Scope.path (c : Scope) : Path := pathOf c.at_

def Scope.hasFile (c : Scope) (f : String) : Bool := c.path.isPrefixOf (pathOf f)

/-- Whether something right in this folder can be in the scope. In TypeScript the file without its ending is the folder, and `a.d.ts` can be `a`. -/
def Scope.hasFolder (c : Scope) (d : String) : Bool :=
  let (at_, d) := (c.path, pathOf d)
  at_.isPrefixOf d || c.isFile && (d == at_.stem || d == at_.dropLast ||
    d.dropLast == at_.dropLast && (at_.getLastD "").startsWith (d.getLastD "" ++ "."))

/-- The same for something in the folder or below it. -/
def Scope.meets (c : Scope) (d : String) : Bool := c.hasFolder d || (pathOf d).isPrefixOf c.path

#guard (⟨"a/b", false⟩ : Scope).hasFile "a/b/c.go" && !(⟨"a/b", false⟩ : Scope).hasFile "a/bc/c.go"
#guard (⟨"a/b", false⟩ : Scope).meets "a" && !(⟨"a/b", false⟩ : Scope).hasFolder "a" && !(⟨"a/b", false⟩ : Scope).meets "a/c"
#guard (⟨"a/b.go", true⟩ : Scope).hasFolder "a" && !(⟨"a/b.go", true⟩ : Scope).hasFolder ""
#guard (⟨"b.go", true⟩ : Scope).hasFolder "" && (⟨"a/b.ts", true⟩ : Scope).hasFolder "a/b"
#guard (⟨"a/b.d.ts", true⟩ : Scope).hasFolder "a/b" && (⟨"", false⟩ : Scope).hasFile "a" && (⟨"", false⟩ : Scope).hasFolder "" && !(⟨"a/b.ts", true⟩ : Scope).hasFolder "c/b"

/-- What says where a name is. -/
structure Homes where
  read : List Found
  files : Std.HashSet String
  /-- Folders with a file right in them, and files without their ending. -/
  folders : Std.HashSet String
  /-- What the names start with in a Go package of tests next to the one of a folder: `api_test` for `api`. -/
  tests : Std.HashSet String := {}
  /-- What the names of a Go package at the root start with: the end of its path. -/
  top : Option String

def stem (f : String) : String :=
  let parts := f.splitOn "/"
  let name := ((parts.getLastD "").splitOn ".")
  "/".intercalate (parts.dropLast ++ [if name.length > 1 then ".".intercalate name.dropLast else name.headD ""])

def folderOf (f : String) : String := "/".intercalate (f.splitOn "/").dropLast

/-- The path of the module that a `go.mod` describes. -/
def modulePath (goMod : String) : Option String :=
  (((lines goMod).map (·.replace "\t" " ")).find? (·.startsWith "module ")).map fun l =>
    ((((l.splitOn "//").headD "").trimAscii.copy.splitOn " ").getLastD "").replace "\"" ""

def Wired.homes (w : Wired) (root : String) : IO Homes := do
  let top ← if w.files.contains "go.mod" then do
      pure <| (modulePath (← IO.FS.readFile s!"{root}/go.mod")).map fun path => (path.splitOn "/").getLastD ""
    else pure none
  -- Git can ignore code that was made here. The readers read it all the same.
  let known := Std.HashSet.ofList (w.files.flatMap fun f => [folderOf f, stem f])
  let seen := w.read.foldl (init := (∅ : Std.HashSet String)) fun s f => f.links.foldl (fun s l => s.insert l.place.path) s
  let made ← (unique (seen.toList.map folderOf)).filterM fun d =>
    if d == "" || d.startsWith "/" || known.contains d then pure false else System.FilePath.isDir s!"{root}/{d}"
  return { read := w.read, files := .ofList w.files, folders := known.insertMany made, top
           tests := .ofList ((w.files.filter (·.endsWith "_test.go")).map fun f => folderOf f ++ "_test") }

/-- The files or folders that can have a name. Two names can look alike, so it can be more than one, and none if nobody knows. -/
inductive Home where
  | file (f : String)
  | folder (d : String)

def Homes.of (h : Homes) (n : String) : List Home :=
  if h.files.contains n then [.file n] else
  -- A reader can sort names by a mark in place of a file, such as `/kept`. That says nothing about where they are.
  match (h.read.flatMap (·.homesOf n)).filter (!·.startsWith "/") with
  | f :: fs => (f :: fs).map .file
  | [] =>
    let parts := n.splitOn "."
    let starts := (List.range parts.length).map fun i => ".".intercalate (parts.take (i + 1))
    (starts.filter fun d => d != "" && h.folders.contains d).map .folder ++ (starts.filter h.tests.contains).map (fun d => .folder (d.dropEnd "_test".length).copy) ++
      if h.top.any fun t => n.startsWith (t ++ ".") || n.startsWith (t ++ "_test.") then [.folder ""] else []

/-- Nobody knows a file for it: code of a library, or a thing that is no code. -/
def Homes.unknown (h : Homes) (n : String) : Bool := (h.of n).isEmpty

/-- Whether a name can be in the scope. One whose file nobody knows can. -/
def Homes.inScope (h : Homes) (c : Scope) (n : String) : Bool :=
  c.at_ == "" || match h.of n with
    | [] => true
    | hs => hs.any fun | .file f => c.hasFile f | .folder d => c.hasFolder d

/-- Whether a region can have a name of the scope. For a group the program knows its files or its folders. -/
def Homes.region (h : Homes) (c : Scope) : Region → Bool
  | .any => true
  | .name n => h.inScope c n
  | .group g => c.at_ == "" || match h.read.findSome? (·.groups[g]?) with
    | none => true
    | some g => g.files.all (·.toList.any c.hasFile) && g.under.all (·.any fun d =>
        !(h.folders.contains d || h.files.any (below d)) || h.top == some d || c.meets d)

end Cli
