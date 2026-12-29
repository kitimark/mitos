import Packages

/-! # Which file imports which, what it can reach, and which build is old because of another -/

set_option autoImplicit false

open Lean

/-- Which files each file imports, by their numbers. Two packages can have a module with one name, so its own package
comes first, and then the ones that it `needs`. If that does not settle it, each of them counts. `known` is the module of
a file that was read. The module of another file is some end of its path. -/
def importsOf (needs : Std.HashMap String (List String)) (files : Array (String × String × Option Name × Option (Array Name))) : Array (Array Nat) := Id.run do
  let mut byModule : Std.HashMap String (Array Nat) := {}
  for ((path, _, known, _), i) in files.zipIdx do
    match known with
    | some m => byModule := byModule.insert (plainName m) ((byModule.getD (plainName m) #[]).push i)
    | none => pure ()
    do
      let mut parts := ((path.dropEnd 5).copy).splitOn "/"
      while !parts.isEmpty do
        let m := ".".intercalate parts
        -- Another package can know a file by another name, if its `srcDir` is another folder.
        unless known.map plainName == some m do byModule := byModule.insert m ((byModule.getD m #[]).push i)
        parts := parts.tail
  return files.map fun (_, package, _, imports) => (imports.getD #[]).flatMap fun m =>
    let all := byModule.getD (plainName m) #[]
    let near := all.filter fun i => files[i]!.2.1 == package
    if near.any fun i => files[i]!.2.2.1 == some m then near else
      -- A folder of a package can be a package too, and the module is still found by its path.
      let path := "/".intercalate ((plainName m).splitOn ".") ++ ".lean"
      let near := all.filter fun i => (needs[package]?).any fun ps => ps.contains files[i]!.2.1 ||
        ps.any fun p => files[i]!.1 == (if p == "" then path else s!"{p}/{path}")
      if near.isEmpty then all else near

/-- What a file can reach through imports, itself included. -/
def reachOf (imports : Array (Array Nat)) (start : Nat) : Std.HashSet Nat := Id.run do
  let mut seen := (∅ : Std.HashSet Nat).insert start
  let mut todo := [start]
  for _ in [0:imports.size] do
    let i :: rest := todo | break
    todo := rest
    for j in imports[i]! do
      unless seen.contains j do
        seen := seen.insert j
        todo := j :: todo
  return seen

/-- A build is as old as the oldest one that it rests on. -/
def oldOf (reads : Array Read) (compiledImports : Array (Array Nat)) : Std.HashMap Nat String := Id.run do
  let mut old : Std.HashMap Nat String := {}
  for (r, i) in reads.zipIdx do if r.old.isSome then old := old.insert i r.path
  let mut more := true
  while more do
    more := false
    for i in [0:reads.size] do
      unless old.contains i do
        if let some o := compiledImports[i]!.findSome? (old[·]?) then
          old := old.insert i o
          more := true
  return old
