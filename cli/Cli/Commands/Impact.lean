module

public import Cli.Commands.Known
public import Cli.Commands.Hunk
public import Cli.Commands.Checks

public section

/-!
# `mitos impact`: what a change touches, and what has to be built or run again

All declarations that changed are one question. It is asked twice: over what runs, as `ask --back`, and over who names what, as `uses` and then on, since a type is no step of a run.
It never says that a test can be left out.
-/

namespace Cli.Commands
open Mitos

/-- A test, also one of Lean, where a folder says so: `Test/`, `tests/`, `CliTest/`. -/
def isTestFile (f : String) : Bool := inTest f || f.endsWith ".lean" && (f.splitOn "/").dropLast.any fun p => p.toLower.endsWith "test" || p.toLower.endsWith "tests"

/-- Whether this code starts a program. What that does, no reader follows. -/
def startsProgram (code : String) : Bool := ["IO.Process.output", "IO.Process.spawn", "IO.Process.run", "exec.Command", "child_process", "spawnSync(", "execFile", "execSync("].any fun w => (code.splitOn w).length > 1

/-- A line that says nothing to a compiler. -/
private def idle (l : String) : Bool := let t := l.trimAscii.copy; t == "" || ["//", "--", "/*", "*", "/-", "-/"].any (t.startsWith ·)

/-- Names by folder, as `a/b: X, Y`. -/
private def byFolder (rows : List (String × String)) (most : Nat) : List String :=
  (unique (rows.map (·.1))).map fun f =>
    let own := unique ((rows.filter (·.1 == f)).map (·.2))
    s!"  {if f == "" then "." else f}: {", ".intercalate (own.take most)}{if own.length > most then s!" and {own.length - most} more (--all)" else ""}"

/-- What of a change has a name. -/
private structure Changed where
  decls : List Decl := []
  /-- They are gone, with their file. -/
  gone : List (String × String) := []
  /-- A line outside of a declaration can change all of its file. -/
  wide : List String := []
  /-- No reader has anything to say of them. -/
  other : List String := []

private def changedIn (root : String) (hs : List Hunk) (now : List Parsed) : IO Changed := do
  let mut out : Changed := {}
  let there := Std.HashSet.ofList (now.flatMap fun p => p.decls.map (·.name))
  let text := Std.HashMap.ofList (now.map fun p => (p.file, p))
  -- The old files, in a folder of their own, for the same parsers.
  let olds := unique ((hs.filter fun h => h.old != "" && h.oldMany > 0 && h.blob.any (· != '0') && showers.any (·.reads h.old)).map fun h => (h.old, h.blob))
  let old ← IO.FS.withTempDir fun dir => do
    for (f, blob) in olds do
      if let some d := (dir / f).parent then IO.FS.createDirAll d
      IO.FS.writeFile (dir / f) (← sh "git" #["cat-file", "blob", blob] root)
    if olds.isEmpty then pure [] else (·.1) <$> parse dir.toString (olds.map (·.1))
  let before := Std.HashMap.ofList (old.map fun p => (p.file, p))
  let mut mine : Array Decl := #[]
  let mut gone : Array (String × String) := #[]
  for h in hs do
    let file := if h.new == "" then h.old else h.new
    if !showers.any (·.reads file) then out := { out with other := out.other ++ [file] }; continue
    if let some p := text[h.new]? then
      for n in (List.range h.newMany).map (h.newFirst + ·) do
        match Decl.around p.decls n with
        | some d => if !(d.kind == .unnamed && d.file.endsWith ".go" && d.name.startsWith "import") then mine := mine.push d
        | none => unless idle (p.text.getD (n - 1) "") || h.new.endsWith ".go" do out := { out with wide := out.wide ++ [h.new] }
    if let some p := before[h.old]? then
      for n in (List.range h.oldMany).map (h.oldFirst + ·) do
        match Decl.around p.decls n with
        | some d =>
          if d.kind != .named then continue
          if there.contains d.name then
            if let some e := ((text[h.new]?).map (·.decls)).bind (·.find? (·.name == d.name)) then mine := mine.push e
          else gone := gone.push (d.name, h.old)
        | none => unless idle (p.text.getD (n - 1) "") || h.old.endsWith ".go" || h.new == "" do out := { out with wide := out.wide ++ [h.new] }
  let wide := unique out.wide
  let all := wide.flatMap fun f => ((text[f]?).map (·.decls)).getD [] |>.filter (·.kind == .named)
  return { decls := ((mine.toList ++ all).foldl (init := ((∅ : Std.HashSet (String × Nat × Nat)), #[])) fun (seen, out) d => if seen.contains d.place then (seen, out) else (seen.insert d.place, out.push d)).2.toList, gone := unique gone.toList, wide, other := unique out.other }

/-- The declarations that have the text of one of these files: `include_str "a" / "b.ts"` in Lean, and `//go:embed` in Go. A change of the file is one of them. -/
private def holders (ps : List Parsed) (files : List String) : List (Decl × String) :=
  ps.flatMap fun p => p.decls.filterMap fun d =>
    if d.kind != .named then none else
      let ls := (p.text.extract (d.first - 1) d.last).toList.filter fun l => (l.splitOn "include_str").length > 1 || (l.splitOn "//go:embed").length > 1
      let holds (f : String) := let ws := f.splitOn "/"; let name := ws.getLastD ""; let up := (ws.dropLast).getLastD ""
        ls.any fun l => if p.file.endsWith ".go" then folderOf p.file == folderOf f && (l.splitOn name).length > 1 || (l.splitOn "*").length > 1 && f.startsWith (folderOf p.file ++ "/") else (l.splitOn (name ++ "\"")).length > 1 && (up == "" || hasWord up l)
      (files.find? holds).map (d, ·)

def impact (args : List String) : IO UInt32 := do
  let o ← options "impact" args
  let root ← root
  let range ← match o.names with | [] => pure "HEAD" | [r] => pure r | _ => throw (.userError "impact takes one range of Git, such as main...HEAD, or nothing for what is not committed")
  let ends := range.splitOn ".."
  let to := if ends.length > 1 then (((ends.getLastD "").dropPrefix? ".").map (·.copy)).getD (ends.getLastD "") else ""
  let diff ← sh "git" #["-c", "core.quotePath=false", "diff", "-U0", "-M", "--no-color", "--no-ext-diff", "--no-prefix", "--full-index", range, "--"] root
  let onDisk ← files root
  let fresh ← if ends.length > 1 then pure [] else (·.filter (· != "")) <$> (·.splitOn "\x00") <$> sh "git" #["ls-files", "-oz", "--exclude-standard"] root
  let fresh ← fresh.mapM fun f => return { old := "", new := f, newFirst := 1, newMany := ((← Cli.textOf s!"{root}/{f}").getD "" |>.splitOn "\n").length : Hunk }
  let hs := hunksOf diff ++ fresh
  if hs.isEmpty then IO.println s!"Nothing changed in {range}."; return 0
  -- The text of each file of code that is read: who is a test, a theorem, or starts a program.
  let touched := unique (hs.map fun h => if h.new == "" then h.old else h.new)
  let out ← IO.Process.output { cmd := "git", cwd := some root, args := #["grep", "--untracked", "-lzE", "include_str|//go:embed", "--", "*.lean", "*.go"] }
  let including := (out.stdout.splitOn "\x00").filter (· != "")
  let (texts, _) ← parse root including
  let held : List (Decl × String) := holders texts touched
  let langs := (spoken.map (·.1)).filter fun r => touched.any (codeFor r) || held.any fun (d, _) => codeFor r d.file
  let code := onDisk.filter fun f => !aside f && showers.any (·.reads f) && (langs.any (codeFor · f) || touched.contains f)
  let (ps, unread) ← parse root (unique code)
  let c ← changedIn root hs ps
  let more : List Decl := (held.map fun (d, _) => d).filter fun d => !c.decls.any fun e => e.place == d.place
  let c : Changed := { c with decls := c.decls ++ more }
  let mut notes := unread.map fun u => s!"not read: {u}"
  if to != "" && to != "HEAD" || to == "HEAD" then
    let moved := lines (← sh "git" #["diff", "--name-only", to, "--"] root)
    unless moved.isEmpty do notes := notes ++ [s!"{many moved.length "file"} {if moved.length == 1 then "is" else "are"} not as in {to} here, and the links are those of the files here"]
  let named := c.decls.filter (·.kind == .named)
  -- Both questions, at the same time.
  -- A walk over the values of TypeScript can take minutes, so that is only for `--all`.
  let runs := langs.filter fun r => r != "ts" || o.all
  let ask (names : Bool) : IO (Known × List State × List String) := do
    let langs := if names then langs else runs
    let k := Known.of (← wired root (wiringsOf langs) (direct := true) (names := names) (only := langs))
    unless k.w.lost.isEmpty do throw (.userError s!"not read: {reasons (k.w.lost.map (·.2))}")
    let starts := k.states (named.map k.nameOf ++ c.wide)
    let some seen := Mitos.ask k.w.graph (k.w.query true) (k.w.config.begin (k.w.from_ true starts)) | throw (.userError "the search did not pass its check")
    return (k, seen.states, seen.holes.map (·.why))
  let (answers, dark) ← if langs.isEmpty || named.isEmpty then pure ([], []) else do
    let a ← IO.asTask (prio := .dedicated) (ask true)
    let b : List (Known × List State × List String) ← if runs.isEmpty then pure [] else do pure [← ask false]
    let a ← IO.ofExcept (← IO.wait a)
    pure (a :: b, named.filter fun d => !(a :: b).any fun (k, _) => k.listed.contains (k.nameOf d))
  let come := answers.foldl (init := (∅ : Std.HashSet String)) fun s (k, ss, _) => s.insertMany (ss.map fun x => k.whole x.name)
  let own := Std.HashSet.ofList (c.decls.map (·.place))
  let headOf (p : Parsed) (d : Decl) := (Head.of d.file false d.first (p.text.extract (d.first - 1) d.last).toList).kind
  let rows := ps.flatMap fun p => (p.decls.filter (·.kind == .named)).filterMap fun d =>
    if own.contains d.place || answers.any fun (k, _) => come.contains (k.nameOf d) then some (d, headOf p d) else none
  -- A file is a name too: a `#guard`, or the code of a module at its margin.
  let fileHit (f : String) := come.contains f || f.endsWith ".lean" == false && !f.endsWith ".go" && come.contains (".".intercalate (f.splitOn ".").dropLast)
  let tests := rows.filter fun (d, _) => isTestFile d.file
  let testFiles := unique (tests.map (·.1.file) ++ (ps.map (·.file)).filter fun f => isTestFile f && (fileHit f || touched.contains f))
  let theorems := rows.filter fun (d, kind) => d.file.endsWith ".lean" && ["theorem", "lemma"].contains kind && !isTestFile d.file
  let mains := rows.filter fun (d, _) => lastPart (Decl.plain d.name) == "main" && !isTestFile d.file
  -- A test that starts a program runs each `main` that it can find, so it can meet the change though no link says so.
  let starters := ps.flatMap fun p => (p.decls.filter fun d => d.kind == .named && startsProgram ("\n".intercalate (p.text.extract (d.first - 1) d.last).toList))
  let blind := if mains.isEmpty && c.gone.isEmpty then [] else
    let from_ := answers.flatMap fun (k, _) => match Mitos.ask k.w.graph (k.w.query true) (k.w.config.begin (k.w.from_ true (k.states (starters.map k.nameOf)))) with
      | some seen => seen.states.map fun x => k.whole x.name
      | none => []
    let all := Std.HashSet.ofList from_
    unique ((ps.flatMap fun p => if isTestFile p.file && !testFiles.contains p.file && p.decls.any (fun d => d.kind == .named && (starters.contains d || answers.any fun (k, _) => all.contains (k.nameOf d))) then [p.file] else []))
  -- The checks of mitos.toml and of CI, if they follow these files.
  let (needs, opens) ← if !hasLean onDisk then pure ([], []) else do
    match ← (do answer root (← try defaultBase root catch _ => pure "HEAD") (touched.filter onDisk.contains)).toBaseIO with
    | .ok r => pure (r.needs, if r.complete then [] else r.doubts)
    | .error e => pure ([], [s!"the checks are not known: {e}"])
  notes := notes ++ if runs == langs then [] else ["of TypeScript only who names what was followed, and not where a value runs (--all does, and can take minutes)"]
  let holes := gather (unique (answers.flatMap (·.2.2)))
  let missing := c.gone.map (·.1)
  if o.json then
    let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
    let place (d : Decl) : Lean.Json := .mkObj [("name", d.name), ("at", placeOf d)]
    IO.println (Lean.Json.mkObj [("changed", .arr (named.map place).toArray), ("gone", strs missing), ("whole_files", strs c.wide), ("other_files", strs c.other), ("theorems", .arr (theorems.map (place ·.1)).toArray),
      ("tests", .arr (tests.map (place ·.1)).toArray), ("test_files", strs testFiles), ("programs", .arr (mains.map (place ·.1)).toArray), ("reached", .arr (rows.map (place ·.1)).toArray),
      ("checks", strs (needs.map (·.run))), ("can_start_it", strs blind), ("open_because", strs (notes ++ holes ++ opens)), ("no_reader_has", strs (dark.map (·.name)))]).pretty
    return 0
  let most := if o.all then 1000000 else 12
  let say (title : String) (ls : List String) : IO Unit := unless ls.isEmpty do IO.println title; for l in cutTo (if o.all then 1000000 else 15) ls do IO.println l
  say s!"{many named.length "declaration"} changed in {many touched.length "file"}:" (byFolder (named.map fun d => (d.file, shortName d)) most)
  say s!"{many missing.length "declaration"} gone. Who used one of them has changed too, or does not compile:" (byFolder (c.gone.map fun (n, f) => (f, n)) most)
  let wide := c.wide.filter fun f => hs.any fun h => h.new == f && h.old != ""
  unless wide.isEmpty do IO.println s!"A line outside of a declaration changed, so all of the file counts: {", ".intercalate (wide.take most)}"
  unless held.isEmpty do IO.println s!"The text of a changed file is a part of {", ".intercalate ((unique (held.map fun (d, _) => s!"{d.name} ({d.file})")).take most)}, so that counts as changed"
  unless c.other.isEmpty do IO.println s!"No code that is read here: {", ".intercalate (c.other.take most)}{if c.other.length > most then s!" and {c.other.length - most} more" else ""}"
  say s!"{many theorems.length "theorem"} to check again:" (byFolder (theorems.map fun (d, _) => (d.file, shortName d)) 5)
  let (go, others) := testFiles.partition (·.endsWith ".go")
  let goRows := (tests.filter fun (d, _) => d.file.endsWith "_test.go" && ["Test", "Benchmark", "Fuzz", "Example"].any fun w => (lastPart d.name).startsWith w).map fun (d, _) => (folderOf d.file, lastPart d.name)
  say s!"{many goRows.length "test"} of Go to run again:" (byFolder (goRows ++ (go.filter fun f => !goRows.any (·.1 == folderOf f)).map fun f => (folderOf f, "another file")) most)
  say s!"{many others.length "file"} with tests to run again:" (byFolder (others.map fun f => (folderOf f, (f.splitOn "/").getLastD "")) (if o.all then 1000000 else 80))
  unless mains.isEmpty do IO.println s!"{many mains.length "program"} can behave in another way: {", ".intercalate ((mains.take most).map fun (d, _) => d.file)}"
  let rest := rows.length - tests.length - theorems.length - mains.length - (named.filter fun d => !isTestFile d.file && !(theorems.any (·.1 == d)) && !(mains.any (·.1 == d))).length
  if rest > 0 then IO.println s!"{many rest "more declaration"} that can behave in another way (--json has each)"
  say s!"{many needs.length "check"} of mitos.toml or CI (`mitos run`):" (needs.map fun n => s!"  {n.run}")
  let blindRows := byFolder (blind.map fun f => (folderOf f, (f.splitOn "/").getLastD "")) (if o.all then 1000000 else 80)
  say s!"NOT KNOWN: {many blind.length "file"} with tests can start a program, and that can be one that changed. A [[link]] in mitos.toml says which:" blindRows
  let unsure := notes ++ (if dark.isEmpty then [] else [s!"no reader has {many dark.length "changed name"}, such as {", ".intercalate ((dark.take 3).map (·.name))}: build it, or read who uses it"]) ++ holes ++ opens
  unless unsure.isEmpty do
    say s!"NOT KNOWN, for {many unsure.length "reason"}. A test that is not listed can still fail:" ((if o.all then unsure else (alike unsure).take 6).map fun u => "  ? " ++ narrow (if o.all then u else (u.take 220).copy))
  return 0

end Cli.Commands
