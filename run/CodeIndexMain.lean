module

import CodeIndex
import MitosRun.Git
import MitosRun.Saved

/-! `mitos-code`: the driver of the code index experiment. See `eval/code-index/README.md`. -/

namespace CodeIndex

open Mitos Mitos.Rules
open Mitos.Run (Placed)

def usage : String := "\
mitos-code --repo <name> --rev <commit> --git <clone> --facts <tsv> [--snapshot <jsonl>] <question>

  handler <path>:<line>            the method that answers the call at this line
  callers <path>:<line>            the calls that reach the method defined at this line
  uses <path>:<line> | <name>      the uses of the definition at this line, or of this name
  check                            read every fact's place back from Git
  calls                            each generated client call, with its handlers, one a line"

structure Args where
  repo : String := ""
  rev : String := ""
  git : String := ""
  facts : String := ""
  snapshot : Option String := none
  rest : List String := []

def Args.parse (a : Args) : List String → Args
  | "--repo" :: v :: r => { a with repo := v }.parse r
  | "--rev" :: v :: r => { a with rev := v }.parse r
  | "--git" :: v :: r => { a with git := v }.parse r
  | "--facts" :: v :: r => { a with facts := v }.parse r
  | "--snapshot" :: v :: r => { a with snapshot := some v }.parse r
  | r => { a with rest := r }

abbrev Blobs := IO.Ref (Std.HashMap String ByteArray)

def blob (a : Args) (bs : Blobs) (path : String) : IO ByteArray := do
  if let some b := (← bs.get)[path]? then return b
  let b ← IO.ofExcept (← MitosRun.gitBytes (some a.git) #["cat-file", "blob", s!"{a.rev}:{path}"])
  bs.modify (·.insert path b)
  return b

def lineOf (b : ByteArray) (byte : Nat) : Nat := Id.run do
  let mut n := 1
  for i in [0:min byte b.size] do if b[i]! == 10 then n := n + 1
  return n

/-- The source spells the name of the fact at its place. -/
def spells (b : ByteArray) (p : Placed) : Bool :=
  let text := String.fromUTF8? (b.extract p.site.start (p.site.start + p.site.len))
  if p.obs.type.startsWith "code." then
    -- Lean writes any suffix of a full name, and `x.name` at the last part or at all of it.
    (fieldOf "symbol" p).any fun s => text.any fun t => (t.splitOn ".").getLastD t == spelled s
  else p.obs.fields.all fun f =>
    String.fromUTF8? (b.extract f.span.start (f.span.start + f.span.len)) == some f.text

def main (args : List String) : IO UInt32 := do
  let a := ({} : Args).parse args
  if a.rest.isEmpty then IO.eprintln usage; return 2
  let bs ← IO.mkRef {}
  let mut f : Facts := {}
  for l in (← IO.FS.readFile a.facts).splitOn "\n" do
    if l != "" then f ← IO.ofExcept (f.line l)
  let isGo := f.syms.any fun s => s.startsWith "scip-go " || s.startsWith "go/types "
  let index : Scan := { placed := f.placed a.repo a.rev, skipped := f.skipped a.repo }
  let admitted ← match a.snapshot with
    | none => pure { placed := [] }
    | some p => do
      let s := (← IO.ofExcept (MitosRun.readSnapshot (← IO.FS.readBinFile p))).scan
      let read := s.placed.filter fun p => p.obs.type.startsWith "grpc.stub"
      if read.any (·.rev != a.rev) then throw (.userError "the snapshot has another commit")
      pure { s with placed := read }
  let S := join admitted [index]
  let byId := S.placed.toArray
  let at? (i : Nat) : IO Placed := (byId[i]?).elim (throw (.userError "no such id")) pure
  let place (p : Placed) : IO String := do
    let b ← blob a bs p.path
    let at_ := s!"{p.path}:{lineOf b p.site.start}"
    if spells b p then return at_
    -- Lean's index also has uses that the source does not spell, such as a constructor behind `⟨`.
    if !isGo && p.obs.type == "code.ref" then return at_ ++ " (not by name)"
    throw (.userError s!"{p.path} does not spell this name at byte {p.site.start}: index again")
  let within (p : Placed) : String := ((fieldOf "in-name" p).map (" in " ++ ·)).getD ""
  let subjects (types : List String) (where_ : String) : IO (List Placed) := do
    match where_.splitOn ":" with
    | [path, line] =>
      let b ← blob a bs path
      return S.placed.filter fun p =>
        types.contains p.obs.type && p.path == path && some (lineOf b p.site.start) == line.toNat?
    | _ => return S.placed.filter fun p => types.contains p.obs.type &&
        (fieldOf "symbol" p).any fun s => shortName s == where_ || (shortName s).endsWith ("." ++ where_)
  let ask (q : Question) (ss : List Placed) : IO (List Finding) := do
    let mut S := S
    let names := (ss.filterMap (fieldOf "symbol")).map spelled |>.dedup
    if isGo && names.length == 1 then
      let mut spelling := []
      for p in (S.skipped.filterMap (·.path)).dedup do
        if (((String.fromUTF8? (← blob a bs p)).getD (names.headD "")).splitOn (names.headD "")).length > 1 then
          spelling := p :: spelling
      S := CodeIndex.Scan.about S spelling
    return Impl.Rules.resolve (table protocols (ss.map (·.id))) S q
  let trust (f : Finding) : String :=
    ", ".intercalate ((f.answers.flatMap (·.assumes)).dedup.map fun
      | .extractor n => n
      | .humanDeclaredOutsideSource n => s!"a person ({n})"
      | .ai n => s!"an AI ({n})")
  let gapLine (gs : List Gap) : IO Unit := do
    if gs != [] then
      let paths := (gs.filterMap fun | .file k => k.path | _ => none).dedup
      let tops := (paths.map fun p => (p.splitOn "/").headD p).dedup
      IO.println s!"not certain: {gs.length} gaps, files not indexed under {", ".intercalate tops}"
  match a.rest with
  | ["handler", w] =>
    let mut any := false
    -- The line can use other names too, so ask again about the calls alone.
    let all ← ask handlers (← subjects ["code.ref"] w)
    let mut found : List Finding := []
    for g in all.filter (·.answers != []) do found := found ++ (← ask handlers [← at? g.subject])
    for g in found do
      for x in g.answers do
        any := true
        let c ← x.key.support.mapM at?
        let h ← at? (x.key.support.getLastD 0)
        for p in c do discard <| place p
        IO.println s!"{(operationOf c).getD "?"} -> {← place h} \
          {shortName ((fieldOf "symbol" h).getD "")} \
          [{if x.status == .confirmed then "confirmed" else "inferred"}]"
      if g.answers != [] then
        IO.println s!"trusts: {trust g}"
        gapLine g.gaps
    unless any do IO.println "no handler found"
  | ["callers", w] =>
    let gs ← ask callers (← subjects ["code.impl"] w)
    let xs := gs.flatMap (·.answers)
    for x in xs do
      let r ← at? (x.key.support.getLastD 0)
      for i in x.key.support do discard <| place (← at? i)
      if r.role == .source then IO.println s!"{← place r}{within r}"
    let other ← xs.filterM fun x => return (← at? (x.key.support.getLastD 0)).role != .source
    IO.println s!"and {other.length} in tests and generated files"
    if xs != [] then IO.println s!"trusts: {", ".intercalate (gs.map trust).dedup}"
    gapLine (gs.flatMap (·.gaps)).dedup
  | ["uses", w] =>
    let gs ← ask uses (← subjects ["code.def", "code.impl"] w)
    let us ← (gs.flatMap (·.answers)).mapM fun x => at? (x.key.support.getLastD 0)
    let us := us.eraseDupsBy fun p q => p.path == q.path && p.site == q.site
    for p in us.filter (·.role == .source) do IO.println s!"{← place p}{within p}"
    IO.println s!"and {(us.filter (·.role != .source)).length} in tests and generated files"
    if us != [] then IO.println s!"trusts: {", ".intercalate (gs.map trust).dedup}"
    gapLine (gs.flatMap (·.gaps)).dedup
  | ["check"] =>
    let mut bad := 0
    -- A package has no name at its place: an import spells its path.
    let named := index.placed.filter fun p => (fieldOf "symbol" p).all (!·.endsWith "/")
    for p in named do
      unless spells (← blob a bs p.path) p do
        bad := bad + 1
        if bad ≤ 12 then IO.println s!"{p.path} byte {p.site.start}: {p.obs.type} {(fieldOf "symbol" p).getD ""}"
    IO.println s!"{named.length} places, {bad} do not spell the name"
  | ["calls"] =>
    let clients := Std.HashSet.ofList <| S.placed.filterMap fun p =>
      if p.obs.type == "code.impl" && p.role == .generated then fieldOf "implements" p else none
    let ss := S.placed.filter fun p =>
      p.obs.type == "code.ref" && p.role == .source && (fieldOf "symbol" p).any clients.contains
    for g in ← ask handlers ss do
      let s ← at? g.subject
      let hs ← g.answers.mapM fun x => do place (← at? (x.key.support.getLastD 0))
      let c ← (g.answers.head?.map (·.key.support)).getD
        ((g.stops.map (·.support)).foldl (fun m x => if x.length > m.length then x else m) []) |>.mapM at?
      IO.println s!"{← place s}\t{shortName ((fieldOf "symbol" s).getD "")}\t{(operationOf c).getD "-"}\t\
        {",".intercalate hs.dedup}\t{(g.answers.head?.map (reprStr ·.status)).getD "stopped"}\t{g.gaps.length}"
  | _ => IO.eprintln usage; return 2
  return 0

end CodeIndex

public def main (args : List String) : IO UInt32 := CodeIndex.main args
