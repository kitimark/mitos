module

public import Lean
public import MitosGate.IndexMod
public import MitosGate.Lint
public import Mutants.Edit
public import Mutants.Manifest
public import Mutants.Lint

@[expose] public section

namespace Mutants.Gen
open Lean

structure Cand where
  op    : String
  start : Nat
  stop  : Nat
  repl  : String
  deriving Repr, BEq

structure Out where
  id     : String
  op     : String
  line   : Nat
  mutant : Mutant
  text   : String

def tokSwaps : List (String × String) :=
  [("&&", "||"), ("||", "&&"), ("∧", "∨"), ("∨", "∧"), ("<", "≤"), ("≤", "<"), (">", "≥"), ("≥", ">"),
   ("==", "!="), ("!=", "=="), ("+", "-"), ("-", "+")]

def wordSwaps : List (String × String) :=
  [("min", "max"), ("max", "min"), ("all", "any"), ("any", "all"), ("true", "false"), ("false", "true"),
   ("isSome", "isNone"), ("isNone", "isSome"), ("confirmed", "inferred"), ("inferred", "confirmed"),
   ("provides", "requires"), ("requires", "provides"), ("inl", "inr"), ("inr", "inl")]

def listFns : List String := ["flatMap", "map", "filter", "filterMap"]

def negMethods : List String := ["isEmpty", "isAI", "isSome", "isNone"]

def dropMethods : List String := ["dedup", "eraseDups", "reverse"]

def conjOps : List String := ["&&", "∧", "||", "∨"]

def boolFns : List String := ["any", "all", "contains", "isEmpty"]

def span? (stx : Syntax) : Option (Nat × Nat) :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b => if a.byteIdx ≤ b.byteIdx then some (a.byteIdx, b.byteIdx) else none
  | _, _ => none

def slice (src : String) (a b : Nat) : String :=
  String.Pos.Raw.extract src (String.Pos.Raw.mk a) (String.Pos.Raw.mk b)

def lastDot (s : String) : Option (String × String) :=
  match s.splitOn "." with
  | [] | [_] => none
  | parts => some (".".intercalate parts.dropLast, parts.getLast!)

def swapLast (tbl : List (String × String)) (s : String) : Option String :=
  match lastDot s with
  | some (pre, last) => (tbl.lookup last).map fun r => pre ++ "." ++ r
  | none => (tbl.lookup s)

def isAppFnPos (parentApp : Bool) : Bool := parentApp

mutual
  partial def walk (src : String) (isFn : Bool) (stx : Syntax) (acc : Array Cand) : Array Cand :=
    match stx with
    | .atom .. | .missing => acc
    | .ident _ _ _ _ =>
      match span? stx with
      | none => acc
      | some (a, b) =>
        let t := slice src a b
        let acc := match swapLast wordSwaps t with
          | some r => acc.push ⟨"word", a, b, r⟩
          | none => acc
        match lastDot t with
        | some (pre, last) =>
          let acc := if !isFn && dropMethods.contains last then acc.push ⟨"proj", a, b, pre⟩ else acc
          let acc := if !isFn && negMethods.contains last then acc.push ⟨"neg", a, b, "!" ++ t⟩ else acc
          if listFns.contains last && !(pre.contains '.') then acc.push ⟨"tail", a, b, pre ++ ".tail." ++ last⟩
          else acc
        | none => acc
    | .node _ k args =>
      if k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Tactic.tacticSeq then acc
      else
        let acc := here src isFn stx k args acc
        let fnIdx := if k == ``Lean.Parser.Term.app then 0 else args.size
        (args.foldl (fun (st : Array Cand × Nat) s =>
          (walk src (st.2 == fnIdx) s st.1, st.2 + 1)) (acc, 0)).1

  partial def here (src : String) (isFn : Bool) (stx : Syntax) (k : SyntaxNodeKind) (args : Array Syntax)
      (acc : Array Cand) : Array Cand :=
    let sp := span? stx
    let numLit :=
      match stx.isNatLit?, sp with
      | some n, some (a, b) =>
        let acc := acc.push ⟨"lit", a, b, toString (n + 1)⟩
        if n > 0 then acc.push ⟨"lit", a, b, toString (n - 1)⟩ else acc
      | _, _ => acc
    let acc := numLit
    let acc :=
      if args.size == 3 then
        match args[1]!, span? args[0]!, span? args[2]!, sp with
        | .atom _ v, some (a0, b0), some (a2, b2), some (a, b) =>
          let acc :=
            match tokSwaps.lookup v, span? args[1]! with
            | some r, some (ta, tb) => acc.push ⟨"tok", ta, tb, r⟩
            | _, _ => acc
          if conjOps.contains v then
            (acc.push ⟨"conj", a, b, slice src a0 b0⟩).push ⟨"conj", a, b, slice src a2 b2⟩
          else acc
        | _, _, _, _ => acc
      else acc
    let acc :=
      if args.size == 2 then
        match args[0]!, span? args[1]!, sp with
        | .atom _ "!", some (a1, b1), some (a, b) =>
          ((acc.push ⟨"neg", a, b, slice src a1 b1⟩).push ⟨"const", a, b, "true"⟩).push ⟨"const", a, b, "false"⟩
        | _, _, _ => acc
      else acc
    let acc := swapFields src args acc
    let acc :=
      if k == ``Lean.Parser.Term.app && args.size == 2 then
        match args[0]!, sp with
        | .ident _ _ fnName _, some (a, b) =>
          let acc :=
            if boolFns.contains fnName.getString! then
              (acc.push ⟨"const", a, b, "true"⟩).push ⟨"const", a, b, "false"⟩
            else acc
          if listFns.contains fnName.getString! then
            let t := slice src a b
            (acc.push ⟨"empty", a, b, "[]"⟩).push ⟨"dup", a, b, t ++ " ++ " ++ t⟩
          else acc
        | _, _ => acc
      else acc
    let acc :=
      if args.size == 3 then
        match args[0]!, args[2]!, args[1]!.getArgs, sp with
        | .atom _ "[", .atom _ "]", elems, some (_, _) =>
          let es := (List.range ((elems.size + 1) / 2)).filterMap fun i => span? (elems[2 * i]!)
          dropElems es acc
        | _, _, _, _ => acc
      else acc
    let acc :=
      if args.size == 6 then
        match args[0]!, args[2]!, args[4]!, span? args[3]!, span? args[5]! with
        | .atom _ "if", .atom _ "then", .atom _ "else", some (ta, tb), some (ea, eb) =>
          let acc := acc.push ⟨"ifflip", ta, eb,
            slice src ea eb ++ slice src tb ea ++ slice src ta tb⟩
          match span? args[1]! with
          | some (ca, cb) =>
            let c := slice src ca cb
            let simple := c.all fun ch => ch.isAlphanum || ch == '.' || ch == '_' || ch == ' '
            acc.push ⟨"neg", ca, cb, if simple then "!" ++ c else "!(" ++ c ++ ")"⟩
          | none => acc
        | _, _, _, _, _ => acc
      else acc
    let acc :=
      if k == ``Lean.Parser.Term.app && args.size == 2 then
        args[1]!.getArgs.foldl (fun acc a =>
          match a, span? a with
          | .ident _ _ n _, some (ia, ib) =>
            if n.isAtomic && n.toString.length > 1 then acc.push ⟨"tail", ia, ib, n.toString ++ ".tail"⟩ else acc
          | _, _ => acc) acc
      else acc
    let acc :=
      if k == ``Lean.Parser.Term.app && args.size == 2 then
        let as := args[1]!.getArgs
        (List.range (as.size - 1)).foldl (fun acc i =>
          match span? as[i]!, span? as[i + 1]! with
          | some (a0, b0), some (a1, b1) =>
            let x := slice src a0 b0
            let y := slice src a1 b1
            if x == y || as[i]!.getKind == ``Lean.Parser.Term.namedArgument ||
                as[i + 1]!.getKind == ``Lean.Parser.Term.namedArgument then acc
            else acc.push ⟨"arg", a0, b1, y ++ slice src b0 a1 ++ x⟩
          | _, _ => acc) acc
      else acc
    if k == ``Lean.Parser.Term.proj && !isFn then
      match span? args[0]!, args[2]!.getId.toString, sp with
      | some (a0, b0), f, some (a, b) =>
        if dropMethods.contains f then acc.push ⟨"proj", a, b, slice src a0 b0⟩ else acc
      | _, _, _ => acc
    else acc

  partial def swapFields (src : String) (args : Array Syntax) (acc : Array Cand) : Array Cand :=
    let fs := args.filter fun a => a.getKind == ``Lean.Parser.Term.structInstField
    if fs.size < 2 then acc
    else
      (List.range (fs.size - 1)).foldl (fun acc i =>
        match valueOf fs[i]!, valueOf fs[i + 1]! with
        | some v0, some v1 =>
          match span? v0, span? v1 with
          | some (a0, b0), some (a1, b1) =>
            let x := slice src a0 b0
            let y := slice src a1 b1
            if x == y then acc else acc.push ⟨"field", a0, b1, y ++ slice src b0 a1 ++ x⟩
          | _, _ => acc
        | _, _ => acc) acc

  partial def valueOf (stx : Syntax) : Option Syntax :=
    match stx with
    | .node _ _ args =>
      if args.size ≥ 2 && (match args[0]! with | .atom _ ":=" => true | _ => false) then some args.back!
      else args.findSome? valueOf
    | _ => none

  partial def dropElems (es : List (Nat × Nat)) (acc : Array Cand) : Array Cand :=
    match es with
    | [] => acc
    | _ =>
      let n := es.length
      (List.range n).foldl (fun acc i =>
        let (a, b) := es[i]!
        if n == 1 then acc.push ⟨"list", a, b, ""⟩
        else if i == 0 then
          let (a1, _) := es[1]!
          acc.push ⟨"list", a, a1, ""⟩
        else
          let (_, bp) := es[i - 1]!
          acc.push ⟨"list", bp, b, ""⟩) acc
end

def bodyOf (src : String) (cmd : Syntax) : Array Syntax :=
  if cmd.getKind != ``Lean.Parser.Command.declaration then #[]
  else
    let d := cmd[1]
    if d.getKind != ``Lean.Parser.Command.definition && d.getKind != ``Lean.Parser.Command.abbrev then #[]
    else
      let body := d[3]
      let isProp :=
        match span? d[2] with
        | some (a, b) => (slice src a b).trimAscii.toString.endsWith ": Prop"
        | none => false
      if isProp then #[]
      else if body.getKind == ``Lean.Parser.Command.declValSimple then #[body[1]] else #[body]

partial def identSpans (src : String) (stx : Syntax) (acc : Array (Nat × Nat × String)) :
    Array (Nat × Nat × String) :=
  match stx with
  | .ident .. =>
    match span? stx with
    | some (a, b) => acc.push (a, b, slice src a b)
    | none => acc
  | .node _ k args =>
    if k == ``Lean.Parser.Term.byTactic then acc else args.foldl (fun a s => identSpans src s a) acc
  | _ => acc

def headOf (t : String) : String := (t.splitOn ".").head!

def varCands (src : String) (body : Syntax) (acc : Array Cand) : Array Cand :=
  let ids := identSpans src body #[]
  let heads := (ids.toList.map (fun (_, _, t) => headOf t)).filter
    (fun h => h.length == 1 && h.all Char.isLower) |>.eraseDups
  ids.foldl (fun acc (a, b, t) =>
    let h := headOf t
    if h.length == 1 && heads.contains h then
      heads.foldl (fun acc o =>
        if o == h then acc else acc.push ⟨"var", a, b, o ++ (t.drop 1).toString⟩) acc
    else acc) acc

def candidates (src : String) (cmds : Array Syntax) : Array Cand :=
  cmds.foldl (fun acc c =>
    (bodyOf src c).foldl (fun acc b => varCands src b (walk src false b acc)) acc) #[]

def fnv (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

def hex (n : UInt64) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  let p := String.ofList (List.replicate (w - s.length) '0') ++ s
  (p.drop (p.length - w)).toString

def lineOf (src : String) (pos : Nat) : Nat :=
  ((slice src 0 pos).toList.filter (· == '\n')).length + 1

def sameLine (s : String) : Bool := !s.contains '\n' && !s.contains '\r'

def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

def widen (src : String) (c : Cand) : Option (String × String) :=
  let find0 := slice src c.start c.stop
  if find0.isEmpty then none
  else
    let chars := src.toList
    let rec left (a : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => a
      | f + 1 =>
        if a == 0 || chars[a - 1]! == '\n' then a
        else
          let a' := (List.range a).reverse.find? (fun i => i == 0 || isSpace chars[i - 1]!)
          match a' with
          | some v => if v == a then left (a - 1) f else v
          | none => 0
    let rec tryLeft (a : Nat) (fuel : Nat) : Option (String × String) :=
      let find := slice src a c.stop
      let repl := slice src a c.start ++ c.repl
      match applyEdit src find repl with
      | some _ => if find != repl then some (find, repl) else none
      | none =>
        match fuel with
        | 0 => none
        | f + 1 => if a == 0 || chars[a - 1]! == '\n' then none else tryLeft (left (a - 1) 64) f
    tryLeft c.start 12

def toOut (file src : String) (c : Cand) : Option Out := do
  let (find, repl) ← widen src c
  guard (sameLine find && sameLine repl && !find.isEmpty && find != repl)
  let line := lineOf src c.start
  let text ← applyEdit src find repl
  let id := c.op ++ "_" ++ hex (fnv (file ++ "\n" ++ find ++ "\n" ++ repl)) 12
  let why := s!"generated [{c.op}] {file}:{line}: {find.trimAscii} => {repl.trimAscii}"
  let m : Mutant :=
    { why, expect := .survives "unjudged generated candidate", edits := [⟨file, find, repl⟩] }
  guard m.valid
  some { id, op := c.op, line, mutant := m, text }

def render (m : Mutant) : String :=
  let es := m.edits.map fun e => s!"file={e.file}\nfind={e.find}\nreplace={e.replace}\n"
  let g := match m.expect with | .survives g => g | .breaks _ => ""
  s!"why={m.why}\nsurvives={g}\n" ++ String.join es

structure Sel where
  seed  : Nat := 0
  shard : Option MitosGate.IndexMod.Shard := none
  limit : Option Nat := none

def key (seed : Nat) (id : String) : UInt64 := fnv (toString seed ++ ":" ++ id)

/-- The ids in the order of `key`, then the shard's share by position (`IndexMod.byMod`, which
partitions the list: `exactly_one_byMod`), then the first `limit`. -/
def select (sel : Sel) (os : Array Out) : Array Out :=
  let keyed : Array (UInt64 × Out) := os.map fun o => (key sel.seed o.id, o)
  let sorted := keyed.qsort fun (p q : UInt64 × Out) => p.1 < q.1 || (p.1 == q.1 && p.2.id < q.2.id)
  let sharded := match sel.shard with
    | some sh => (MitosGate.IndexMod.byMod sorted.toList sh.modulus sh.residue).toArray
    | none => sorted
  let limited := match sel.limit with
    | some l => sharded.extract 0 l
    | none => sharded
  limited.map (·.2)

structure Generated where
  outs    : Array Out
  total   : Nat
  dropped : Nat
  dups    : Nat

def generateText (file src : String) (cmds : Array Syntax) : Generated :=
  let cs := candidates src cmds
  let (outs, seenT, seenI, dups) := cs.foldl (init := (#[], ({} : Std.HashSet String), ({} : Std.HashSet String), 0))
    fun (acc, seenT, seenI, dups) c =>
      match toOut file src c with
      | none => (acc, seenT, seenI, dups)
      | some o =>
        if seenT.contains o.text || seenI.contains o.id then (acc, seenT, seenI, dups + 1)
        else (acc.push o, seenT.insert o.text, seenI.insert o.id, dups)
  let _ := seenT; let _ := seenI
  { outs, total := cs.size, dropped := cs.size - outs.size - dups, dups }

def parseIs (src : String) (file : String) : IO (Except String (Array Syntax)) := do
  let env ← Lint.syntaxEnv
  match ← MitosGate.Lint.parse env src with
  | .ok (_, _, cmds) => return .ok cmds
  | .error v => return .error s!"{file}: {v.line}:{v.col}: {v.msg}"

def reproduces (src : String) (m : Mutant) : Option String :=
  match m.edits with
  | [e] => applyEdit src e.find e.replace
  | _ => none

def generatedName (n : String) : Bool :=
  match n.splitOn "_" with
  | [op, h] => !op.isEmpty && op.all Char.isLower && h.length == 12 && h.all Char.isHexDigit
  | _ => false

def clearOut (out : System.FilePath) : IO Unit := do
  if ← out.isDir then
    for e in ← out.readDir do
      if generatedName e.fileName && (← (e.path / "mutant").pathExists) then
        IO.FS.removeDirAll e.path

def cleanFile (f : String) : String :=
  if "core/".isPrefixOf f then (f.drop 5).toString else f

def refuseOut (out : System.FilePath) : Bool :=
  (out.toString.splitOn "/").contains "cases"

def reportCases (casesDir : System.FilePath) (file src : String) (outs : Array Out) : IO Unit := do
  let mut names := #[]
  if ← casesDir.isDir then
    names := ((← casesDir.readDir).map (·.fileName)).qsort (· < ·)
  let mut hit := 0
  let mut mine := 0
  let mut other := 0
  let mut multi := 0
  let mut cheats := 0
  let mut byOp : Array (String × Nat) := #[]
  for n in names do
    let some m := (parse (← IO.FS.readFile (casesDir / n / "mutant"))).toOption | continue
    let files := (m.edits.map (·.file)).eraseDups
    if files != [file] then other := other + 1; continue
    if m.rejects.isSome then cheats := cheats + 1; continue
    if m.edits.length != 1 then
      multi := multi + 1
      IO.println s!"  {n}: not reproduced (several edits)"
      continue
    mine := mine + 1
    let want := reproduces src m
    match outs.find? (fun o => reproduces src o.mutant == want && want.isSome) with
    | some o =>
      hit := hit + 1
      byOp := match byOp.findIdx? (·.1 == o.op) with
        | some i => byOp.modify i fun (k, c) => (k, c + 1)
        | none => byOp.push (o.op, 1)
      IO.println s!"  {n}: reproduced by {o.op}"
    | none => IO.println s!"  {n}: not reproduced"
  IO.println s!"mutant cases editing {file}: {mine + multi}; one edit: {mine}; reproduced: {hit}; cheat cases (rejects=): {cheats}; cases editing other files: {other}"
  IO.println s!"reproduced by operator: {byOp.toList.map fun (k, c) => s!"{k}={c}"}"

def run (casesDir out : System.FilePath) (file : String) (sel : Sel) : IO UInt32 := do
  let file := cleanFile file
  unless inArea "Impl" file do
    IO.eprintln s!"mitos-mutants: --generate takes a file under Mitos/Impl/, not {file}"
    return 2
  if refuseOut out then
    IO.eprintln s!"mitos-mutants: --out {out} is inside a cases folder; generated candidates never go there"
    return 2
  let src ← try IO.FS.readFile ("core" / file) catch e =>
    IO.eprintln s!"mitos-mutants: cannot read core/{file}: {e}"; return 2
  match ← parseIs src file with
  | .error e => IO.eprintln s!"mitos-mutants: {e}"; return 2
  | .ok cmds =>
    let g := generateText file src cmds
    let chosen := select sel g.outs
    clearOut out
    IO.FS.createDirAll out
    for o in chosen do
      IO.FS.createDirAll (out / o.id)
      IO.FS.writeFile (out / o.id / "mutant") (render o.mutant)
    let ok := (g.outs.filter fun o => (parse (render o.mutant)).toOption == some o.mutant).size
    if ok != g.outs.size then
      IO.eprintln "mitos-mutants: a generated manifest does not read back"
      return 2
    IO.println (s!"generate {file}: {g.total} candidates, {g.outs.size} usable, {g.dups} repeats, " ++
      s!"{g.dropped} dropped (find not unique or spans a line); wrote {chosen.size} to {out}")
    reportCases casesDir file src g.outs
    return 0

end Mutants.Gen
