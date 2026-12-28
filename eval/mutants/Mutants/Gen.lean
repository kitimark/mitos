module

public import Lean
public import MitosGate.IndexMod
public import MitosGate.Lint
public import Mutants.Edit
public import Mutants.Manifest
public import Mutants.Lint
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Nodup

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

/-- Is byte `a` the first of a line? Offsets count bytes, as those of `Syntax` do. -/
def startsLine (bytes : ByteArray) (a : Nat) : Bool :=
  a == 0 || bytes[a - 1]? == some '\n'.toUInt8

/-- Is byte `a` the first of the source, or after a space or a tab? In UTF-8 the byte of a space, a
tab or a newline is never part of another character. -/
def startsWord (bytes : ByteArray) (a : Nat) : Bool :=
  a == 0 || bytes[a - 1]? == some ' '.toUInt8 || bytes[a - 1]? == some '\t'.toUInt8

/-- The last start of a word before `a`, or `a` itself at the start of a line. -/
def wordLeft (bytes : ByteArray) (a : Nat) : Nat :=
  if startsLine bytes a then a
  else ((List.range a).reverse.find? (startsWord bytes)).getD 0

/-- Move `a` left, a word at a time, until the edit from `a` to the end of `c` applies. -/
def widenFrom (src : String) (bytes : ByteArray) (c : Cand) (a fuel : Nat) :
    Option (String × String) :=
  let find := slice src a c.stop
  let repl := slice src a c.start ++ c.repl
  match applyEdit src find repl with
  | some _ => if find != repl then some (find, repl) else none
  | none =>
    match fuel with
    | 0 => none
    | f + 1 =>
      if startsLine bytes a then none else widenFrom src bytes c (wordLeft bytes (a - 1)) f

def widen (src : String) (c : Cand) : Option (String × String) :=
  if (slice src c.start c.stop).isEmpty then none else widenFrom src src.toUTF8 c c.start 12

theorem wordLeft_start (bytes : ByteArray) (a : Nat) :
    startsLine bytes (wordLeft bytes a) ∨ startsWord bytes (wordLeft bytes a) := by
  unfold wordLeft
  split
  · exact .inl ‹_›
  · right
    cases h : (List.range a).reverse.find? (startsWord bytes) with
    | none => simp [startsWord]
    | some v => exact List.find?_some h

theorem widenFrom_start {src : String} {bytes : ByteArray} {c : Cand} {find repl : String}
    (fuel : Nat) {a : Nat} (h : widenFrom src bytes c a fuel = some (find, repl)) :
    ∃ b, (b = a ∨ startsLine bytes b ∨ startsWord bytes b) ∧ find = slice src b c.stop ∧
      repl = slice src b c.start ++ c.repl ∧ (applyEdit src find repl).isSome := by
  induction fuel generalizing a with
  | zero =>
    unfold widenFrom at h
    dsimp only at h
    split at h
    · rename_i he
      split at h
      · cases h; exact ⟨a, .inl rfl, rfl, rfl, by simp [he]⟩
      · cases h
    · cases h
  | succ f ih =>
    unfold widenFrom at h
    dsimp only at h
    split at h
    · rename_i he
      split at h
      · cases h; exact ⟨a, .inl rfl, rfl, rfl, by simp [he]⟩
      · cases h
    · split at h
      · cases h
      · obtain ⟨b, hb, h'⟩ := ih h
        exact ⟨b, .inr (hb.elim (· ▸ wordLeft_start ..) id), h'⟩

/-- The edit of a candidate applies, and it starts at the candidate or at the start of a line or a
word. -/
theorem widen_start {src : String} {c : Cand} {find repl : String}
    (h : widen src c = some (find, repl)) :
    ∃ b, (b = c.start ∨ startsLine src.toUTF8 b ∨ startsWord src.toUTF8 b) ∧
      find = slice src b c.stop ∧ repl = slice src b c.start ++ c.repl ∧
      (applyEdit src find repl).isSome := by
  unfold widen at h
  split at h
  · cases h
  · exact widenFrom_start 12 h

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

/-- The order `select` sorts by: the key, then the id. -/
def before (p q : UInt64 × Out) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2.id ≤ q.2.id)

def order (seed : Nat) (os : Array Out) : Array Out :=
  ((os.map fun o => (key seed o.id, o)).mergeSort before).map (·.2)

/-- The ids in the order of `key`, then the shard's share by position (`IndexMod.byMod`, which
partitions the list: `select_shards_perm`), then the first `limit` (`select_limit`). -/
def select (sel : Sel) (os : Array Out) : Array Out :=
  let sorted := order sel.seed os
  let sharded := match sel.shard with
    | some sh => (MitosGate.IndexMod.byMod sorted.toList sh.modulus sh.residue).toArray
    | none => sorted
  match sel.limit with
    | some l => sharded.extract 0 l
    | none => sharded

theorem order_perm (seed : Nat) (os : Array Out) : (order seed os).toList.Perm os.toList := by
  have h := (Array.mergeSort_perm (xs := os.map fun o => (key seed o.id, o)) (le := before)).toList
  simpa [order, List.map_map, Function.comp_def] using h.map (·.2)

theorem before_trans (p q r : UInt64 × Out) (h₁ : before p q) (h₂ : before q r) : before p r := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact .inl (UInt64.lt_trans h₁ h₂)
  · exact .inl (e₂ ▸ h₁)
  · exact .inl (e₁ ▸ h₂)
  · exact .inr ⟨e₁.trans e₂, Std.le_trans h₁ h₂⟩

theorem before_total (p q : UInt64 × Out) : before p q || before q p := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases Std.lt_trichotomy p.1 q.1 with h | h | h
  · exact .inl (.inl h)
  · rcases Std.le_total (a := p.2.id) (b := q.2.id) with h' | h'
    · exact .inl (.inr ⟨h, h'⟩)
    · exact .inr (.inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

theorem before_antisymm {p q : UInt64 × Out} (h₁ : before p q) (h₂ : before q p) :
    p.2.id = q.2.id := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact absurd h₂ (UInt64.lt_asymm h₁)
  · exact absurd (e₂ ▸ h₁) (UInt64.lt_irrefl _)
  · exact absurd (e₁ ▸ h₂) (UInt64.lt_irrefl _)
  · exact Std.le_antisymm h₁ h₂

/-- With distinct ids there is one sorted list, so which sort `order` calls does not matter. -/
theorem order_unique {seed : Nat} {os : Array Out} (hid : (os.toList.map (·.id)).Nodup)
    {xs : List Out} (hp : xs.Perm os.toList)
    (hs : xs.Pairwise fun a b => before (key seed a.id, a) (key seed b.id, b)) :
    (order seed os).toList = xs := by
  have hsorted : (order seed os).toList.Pairwise
      fun a b => before (key seed a.id, a) (key seed b.id, b) := by
    have h := Array.pairwise_mergeSort before_trans before_total
      (xs := os.map fun o => (key seed o.id, o))
    simp only [order, Array.toList_map, List.pairwise_map]
    refine h.imp_of_mem fun {a b} ha hb hab => ?_
    simp only [Array.mem_toList_iff, Array.mem_mergeSort, Array.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact hab
  refine ((order_perm seed os).trans hp.symm).eq_of_pairwise ?_ hsorted hs
  intro a b ha hb hab hba
  exact List.inj_on_of_nodup_map hid ((order_perm seed os).mem_iff.1 ha) (hp.mem_iff.1 hb)
    (before_antisymm hab hba)

/-- The shards of one modulus and seed return every mutant exactly once, repeats included. -/
theorem select_shards_perm (seed : Nat) (os : Array Out) {n : Nat} (hn : 0 < n) :
    ((List.finRange n).flatMap fun k : Fin n =>
      (select { seed, shard := some ⟨n, k, hn, k.isLt⟩ } os).toList).Perm os.toList := by
  have h := MitosGate.IndexMod.byMod_join_perm (order seed os).toList hn
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map] at h
  exact h.trans (order_perm seed os)

theorem select_unsharded_perm (seed : Nat) (os : Array Out) :
    (select { seed } os).toList.Perm os.toList := order_perm seed os

/-- Among distinct mutants, each is in the share of exactly one shard. -/
theorem select_exactly_one (seed : Nat) {os : Array Out} (hd : os.toList.Nodup) {n : Nat}
    (hn : 0 < n) {o : Out} (ho : o ∈ os) :
    ∃ k : Fin n, o ∈ select { seed, shard := some ⟨n, k, hn, k.isLt⟩ } os ∧
      ∀ j : Fin n, o ∈ select { seed, shard := some ⟨n, j, hn, j.isLt⟩ } os → j = k := by
  have hp := order_perm seed os
  obtain ⟨k, hk, hmem, huniq⟩ := MitosGate.IndexMod.exactly_one_byMod hn (hp.nodup_iff.2 hd)
    (hp.mem_iff.2 (Array.mem_toList_iff.2 ho))
  exact ⟨⟨k, hk⟩, by simpa [select] using hmem,
    fun j hj => Fin.ext (huniq j j.isLt (by simpa [select] using hj))⟩

theorem select_limit (sel : Sel) (l : Nat) (os : Array Out) :
    (select { sel with limit := some l } os).toList =
      (select { sel with limit := none } os).toList.take l := by
  simp [select]

theorem select_limit_prefix (sel : Sel) (l : Nat) (os : Array Out) :
    (select { sel with limit := some l } os).toList <+:
      (select { sel with limit := none } os).toList :=
  select_limit sel l os ▸ List.take_prefix _ _

theorem select_limit_size (sel : Sel) (l : Nat) (os : Array Out) :
    (select { sel with limit := some l } os).size ≤ l := by
  rw [← Array.length_toList, select_limit]
  exact List.length_take_le _ _

structure Generated where
  outs    : Array Out
  total   : Nat
  dropped : Nat
  dups    : Nat

structure Kept where
  outs  : Array Out := #[]
  texts : Std.HashSet String := {}
  ids   : Std.HashSet String := {}
  dups  : Nat := 0

def Kept.add (s : Kept) : Option Out → Kept
  | none => s
  | some o =>
    if s.texts.contains o.text || s.ids.contains o.id then { s with dups := s.dups + 1 }
    else { s with outs := s.outs.push o, texts := s.texts.insert o.text, ids := s.ids.insert o.id }

def generateText (file src : String) (cmds : Array Syntax) : Generated :=
  let cs := candidates src cmds
  let s := cs.foldl (fun s c => s.add (toOut file src c)) ({} : Kept)
  { outs := s.outs, total := cs.size, dropped := cs.size - s.outs.size - s.dups, dups := s.dups }

/-- The two sets hold what `outs` holds, and nothing in `outs` repeats. -/
structure Kept.Ok (s : Kept) : Prop where
  texts : ∀ t, t ∈ s.texts ↔ t ∈ s.outs.toList.map (·.text)
  ids   : ∀ i, i ∈ s.ids ↔ i ∈ s.outs.toList.map (·.id)
  textsNodup : (s.outs.toList.map (·.text)).Nodup
  idsNodup   : (s.outs.toList.map (·.id)).Nodup

theorem Kept.Ok.add {s : Kept} (h : s.Ok) (o : Option Out) : (s.add o).Ok := by
  cases o with
  | none => exact h
  | some o =>
    unfold Kept.add
    dsimp only
    split
    · exact ⟨h.texts, h.ids, h.textsNodup, h.idsNodup⟩
    · rename_i hnew
      simp only [Bool.or_eq_true, not_or, Std.HashSet.contains_iff_mem, h.texts, h.ids] at hnew
      refine ⟨fun t => ?_, fun i => ?_, ?_, ?_⟩
      · simp only [Std.HashSet.mem_insert, h.texts, beq_iff_eq, Array.toList_push, List.map_append,
          List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.symm.imp_right Eq.symm, fun h => h.symm.imp_left Eq.symm⟩
      · simp only [Std.HashSet.mem_insert, h.ids, beq_iff_eq, Array.toList_push, List.map_append,
          List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.symm.imp_right Eq.symm, fun h => h.symm.imp_left Eq.symm⟩
      · simpa [List.nodup_append, h.textsNodup] using fun a ha e => hnew.1 (by simpa using ⟨a, ha, e⟩)
      · simpa [List.nodup_append, h.idsNodup] using fun a ha e => hnew.2 (by simpa using ⟨a, ha, e⟩)

theorem Kept.foldl_ok {α : Type} (f : α → Option Out) (cs : List α) {s : Kept} (h : s.Ok) :
    (cs.foldl (fun s c => s.add (f c)) s).Ok := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih (h.add (f c))

theorem Kept.add_count (s : Kept) (o : Option Out) :
    (s.add o).outs.size + (s.add o).dups + (if o.isNone then 1 else 0) =
      s.outs.size + s.dups + 1 := by
  cases o with
  | none => rfl
  | some o =>
    unfold Kept.add
    dsimp only
    split <;> simp <;> omega

theorem Kept.foldl_count {α : Type} (f : α → Option Out) (cs : List α) (s : Kept) :
    (cs.foldl (fun s c => s.add (f c)) s).outs.size + (cs.foldl (fun s c => s.add (f c)) s).dups +
      cs.countP (fun c => (f c).isNone) = s.outs.size + s.dups + cs.length := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    have hc := ih (s.add (f c))
    have ha := s.add_count (f c)
    simp only [List.foldl_cons, List.countP_cons, List.length_cons]
    omega

theorem generateText_distinct (file src : String) (cmds : Array Syntax) :
    ((generateText file src cmds).outs.toList.map (·.id)).Nodup ∧
      ((generateText file src cmds).outs.toList.map (·.text)).Nodup := by
  have h := Kept.foldl_ok (toOut file src) (candidates src cmds).toList (s := {})
    ⟨by simp, by simp, by simp, by simp⟩
  rw [Array.foldl_toList] at h
  exact ⟨h.idsNodup, h.textsNodup⟩

/-- `dropped` is a subtraction. It counts exactly the candidates that `toOut` refuses. -/
theorem generateText_dropped (file src : String) (cmds : Array Syntax) :
    (generateText file src cmds).dropped =
      (candidates src cmds).countP fun c => (toOut file src c).isNone := by
  have h := Kept.foldl_count (toOut file src) (candidates src cmds).toList {}
  simp only [Array.foldl_toList, Array.countP_toList, Array.length_toList, Array.size_empty] at h
  simp only [generateText]
  omega

theorem generateText_total (file src : String) (cmds : Array Syntax) :
    let g := generateText file src cmds
    g.total = g.outs.size + g.dropped + g.dups := by
  have h := Kept.foldl_count (toOut file src) (candidates src cmds).toList {}
  simp only [Array.foldl_toList, Array.countP_toList, Array.length_toList, Array.size_empty] at h
  simp only [generateText]
  omega

/-- What `--generate --shard` writes: each kept mutant is in exactly one shard. -/
theorem generated_exactly_one (file src : String) (cmds : Array Syntax) (seed : Nat) {n : Nat}
    (hn : 0 < n) {o : Out} (ho : o ∈ (generateText file src cmds).outs) :
    let outs := (generateText file src cmds).outs
    ∃ k : Fin n, o ∈ select { seed, shard := some ⟨n, k, hn, k.isLt⟩ } outs ∧
      ∀ j : Fin n, o ∈ select { seed, shard := some ⟨n, j, hn, j.isLt⟩ } outs → j = k :=
  select_exactly_one seed (.of_map _ (generateText_distinct file src cmds).1) hn ho

def parseIs (src : String) (file : String) : IO (Except String (Array Syntax)) := do
  let env ← Lint.syntaxEnv
  match ← MitosGate.Lint.parse env src with
  | .ok (_, _, cmds) => return .ok cmds
  | .error v => return .error s!"{file}: {v.line}:{v.col}: {v.msg}"

def reproduces (src : String) (m : Mutant) : Option String :=
  match m.edits with
  | [e] => applyEdit src e.find e.replace
  | _ => none

/-- A candidate holds the text that its edit makes, so `reportCases` does not apply the edit again. -/
theorem reproduces_text {file src : String} {c : Cand} {o : Out} (h : toOut file src c = some o) :
    reproduces src o.mutant = some o.text := by
  simp only [toOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, text, ht, _, -, h⟩ := h
  cases h
  exact ht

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
    match outs.find? (fun o => some o.text == want) with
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
