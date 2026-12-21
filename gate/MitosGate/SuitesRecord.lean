module

public import MitosGate.Base.Text
public import MitosGate.IndexMod
import all MitosGate.IndexMod

@[expose] public section

namespace MitosGate.SuitesRecord

open MitosGate.Base.Text MitosGate.IndexMod

def recordVersion : Nat := 1

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isLowerHex (n : Nat) (s : String) : Bool :=
  s.length == n && s.toList.all isLowerHexChar

def isPosDecimal (s : String) : Bool :=
  match s.toList with
  | c :: cs => ('1' ≤ c && c ≤ '9') && cs.all fun d => '0' ≤ d && d ≤ '9'
  | [] => false

def isSafeFieldChar (c : Char) : Bool :=
  c != '\t' && c != '\n' && c != '\r' && c != Char.ofNat 0

def isSafeField (s : String) : Bool :=
  !s.isEmpty && s.toList.all isSafeFieldChar

structure Sha40 where
  val : String
  valid : isLowerHex 40 val = true
  deriving DecidableEq, Repr

structure Sha256Hex where
  val : String
  valid : isLowerHex 64 val = true
  deriving DecidableEq, Repr

structure RunId where
  val : String
  valid : isPosDecimal val = true
  deriving DecidableEq, Repr

structure CheckoutIdentity where
  run : RunId
  commit : Sha40
  tree : Sha40
  deriving DecidableEq, Repr

structure SuiteEntry where
  path : String
  digest : Sha256Hex
  safe : isSafeField path = true
  deriving DecidableEq, Repr

structure RecordedRow where
  path : String
  digest : Sha256Hex
  exitCode : Nat
  logFile : String
  safePath : isSafeField path = true
  safeLog : isSafeField logFile = true
  deriving DecidableEq, Repr

structure ShardRecord where
  version : Nat
  identity : CheckoutIdentity
  shard : Shard
  rows : List RecordedRow
  deriving DecidableEq, Repr

inductive RecordParseError where
  | missingHeader
  | badVersion (got : String)
  | badRunId (got : String)
  | badCommit (got : String)
  | badTree (got : String)
  | badShard (got : String)
  | badRow (lineNo : Nat)
  deriving DecidableEq, Repr

def logFileName (pos : Nat) : String :=
  let s := Nat.repr pos
  let pad := if s.length < 3 then String.ofList (List.replicate (3 - s.length) '0') else ""
  pad ++ s ++ ".log"

def stripPrefix (pre s : String) : Option String :=
  if List.isPrefixOf pre.toList s.toList then
    some (String.ofList (s.toList.drop pre.toList.length))
  else
    none

theorem stripPrefix_append (pre s : String) :
    stripPrefix pre (pre ++ s) = some s := by
  have hp : List.isPrefixOf pre.toList (pre.toList ++ s.toList) = true := by
    rw [List.isPrefixOf_iff_prefix]
    exact List.prefix_append pre.toList s.toList
  simp only [stripPrefix, String.toList_append, hp, ↓reduceIte, List.drop_left, String.ofList_toList]

def renderRow (row : RecordedRow) : String :=
  row.path ++ "\t" ++ row.digest.val ++ "\t" ++ Nat.repr row.exitCode ++ "\t" ++ row.logFile

def headerLines (r : ShardRecord) : List String :=
  [ "version=" ++ Nat.repr r.version,
    "run=" ++ r.identity.run.val,
    "commit=" ++ r.identity.commit.val,
    "tree=" ++ r.identity.tree.val,
    "shard=" ++ r.shard.render ]

def renderRecord (r : ShardRecord) : String :=
  String.ofList
    (['\n'].intercalate ((headerLines r ++ r.rows.map renderRow ++ [""]).map String.toList))

def parseRow (lineNo : Nat) (line : String) : Except RecordParseError RecordedRow :=
  match splitStr '\t' line with
  | [p, d, e, l] =>
    if hp : isSafeField p = true then
      if hd : isLowerHex 64 d = true then
        match parseCanonNat e with
        | some code =>
          if hl : isSafeField l = true then
            .ok ⟨p, ⟨d, hd⟩, code, l, hp, hl⟩
          else .error (.badRow lineNo)
        | none => .error (.badRow lineNo)
      else .error (.badRow lineNo)
    else .error (.badRow lineNo)
  | _ => .error (.badRow lineNo)

def parseRows (lineNo : Nat) : List String → Except RecordParseError (List RecordedRow)
  | [] => .ok []
  | line :: rest =>
    match parseRow lineNo line with
    | .error err => .error err
    | .ok row =>
      match parseRows (lineNo + 1) rest with
      | .error err => .error err
      | .ok rows => .ok (row :: rows)

def parseRecord (raw : String) : Except RecordParseError ShardRecord :=
  let ls := linesOf raw
  match ls.getLast? with
  | some "" =>
    match ls.dropLast with
    | vLine :: runLine :: commitLine :: treeLine :: shardLine :: rowLines =>
      if vLine != "version=1" then .error (.badVersion vLine)
      else
        match stripPrefix "run=" runLine with
        | none => .error (.badRunId runLine)
        | some runStr =>
          if hrun : isPosDecimal runStr = true then
            match stripPrefix "commit=" commitLine with
            | none => .error (.badCommit commitLine)
            | some commitStr =>
              if hcommit : isLowerHex 40 commitStr = true then
                match stripPrefix "tree=" treeLine with
                | none => .error (.badTree treeLine)
                | some treeStr =>
                  if htree : isLowerHex 40 treeStr = true then
                    match stripPrefix "shard=" shardLine with
                    | none => .error (.badShard shardLine)
                    | some shardStr =>
                      match Shard.parse shardStr with
                      | none => .error (.badShard shardStr)
                      | some sh =>
                        match parseRows 6 rowLines with
                        | .error err => .error err
                        | .ok rows =>
                          .ok {
                            version := recordVersion
                            identity := ⟨⟨runStr, hrun⟩, ⟨commitStr, hcommit⟩, ⟨treeStr, htree⟩⟩
                            shard := sh
                            rows := rows
                          }
                  else .error (.badTree treeStr)
              else .error (.badCommit commitStr)
          else .error (.badRunId runStr)
    | _ => .error .missingHeader
  | _ => .error .missingHeader

theorem parseRecord_version_one {raw : String} {r : ShardRecord}
    (h : parseRecord raw = .ok r) : r.version = recordVersion := by
  unfold parseRecord at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · split at h
              · split at h
                · cases h
                · split at h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · injection h with hrec
                          rw [← hrec]
                  · cases h
              · cases h
          · cases h
    · cases h
  · cases h

private theorem char_not_mem_of_safeField {s : String} (h : isSafeField s = true)
    {c : Char} (hc : isSafeFieldChar c = false) : c ∉ s.toList := by
  unfold isSafeField at h
  rw [Bool.and_eq_true] at h
  have hall := List.all_eq_true.1 h.2
  intro hmem
  have htrue := hall c hmem
  rw [hc] at htrue
  cases htrue

private theorem char_not_mem_of_lowerHex {n : Nat} {s : String} (h : isLowerHex n s = true)
    {c : Char} (hc : isLowerHexChar c = false) : c ∉ s.toList := by
  unfold isLowerHex at h
  rw [Bool.and_eq_true] at h
  have hall := List.all_eq_true.1 h.2
  intro hmem
  have htrue := hall c hmem
  rw [hc] at htrue
  cases htrue

private theorem nl_not_mem_of_posDecimal {s : String} (h : isPosDecimal s = true) :
    '\n' ∉ s.toList := by
  unfold isPosDecimal at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c cs =>
    simp only [hs, Bool.and_eq_true] at h
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have hc := h.1
      revert hc
      decide
    · have hall := List.all_eq_true.1 h.2 '\n' hmem
      revert hall
      decide

private theorem nl_not_mem_shard_render (sh : Shard) : '\n' ∉ sh.render.toList := by
  have hr : '\n' ∉ (Nat.repr sh.residue).toList := char_not_mem_repr (by decide)
  have hm : '\n' ∉ (Nat.repr sh.modulus).toList := char_not_mem_repr (by decide)
  have hs : '\n' ∉ "/".toList := by decide
  simp only [Shard.render, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨hr, hs⟩, hm⟩

private theorem nl_not_mem_renderRow (row : RecordedRow) : '\n' ∉ (renderRow row).toList := by
  have hp : '\n' ∉ row.path.toList := char_not_mem_of_safeField row.safePath (by decide)
  have hd : '\n' ∉ row.digest.val.toList := char_not_mem_of_lowerHex row.digest.valid (by decide)
  have he : '\n' ∉ (Nat.repr row.exitCode).toList := char_not_mem_repr (by decide)
  have hl : '\n' ∉ row.logFile.toList := char_not_mem_of_safeField row.safeLog (by decide)
  have ht : '\n' ∉ "\t".toList := by decide
  simp only [renderRow, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨⟨⟨⟨hp, ht⟩, hd⟩, ht⟩, he⟩, ht⟩, hl⟩

private theorem nl_not_mem_headerLines (r : ShardRecord) :
    ∀ s ∈ headerLines r, '\n' ∉ s.toList := by
  intro s hs
  simp only [headerLines, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, char_not_mem_repr (n := r.version) (c := '\n') (by decide)⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, nl_not_mem_of_posDecimal r.identity.run.valid⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, char_not_mem_of_lowerHex r.identity.commit.valid (c := '\n') (by decide)⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, char_not_mem_of_lowerHex r.identity.tree.valid (c := '\n') (by decide)⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, nl_not_mem_shard_render r.shard⟩

private theorem splitStr_renderRow (row : RecordedRow) :
    splitStr '\t' (renderRow row) =
      [row.path, row.digest.val, Nat.repr row.exitCode, row.logFile] := by
  have hp : '\t' ∉ row.path.toList := char_not_mem_of_safeField row.safePath (by decide)
  have hd : '\t' ∉ row.digest.val.toList := char_not_mem_of_lowerHex row.digest.valid (by decide)
  have he : '\t' ∉ (Nat.repr row.exitCode).toList := char_not_mem_repr (by decide)
  have hl : '\t' ∉ row.logFile.toList := char_not_mem_of_safeField row.safeLog (by decide)
  have hlist :
      (renderRow row).toList =
        row.path.toList ++ '\t' :: (row.digest.val.toList ++
          '\t' :: ((Nat.repr row.exitCode).toList ++ '\t' :: row.logFile.toList)) := by
    simp only [renderRow, String.toList_append, List.append_assoc]
    rfl
  unfold splitStr
  rw [hlist, List.splitOn_append_cons_self_of_not_mem hp,
    List.splitOn_append_cons_self_of_not_mem hd, List.splitOn_append_cons_self_of_not_mem he,
    List.splitOn_eq_singleton hl]
  simp only [List.map_cons, List.map_nil, String.ofList_toList]

private theorem parseRow_renderRow (lineNo : Nat) (row : RecordedRow) :
    parseRow lineNo (renderRow row) = .ok row := by
  cases row with
  | mk p d e l hp hl =>
    cases d with
    | mk dv hdv =>
      simp only [parseRow, splitStr_renderRow, hp, hdv, parseCanonNat_repr, hl, ↓reduceDIte]

private theorem parseRows_map_renderRow (lineNo : Nat) (rows : List RecordedRow) :
    parseRows lineNo (rows.map renderRow) = .ok rows := by
  induction rows generalizing lineNo with
  | nil => rfl
  | cons row rest ih =>
    simp [parseRows, parseRow_renderRow, ih]

private theorem linesOf_renderRecord (r : ShardRecord) :
    linesOf (renderRecord r) = headerLines r ++ r.rows.map renderRow ++ [""] := by
  let ls := headerLines r ++ r.rows.map renderRow ++ [""]
  have hne : ls.map String.toList ≠ [] := by
    simp [ls]
  have hsep : ∀ p ∈ ls.map String.toList, '\n' ∉ p := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨s, hs, rfl⟩
    simp only [ls, List.mem_append, List.mem_map, List.mem_singleton] at hs
    rcases hs with (hh | ⟨row, _, rfl⟩) | rfl
    · exact nl_not_mem_headerLines r s hh
    · exact nl_not_mem_renderRow row
    · simp
  unfold linesOf splitStr renderRecord
  rw [String.toList_ofList, List.splitOn_intercalate '\n' hsep hne, List.map_map]
  have hcomp : String.ofList ∘ String.toList = id := by
    funext s
    exact String.ofList_toList
  simp [ls, hcomp]

theorem parseRecord_render (r : ShardRecord) (hv : r.version = recordVersion) :
    parseRecord (renderRecord r) = .ok r := by
  have hlines := linesOf_renderRecord r
  have hlast : (linesOf (renderRecord r)).getLast? = some "" := by
    rw [hlines, List.getLast?_concat]
  have hdrop : (linesOf (renderRecord r)).dropLast = headerLines r ++ r.rows.map renderRow := by
    rw [hlines, List.dropLast_concat]
  cases r with
  | mk ver id sh rows =>
    cases id with
    | mk run commit tree =>
      cases run with
      | mk runVal hrun =>
        cases commit with
        | mk commitVal hcommit =>
          cases tree with
          | mk treeVal htree =>
            simp only at hv
            subst hv
            unfold parseRecord
            dsimp only
            rw [hlast, hdrop]
            simp only [headerLines, recordVersion, List.cons_append, List.nil_append,
              stripPrefix_append, hrun, hcommit, htree, Shard.parse_render,
              parseRows_map_renderRow, ↓reduceDIte]
            rfl

namespace Fixture

set_option maxRecDepth 8192

private def decExcept [DecidableEq ε] [DecidableEq α] : (a b : Except ε α) → Decidable (a = b)
  | .ok a, .ok b =>
    if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun he => h (Except.ok.inj he))
  | .error a, .error b =>
    if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun he => h (Except.error.inj he))
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

@[no_expose]
local instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := decExcept

def hex40a : String := "0123456789abcdef0123456789abcdef01234567"
def hex40b : String := "fedcba9876543210fedcba9876543210fedcba98"
def hex64a : String := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

def sampleRecord : ShardRecord where
  version := recordVersion
  identity := ⟨⟨"12345", by decide⟩, ⟨hex40a, by decide⟩, ⟨hex40b, by decide⟩⟩
  shard := ⟨3, 0, by decide, by decide⟩
  rows := [
    ⟨"gate/01 space-test.sh", ⟨hex64a, by decide⟩, 0, "000.log", by decide, by decide⟩,
    ⟨"gate/03-test.sh", ⟨hex64a, by decide⟩, 9, "001.log", by decide, by decide⟩
  ]

def emptyRowsRecord : ShardRecord :=
  { sampleRecord with rows := [] }

theorem logFileNameFormatting :
    logFileName 0 = "000.log" ∧ logFileName 9 = "009.log" ∧
      logFileName 10 = "010.log" ∧ logFileName 123 = "123.log" ∧
      logFileName 1000 = "1000.log" := by
  decide

theorem roundtripMultiRow :
    parseRecord (renderRecord sampleRecord) = .ok sampleRecord := by
  decide

theorem roundtripZeroRows :
    parseRecord (renderRecord emptyRowsRecord) = .ok emptyRowsRecord := by
  decide

theorem rejectMissingTrailingNewline :
    parseRecord (String.ofList ((renderRecord emptyRowsRecord).toList.dropLast)) =
      .error .missingHeader := by
  decide

theorem rejectCrlfHeader :
    parseRecord ("version=1\r\nrun=1\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badVersion "version=1\r") := by
  decide

theorem rejectWrongVersion :
    parseRecord ("version=2\nrun=1\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badVersion "version=2") := by
  decide

theorem rejectBoolVersion :
    parseRecord ("version=true\nrun=1\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badVersion "version=true") := by
  decide

theorem rejectDuplicateHeader :
    parseRecord ("version=1\nversion=1\nrun=1\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badRunId "version=1") := by
  decide

theorem rejectZeroRunId :
    parseRecord ("version=1\nrun=0\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badRunId "0") := by
  decide

theorem rejectUppercaseCommit :
    parseRecord ("version=1\nrun=1\ncommit=" ++ "A" ++ String.ofList (hex40a.toList.drop 1) ++
      "\ntree=" ++ hex40b ++ "\nshard=0/1\n") =
      .error (.badCommit ("A" ++ String.ofList (hex40a.toList.drop 1))) := by
  decide

theorem rejectLeadingZeroShard :
    parseRecord ("version=1\nrun=1\ncommit=" ++ hex40a ++ "\ntree=" ++ hex40b ++ "\nshard=00/3\n") =
      .error (.badShard "00/3") := by
  decide

theorem rejectLeadingZeroExit :
    parseRecord (renderRecord emptyRowsRecord ++ "gate/a-test.sh\t" ++ hex64a ++ "\t00\t000.log\n") =
      .error (.badRow 6) := by
  decide

theorem rejectBoolExit :
    parseRecord (renderRecord emptyRowsRecord ++ "gate/a-test.sh\t" ++ hex64a ++ "\tfalse\t000.log\n") =
      .error (.badRow 6) := by
  decide

theorem rejectFloatExit :
    parseRecord (renderRecord emptyRowsRecord ++ "gate/a-test.sh\t" ++ hex64a ++ "\t0.0\t000.log\n") =
      .error (.badRow 6) := by
  decide

theorem rejectExtraColumn :
    parseRecord (renderRecord emptyRowsRecord ++ "gate/a-test.sh\t" ++ hex64a ++ "\t0\t000.log\textra\n") =
      .error (.badRow 6) := by
  decide

theorem rejectTrailingBlankLine :
    parseRecord (renderRecord emptyRowsRecord ++ "\n") =
      .error (.badRow 6) := by
  decide

end Fixture

end MitosGate.SuitesRecord
