module

public import Lean.Data.Position
public import Lean.Parser.Extension
public import Lake.Toml.Load

public section

/-!
# Values of a TOML file

Lake's own parser reads the file.
-/

namespace Cli
open Lake.Toml (Table Value)

section Read
variable (t : Table)
def str? (k : Lean.Name) : Option String := match t.find? k with | some (.string _ s) => some s | _ => none
def strs? (k : Lean.Name) : Option (List String) := match t.find? k with
  | some (.array _ xs) => some <| xs.toList.filterMap fun | .string _ s => some s | _ => none
  | some (.string _ s) => some [s]
  | _ => none
def tables (k : Lean.Name) : List Table := match t.find? k with
  | some (.array _ xs) => xs.toList.filterMap fun | .table _ s => some s | _ => none
  | _ => []

variable (k : Lean.Name)

/-! The same, with an error for a value of another kind. One that is dropped without a word can hide a check. -/

def strictText? : Except String (Option String) := match t.find? k with
  | none => pure none
  | some (.string _ s) => pure (some s)
  | some _ => throw s!"`{k}` has to be a text in quotes"

def strictFlag (default : Bool) : Except String Bool := match t.find? k with
  | none => pure default
  | some (.boolean _ b) => pure b
  | some _ => throw s!"`{k}` has to be true or false, without quotes"

def strictTexts? : Except String (Option (List String)) := match t.find? k with
  | none => pure none
  | some (.string _ s) => pure (some [s])
  | some (.array _ xs) => some <$> xs.toList.mapM fun
    | .string _ s => pure s
    | _ => throw s!"each value of `{k}` has to be a text in quotes"
  | some _ => throw s!"`{k}` has to be a list of texts"

def strictTables : Except String (List Table) := match t.find? k with
  | none => pure []
  | some (.array _ xs) => xs.toList.mapM fun
    | .table _ s => pure s
    | _ => throw s!"each value of `{k}` has to be a table"
  | some _ => throw s!"`{k}` has to be a list of tables, as in [[{k}]]"
end Read

def parseToml (name text : String) : IO (Except String Table) := do
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext text name)).toBaseIO with
  | .ok t => return .ok t
  | .error e => return .error ("; ".intercalate (← e.toList.mapM fun m => return (← m.toString).trimAscii.copy))

/-- The line of a value, from 1, or 0 if there is none. -/
def lineOf (text : String) (t : Table) (k : Lean.Name) : Nat :=
  match (t.find? k).bind (·.ref.getPos?) with
  | some p => ((Lean.FileMap.ofString text).toPosition p).line
  | none => 0

end Cli
