module

public import Lake.Toml
public import Lean.Data.Json

@[expose] public section

/-!
A `lakefile.toml` as Lake reads it, with the reader of the pinned toolchain's Lake. `Suite.ModuleSystem`
asks each package of the repository for its keys. Lake's parser is trusted.
-/

namespace MitosGate.LakeToml

/-- A TOML value as `Lake.Toml` reads it, without its source positions. A key is the one name
component `Lake.Toml` gives it. -/
inductive Value where
  | str (s : String)
  | int (n : Int)
  /-- A float, as `Lake.Toml` prints it. -/
  | float (shown : String)
  | bool (b : Bool)
  /-- A date or a time, as `Lake.Toml` prints it. -/
  | time (shown : String)
  | arr (xs : List Value)
  | table (kvs : List (String × Value))
  deriving Repr, Inhabited

abbrev Table := List (String × Value)

/-- The value of key `k`. -/
def lookup (k : String) (t : Table) : Option Value := (t.find? (·.1 == k)).map (·.2)

/-- The key `Lake.Toml` gives one name component. -/
def keyOf : Lean.Name → String
  | .str .anonymous s => s
  | k => k.toString

def ofToml : Lake.Toml.Value → Value
  | .string _ s => .str s
  | .integer _ n => .int n
  | .float _ n => .float (toString n)
  | .boolean _ b => .bool b
  | .dateTime _ dt => .time (toString dt)
  | .array _ xs => .arr (xs.toList.map ofToml)
  | .table' _ t => .table (t.items.toList.map fun kv => (keyOf kv.1, ofToml kv.2))
termination_by v => v
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    cases xs
    simp_all
    omega
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    obtain ⟨⟨items⟩, indices⟩ := t
    obtain ⟨k, v⟩ := kv
    simp_all
    omega

/-- The entries of a table, in Lake's order. -/
def tableOf (t : Lake.Toml.Table) : Table := t.items.toList.map fun kv => (keyOf kv.1, ofToml kv.2)

/-- The file as Lake's `loadTomlConfig` reads it: `IO.FS.readFile`, then `Lake.Toml.loadToml`. -/
def loadTable (path : String) : ExceptT String IO Table := do
  let input ← match ← (IO.FS.readFile path).toBaseIO with
    | .error e => throw (toString e)
    | .ok input => pure input
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext input path)).toBaseIO with
  | .ok t => return tableOf t
  | .error log => throw ("; ".intercalate (← log.toList.mapM fun m => return (← m.toString).trimAscii.copy))

end MitosGate.LakeToml
