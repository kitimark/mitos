import Lean
import Main
import Mitos.Search
import Mitos.Exact
import Mitos.Extension
/-! One line for each declaration of the program: its name, and a hash of its type and its value. A move of code between
files leaves all of these lines alone, whatever the program is asked. The name of a private declaration has its file in
it, so that part is left out. Names of bound variables do not count. Lean shares helpers such as `f.match_1` between the
functions of one file, so a helper counts as its own text, where it is used, and has no line.
    lake --dir cli build Mitos mitos && lake --dir cli env lean tests-same.lean | sort > after.txt; diff before.txt after.txt -/
open Lean

def user (n : Name) : Name := let n := (privateToUserName? n).getD n; if (`Cli.Commands).isPrefixOf n then n.replacePrefix `Cli.Commands .anonymous else n

def helper (n : Name) : Bool := match user n with
  | .str _ s => ["match_", "_sparseCasesOn_", "_proof_"].any (s.startsWith ·)
  | .num .. => false
  | _ => false

partial def h (env : Environment) (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some x := (← get)[e]? then return x
  let r ← match e with
    | .const n us =>
      if helper n then if let some v := (env.find? n).bind (·.value? (allowOpaque := true)) then return mixHash (hash us) (← h env v)
      return mixHash 3 (mixHash (hash (toString (user n))) (hash us))
    | .app f a => return mixHash 5 (mixHash (← h env f) (← h env a))
    | .lam _ t b i => return mixHash (7 + hash i) (mixHash (← h env t) (← h env b))
    | .forallE _ t b i => return mixHash (17 + hash i) (mixHash (← h env t) (← h env b))
    | .letE _ t v b _ => return mixHash 29 (mixHash (← h env t) (mixHash (← h env v) (← h env b)))
    | .mdata _ e => h env e
    | .proj s i e => return mixHash (31 + hash i) (mixHash (hash (toString (user s))) (← h env e))
    | .lit (.strVal s) => return mixHash 37 (hash s)
    | .lit (.natVal n) => return mixHash 41 (hash n)
    | .bvar i => return mixHash 43 (hash i)
    | .sort u => return mixHash 47 (hash (toString u))
    | e => return hash e
  modify (·.insert e r)
  return r

run_meta do
  let env ← getEnv
  for (m, i) in env.header.moduleNames.zipIdx do
    unless [`Cli, `Mitos, `Main].contains m.getRoot do continue
    for n in env.header.moduleData[i]!.constNames do
      if helper n then continue
      let some c := env.find? n | continue
      let (x, _) := (do return mixHash (← h env c.type) (← match c.value? (allowOpaque := true) with | some v => h env v | none => pure 7919)).run {}
      -- What runs can be something else than the value.
      let runs := match Compiler.getImplementedBy? env n with | some b => s!" runs {user b}" | none => ""
      IO.println s!"{user n} {c.levelParams.length} {x}{runs}{if isExtern env n then " extern" else ""}{if Compiler.hasCSimpAttribute env n then " csimp" else ""}"
