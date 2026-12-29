import Lean
import Cli.Before
import Cli.Setup
import Cli.Rules
import Cli.Lead
import Cli.Show
import Mitos.Search
import Mitos.Extension
import Main
/-! Each function that is written in `Cli/` and `Mitos/`: its lines, whether it is `IO`, and which names of other files it uses. -/
open Lean Meta

/-- Whether `IO` (or a monad on top) is anywhere in the type: a function that gets an action counts too. -/
def isIO (e : Expr) : Bool := (e.find? fun x => match x with
  | .const n _ => [``IO, ``EIO, ``BaseIO, ``EST, ``ST].contains n | _ => false).isSome

run_meta do
  let env ← getEnv
  let mut rows : Array (Name × Name × Nat × Nat × String) := #[]
  let mut uses : Std.HashMap (Name × Name) NameSet := {}
  for (n, c) in env.constants.fold (fun l n c => (n, c) :: l) [] do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless m.getRoot == `Cli || m.getRoot == `Mitos || m == `Main do continue
    -- edges, from the value and the type of everything, also of what Lean made
    for u in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if let some j := env.getModuleIdxFor? u then
        let k := env.header.moduleNames[j.toNat]!
        if k != m && (k.getRoot == `Cli || k.getRoot == `Mitos) then
          uses := uses.insert (m, k) ((uses.getD (m, k) {}).insert ((privateToUserName? u).getD u))
    let some r ← findDeclarationRanges? n | continue
    if n.isInternalDetail && !isPrivateName n then continue
    let kind := match c with
      | .thmInfo _ => "theorem"
      | .inductInfo _ => "type"
      | .defnInfo d => if isIO d.type then "io" else
          if d.type.getForallBody.isSort then "prop" else "pure"
      | .opaqueInfo d => if isIO d.type then "io-partial" else "pure-partial"
      | _ => ""
    if kind != "" then rows := rows.push (m, n, r.range.pos.line, r.range.endPos.line, kind)
  -- A part of another one (a field, a `where`, an instance of `deriving`) is not counted again.
  let top := rows.filter fun (m, n, a, b, k) => !rows.any fun (m', n', a', b', k') =>
    m == m' && n != n' && a' ≤ a && b ≤ b' && ((a', b') != (a, b) || (k' == "type" && k != "type") || (k == k' && n'.lt n))
  for (m, n, a, b, k) in top do IO.println s!"D\t{m}\t{(privateToUserName? n).getD n}\t{a}\t{b}\t{k}"
  -- partial `where` parts count for the function around them
  for (m, n, a, _, k) in rows do if k.endsWith "partial" then IO.println s!"P\t{m}\t{(privateToUserName? n).getD n}\t{a}"
  for ((a, b), ns) in uses.toList do IO.println s!"E\t{a}\t{b}\t{ns.size}\t{" ".intercalate ((ns.toList.map toString).take 12)}"
