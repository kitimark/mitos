import Mitos.Core
import Mitos.Core.Fact
import Mitos.Core.Graph
import Mitos.Core.Lines
import Mitos.Core.ModelExamples
import Mitos.Core.Obligations
import Mitos.Core.Spec
import Mitos.Core.Spec.Adequacy
import Mitos.Core.Spec.Chains
import Mitos.Core.Spec.Derivations
import Mitos.Core.Spec.Repo
import Mitos.Core.Spec.Resolve
import Mitos.Core.Spec.Run
import Mitos.Impl.Impact
import Mitos.Impl.Resolve
import Mitos.Proofs.Impact
import Mitos.Proofs.Impact.Nodup
import Mitos.Proofs.Resolve.Assumptions
import Mitos.Proofs.Resolve.Basic
import Mitos.Proofs.Resolve.Edges
import Mitos.Proofs.Resolve.Nodup
import Mitos.Proofs.Resolver
import Mitos.Proofs.Run
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.CSimpAttr

open Lean

-- Fails unless what Lean compiles for `Run.admit`, `Run.chainOf` and `Run.graph` is their kernel
-- definition. Run it from `core/`. It imports every module under `core/Mitos/`, and it fails if a
-- file there is not one of its imports, so a `csimp` theorem in any core module is seen. It walks
-- the types and values of the three and of every core constant (module root `Mitos`) they reach.
-- On a core constant it refuses `implemented_by`, `extern`, `init`, an `unsafe` or `partial`
-- body, and a compiled twin (`_unsafe_rec`) that Lean did not write for a recursive definition;
-- it walks the body of a twin Lean wrote. It refuses a `csimp` theorem declared in core that
-- replaces any constant the walk reaches. The toolchain and the pinned packages are trusted with
-- their pins.
#eval show CoreM Unit from do
  let env ← getEnv
  unless ← System.FilePath.pathExists ("Mitos" / "Core" / "Spec" / "Run.lean") do
    throwError "run this probe from core/: no Mitos/Core/Spec/Run.lean here"
  let files ← System.FilePath.walkDir "Mitos"
  let mods := (files.filter (·.extension == some "lean")).map fun f =>
    (f.withExtension "").components.foldl Name.str .anonymous
  let missing := mods.filter fun m => !env.header.moduleNames.contains m
  unless missing.isEmpty do
    throwError "add an import for each core module, so a csimp theorem in it is seen: {missing.toList}"
  let core (n : Name) := (env.getModuleIdxFor? n).any fun i =>
    (env.header.moduleNames[i.toNat]!).getRoot == `Mitos
  let csimp := Compiler.CSimp.ext.getState env
  let mut pending : Array Name := #[``Mitos.Run.admit, ``Mitos.Run.chainOf, ``Mitos.Run.graph]
  let mut seen : NameSet := {}
  let mut made : NameSet := {}
  let mut walked := 0
  let mut bad : Array String := #[]
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    if let some e := csimp.map.find? n then
      if core e.thmName then
        bad := bad.push s!"{n}: csimp {e.thmName} replaces it with {e.toDeclName}"
    unless core n do continue
    let some c := env.find? n | continue
    walked := walked + 1
    if c.isUnsafe then bad := bad.push s!"{n}: unsafe"
    if c.isPartial && !made.contains n then bad := bad.push s!"{n}: partial"
    if let some t := Compiler.getImplementedBy? env n then bad := bad.push s!"{n}: implemented_by {t}"
    if (getExternAttrData? env n).isSome then bad := bad.push s!"{n}: extern"
    if (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n then bad := bad.push s!"{n}: init"
    let twin := Compiler.mkUnsafeRecName n
    if let some t := env.find? twin then
      let byLean := t.isPartial && (← findDeclarationRanges? twin).isNone &&
        env.getModuleIdxFor? twin == env.getModuleIdxFor? n &&
        c matches .defnInfo { safety := .safe, .. }
      if byLean then
        made := made.insert twin
        pending := pending.push twin
      else
        bad := bad.push s!"{n}: compiled twin {twin} that Lean did not write"
    let body := ((c.value? true).map (·.getUsedConstants)).getD #[]
    pending := pending ++ c.type.getUsedConstants ++ body
  unless bad.isEmpty do
    throwError "other code than the kernel definition:\n{"\n".intercalate bad.toList}"
  IO.println s!"compiled code is the kernel definition: {mods.size} core modules imported; {walked} core constants walked from admit, chainOf and graph ({made.size} recursion twins Lean wrote: {made.toList}); {seen.size - walked} toolchain or package constants at the boundary"
