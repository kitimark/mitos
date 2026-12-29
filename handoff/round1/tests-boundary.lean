import Lean
import Cli.Before
import Cli.Setup
import Cli.Rules
import Cli.Lead
import Cli.Show
import Mitos.Search
import Mitos.Extension
import Main
/-! What a pure module of `cli/` must not have. One line for each fault, and `checked` at the end. It takes a second:
    lake --dir cli env lean tests-boundary.lean -/
open Lean

/-- A module that holds decisions. After the split this is a folder: `Cli.Pure.*` and `Mitos.*`. -/
def pureModule (m : Name) : Bool :=
  m.getRoot == `Mitos && m != `Mitos.Extension || [`Cli.Found, `Cli.Shell, `Cli.Ask, `Cli.Show, `Cli.Ci].contains m || (`Cli.Pure).isPrefixOf m
/-- What only shells and drivers may import. -/
def ours (m : Name) : Bool := m.getRoot == `Cli || m.getRoot == `Mitos || m == `Main

def hasIO (e : Expr) : Bool := (e.find? fun x => x.isConst && [``IO, ``EIO, ``BaseIO, ``EST, ``ST].contains x.constName!).isSome

run_meta do
  let env ← getEnv
  let mut n := 0
  for (m, i) in env.header.moduleNames.zipIdx do
    unless pureModule m do continue
    for x in env.header.moduleData[i]!.imports do
      if ours x.module && !pureModule x.module then IO.println s!"{m} imports {x.module}, which is not pure"
    for c in env.header.moduleData[i]!.constNames do
      let some k := env.find? c | continue
      let c' := (privateToUserName? c).getD c
      -- Lean makes these for each type.
      if (c'.toString.splitOn ".ctorIdx").length > 1 then continue
      n := n + 1
      if k matches .opaqueInfo _ then IO.println s!"{m}: {c'} is partial or opaque"
      if hasIO k.type then IO.println s!"{m}: {c'} is IO"
      if k.isUnsafe && !(c matches .str _ "_unsafe_rec") then IO.println s!"{m}: {c'} is unsafe"
      if let some b := Compiler.getImplementedBy? env c then
        unless b == c ++ `_unsafe_rec do IO.println s!"{m}: {c'} runs {b} in its place"
      if isExtern env c then IO.println s!"{m}: {c'} is extern"
      if k matches .axiomInfo _ then IO.println s!"{m}: {c'} is an axiom"
      if k matches .thmInfo _ then
        for a in ← collectAxioms c do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do IO.println s!"{m}: {c'} rests on {a}"
  IO.println s!"checked {n}"
