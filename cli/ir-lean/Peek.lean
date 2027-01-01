import Lean

/-!
# The names in an entry of an extension, whatever its type

An attribute, a command or an `initialize` puts something into an extension of Lean's environment, and the compiled file keeps it. What it is depends on the
extension, and a library can have its own. But each name in it is a name: Lean keeps the hash of a name inside of it, so nothing else passes for one.
-/

set_option autoImplicit false

open Lean

namespace Peek

-- An object starts with 8 bytes: the count of who has it, its size, the number of its parts and its tag. Seen as an array of bytes its data is behind 24.
@[inline] private unsafe def byte (o : NonScalar) (i : USize) : UInt8 := (unsafeCast o : ByteArray).uget (i - 24) lcProof
@[inline] private unsafe def part (o : NonScalar) (i : Nat) : NonScalar := (unsafeCast o : Array NonScalar).uget (USize.ofNat i - 2) lcProof
@[inline] private unsafe def isNumber (o : NonScalar) : Bool := ptrAddrUnsafe o &&& 1 == 1
@[inline] private unsafe def tag (o : NonScalar) : UInt8 := byte o 7
@[inline] private unsafe def parts (o : NonScalar) : UInt8 := byte o 6

private unsafe def hasForm (o : NonScalar) : Bool := (tag o == 1 || tag o == 2) && parts o == 2 && byte o 4 == 32

private unsafe def isName (o : NonScalar) : Bool :=
  hasForm o && let (p, s) := (part o 0, part o 1)
    (isNumber p || hasForm p) &&
      if tag o == 1 then !isNumber s && tag s == 249 && (unsafeCast o : Name).hash == (Name.str (unsafeCast p) (unsafeCast s)).hash
      else isNumber s && (unsafeCast o : Name).hash == (Name.num (unsafeCast p) (unsafeCast s)).hash

/-- What stands in an entry. -/
structure Seen where
  names : NameSet := {}
  /-- Those that a goal has to have before Lean takes the entry: they are in a key of a search tree. -/
  keys : NameSet := {}
deriving Inhabited

private unsafe def seenUnsafe (e : EnvExtensionEntry) : Seen := Id.run do
  -- A key of a search tree looks as this one does.
  let key : NonScalar := unsafeCast (Meta.DiscrTree.Key.const `a 0)
  let isKey (o : NonScalar) : Bool := tag o == tag key && parts o == 2 && !isNumber (part o 0) && isNumber (part o 1) && isName (part o 0)
  let mut done : Std.HashSet USize := {}
  let mut out : Seen := {}
  let mut todo : Array NonScalar := #[unsafeCast e]
  while !todo.isEmpty do
    let o := todo.back!
    todo := todo.pop
    if isNumber o || done.contains (ptrAddrUnsafe o) then continue
    done := done.insert (ptrAddrUnsafe o)
    let t := tag o
    if isName o then out := { out with names := out.names.insert (unsafeCast o) }
    else if t ≤ 243 then
      if isKey o then out := { out with keys := out.keys.insert (unsafeCast (part o 0)) }
      for i in [0:(parts o).toNat] do todo := todo.push (part o i)
    else if t == 246 then todo := todo ++ (unsafeCast o : Array NonScalar)
    -- A value that is made later, and a task.
    else if t == 251 || t == 252 then todo := todo.push (part o 0)
  return out

@[implemented_by seenUnsafe] opaque seen (e : EnvExtensionEntry) : Seen

end Peek
