/-! The table of names with numbers for links. Core of Lean only. `encode` says what a file of these rows is; `decode` is the loader that is timed. -/
namespace Fmt

/-- A row mirrors one line of a reader, without a set or a hash map in it. -/
inductive Side where
  | any | name (n : String) | group (g : String)
  deriving DecidableEq, Repr

inductive Row where
  | link (unit rel src dst path : String) (line : Nat)
  | hole (unit rel : String) (src dst : Side) (why : String)
  | read (unit rel who : String)
  | name (unit rel name : String) (file note : Option String) (registered : Bool) (span : Option (String × Nat × Nat × String))
  | group (name : String) (of : Option String) (under : List String) (files names words : Option (List String)) (registered loosely : Bool)
  | apart (why : String) (names : List String)
  | call (json : String)
  | lostCall (to why : String)
  deriving DecidableEq, Repr

/-! ### Reading: a position in the bytes, and none if something is wrong -/

abbrev Get (α : Type) := Nat → Option (α × Nat)

@[inline] def pure' {α : Type} (a : α) : Get α := fun p => some (a, p)
@[inline] def andThen {α β : Type} (g : Get α) (f : α → Get β) : Get β := fun p =>
  match g p with | none => none | some (a, q) => f a q

variable (b : ByteArray)

def getVar (p : Nat) : Option (Nat × Nat) :=
  if h : p < b.size then
    let x := b[p].toNat
    if x < 128 then some (x, p + 1) else
      match getVar (p + 1) with
      | none => none
      | some (r, q) => some (x - 128 + 128 * r, q)
  else none
termination_by b.size - p

/-- `n` things, one after the other. -/
def getMany {α : Type} (g : Get α) : Nat → Array α → Get (Array α)
  | 0, out, p => some (out, p)
  | n + 1, out, p => match g p with
    | none => none
    | some (a, q) => getMany g n (out.push a) q

def getText : Get String := andThen (getVar b) fun n p =>
  if p + n ≤ b.size then match String.fromUTF8? (b.extract p (p + n)) with
    | some s => some (s, p + n) | none => none
  else none

section
variable (t : Array String)

@[inline] def getStr : Get String := andThen (getVar b) fun i p => match t[i]? with | some s => some (s, p) | none => none
def getBool : Get Bool := andThen (getVar b) fun n p => match n with | 0 => some (false, p) | 1 => some (true, p) | _ => none
def getOpt {α : Type} (g : Get α) : Get (Option α) := andThen (getVar b) fun n => match n with
  | 0 => pure' none | 1 => andThen g fun a => pure' (some a) | _ => fun _ => none
def getList : Get (List String) := andThen (getVar b) fun n => andThen (getMany (getStr b t) n #[]) fun a => pure' a.toList
def getSide : Get Side := andThen (getVar b) fun n => match n with
  | 0 => pure' .any | 1 => andThen (getStr b t) fun s => pure' (.name s) | 2 => andThen (getStr b t) fun s => pure' (.group s) | _ => fun _ => none
def getSpan : Get (String × Nat × Nat × String) :=
  andThen (getStr b t) fun f => andThen (getVar b) fun i => andThen (getVar b) fun j => andThen (getStr b t) fun o => pure' (f, i, j, o)

def getRow : Get Row := andThen (getVar b) fun k => match k with
  | 1 => andThen (getStr b t) fun u => andThen (getStr b t) fun r => andThen (getStr b t) fun x => andThen (getStr b t) fun y =>
      andThen (getStr b t) fun f => andThen (getVar b) fun n => pure' (.link u r x y f n)
  | 2 => andThen (getStr b t) fun u => andThen (getStr b t) fun r => andThen (getSide b t) fun x => andThen (getSide b t) fun y =>
      andThen (getStr b t) fun w => pure' (.hole u r x y w)
  | 3 => andThen (getStr b t) fun u => andThen (getStr b t) fun r => andThen (getStr b t) fun w => pure' (.read u r w)
  | 4 => andThen (getStr b t) fun u => andThen (getStr b t) fun r => andThen (getStr b t) fun n => andThen (getOpt b (getStr b t)) fun f =>
      andThen (getOpt b (getStr b t)) fun o => andThen (getBool b) fun g => andThen (getOpt b (getSpan b t)) fun s => pure' (.name u r n f o g s)
  | 5 => andThen (getStr b t) fun n => andThen (getOpt b (getStr b t)) fun o => andThen (getList b t) fun u => andThen (getOpt b (getList b t)) fun f =>
      andThen (getOpt b (getList b t)) fun ns => andThen (getOpt b (getList b t)) fun w => andThen (getBool b) fun r => andThen (getBool b) fun l =>
      pure' (.group n o u f ns w r l)
  | 6 => andThen (getStr b t) fun w => andThen (getList b t) fun ns => pure' (.apart w ns)
  | 7 => andThen (getStr b t) fun j => pure' (.call j)
  | 8 => andThen (getStr b t) fun x => andThen (getStr b t) fun w => pure' (.lostCall x w)
  | _ => fun _ => none
end

/-! ### The whole file: "MTF", the version, its size, a check sum, the names, the rows -/

def sumFrom (p : Nat) (h : UInt32) : UInt32 :=
  if hp : p < b.size then sumFrom (p + 1) ((h ^^^ b[p].toUInt32) * 16777619) else h
termination_by b.size - p

def le4 (n : Nat) : List UInt8 := [(n % 256).toUInt8, (n / 256 % 256).toUInt8, (n / 65536 % 256).toUInt8, (n / 16777216 % 256).toUInt8]
def version : UInt8 := 1
def getLe4 (p : Nat) (h : p + 4 ≤ b.size) : Nat := b[p].toNat + 256 * b[p+1].toNat + 65536 * b[p+2].toNat + 16777216 * b[p+3].toNat

def payload : Option (Array Row) :=
  match getVar b 12 with
  | none => none
  | some (n, p) => match getMany (getText b) n #[] p with
    | none => none
    | some (t, p) => match getVar b p with
      | none => none
      | some (m, p) => match getMany (getRow b t) m #[] p with
        | none => none
        | some (rows, p) => if p = b.size then some rows else none

def decode : Option (Array Row) :=
  if h : 12 ≤ b.size then
    if b[0] = 77 ∧ b[1] = 84 ∧ b[2] = 70 ∧ b[3] = version ∧ getLe4 b 4 (by omega) = b.size ∧ getLe4 b 8 (by omega) = (sumFrom b 12 2166136261).toNat
    then payload b else none
  else none

/-! ### What a file of these rows is -/

def putVar (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: putVar (n / 128)
def putText (s : String) : List UInt8 := putVar s.toByteArray.size ++ s.toByteArray.data.toList

section
-- `t` is any table that has each name of the rows.
variable (t : List String)
def putStr (s : String) : List UInt8 := putVar (t.idxOf s)
def putBool (b : Bool) : List UInt8 := putVar (if b then 1 else 0)
def putOpt {α : Type} (f : α → List UInt8) : Option α → List UInt8 | none => putVar 0 | some a => putVar 1 ++ f a
def putList (l : List String) : List UInt8 := putVar l.length ++ l.flatMap (putStr t)
def putSide : Side → List UInt8 | .any => putVar 0 | .name s => putVar 1 ++ putStr t s | .group s => putVar 2 ++ putStr t s
def putSpan (x : String × Nat × Nat × String) : List UInt8 := putStr t x.1 ++ (putVar x.2.1 ++ (putVar x.2.2.1 ++ putStr t x.2.2.2))
def putRow : Row → List UInt8
  | .link u r x y f n => putVar 1 ++ (putStr t u ++ (putStr t r ++ (putStr t x ++ (putStr t y ++ (putStr t f ++ putVar n)))))
  | .hole u r x y w => putVar 2 ++ (putStr t u ++ (putStr t r ++ (putSide t x ++ (putSide t y ++ putStr t w))))
  | .read u r w => putVar 3 ++ (putStr t u ++ (putStr t r ++ putStr t w))
  | .name u r n f o g s => putVar 4 ++ (putStr t u ++ (putStr t r ++ (putStr t n ++ (putOpt (putStr t) f ++ (putOpt (putStr t) o ++ (putBool g ++ putOpt (putSpan t) s))))))
  | .group n o u f ns w r l => putVar 5 ++ (putStr t n ++ (putOpt (putStr t) o ++ (putList t u ++ (putOpt (putList t) f ++ (putOpt (putList t) ns ++
      (putOpt (putList t) w ++ (putBool r ++ putBool l)))))))
  | .apart w ns => putVar 6 ++ (putStr t w ++ putList t ns)
  | .call j => putVar 7 ++ putStr t j
  | .lostCall x w => putVar 8 ++ (putStr t x ++ putStr t w)
end

def body (t : List String) (rows : List Row) : List UInt8 :=
  putVar t.length ++ (t.flatMap putText ++ (putVar rows.length ++ rows.flatMap (putRow t)))
def fold (h : UInt32) (l : List UInt8) : UInt32 := l.foldl (fun h x => (h ^^^ x.toUInt32) * 16777619) h
/-- The bytes of a file. -/
def encode (t : List String) (rows : List Row) : List UInt8 :=
  let p := body t rows
  [77, 84, 70, version] ++ (le4 (p.length + 12) ++ (le4 (fold 2166136261 p).toNat ++ p))

def Side.names : Side → List String | .any => [] | .name s => [s] | .group s => [s]
def Row.names : Row → List String
  | .link u r x y f _ => [u, r, x, y, f]
  | .hole u r x y w => [u, r, w] ++ x.names ++ y.names
  | .read u r w => [u, r, w]
  | .name u r n f o _ s => [u, r, n] ++ f.toList ++ o.toList ++ (match s with | some (a, _, _, c) => [a, c] | none => [])
  | .group n o u f ns w _ _ => n :: (o.toList ++ u ++ f.getD [] ++ ns.getD [] ++ w.getD [])
  | .apart w ns => w :: ns
  | .call j => [j]
  | .lostCall x w => [x, w]

end Fmt
