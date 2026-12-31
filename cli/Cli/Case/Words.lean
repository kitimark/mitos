module

public import Cli.Case.Text

public section

/-!
# What a made-up case may say

Somebody who found a wrong answer in private code shares a made-up case and not the code. This check is against accidents: a name, a path or
a key that came along. It does not look for secrets, since nobody has a list of them. It has a list of what is allowed.

**A word is made up** if it is one letter, or one letter and one digit. Any other word has to be public: a word of a language, of a common tool or of
`mitos`. `accepted` in `Cli/Proofs/CaseWords.lean` says that no other word gets through, in a path, a string or a comment either.

It is no protection from somebody who wants to hide a message: the order of public words can carry one. So a person reads the text before it is sent.
-/

namespace Cli.Case

def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The runs of letters, digits and `_`, with an empty one between two other signs. -/
def words : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if wordChar c then match words cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]
    else [] :: words cs

def madeUp : List Char → Bool
  | [c] => c.isAlpha || c == '_'
  | [c, d] => c.isAlpha && d.isDigit
  | _ => false

/-- A longer number can be a key, a phone number or an amount. -/
def number (w : List Char) : Bool := w.length ≤ 2 && w.all (·.isDigit)

/-- To add one, ask if it could be a name in somebody's project that says whose it is. -/
def publicWords : Std.HashSet String := .ofList <| "
Go: break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch type var
any append bool byte cap clear close comparable complex copy delete error false float64 int int64 iota len make max min new nil panic print println real
recover rune string true uint main init module require replace golang google org grpc protobuf vendor internal tools sum mod test vet work use
ServiceDesc ServiceName HandlerType Methods MethodDesc MethodName Handler Streams StreamDesc StreamName ServiceRegistrar RegisterService ServiceInfo
GetServiceInfo Server NewServer Invoke NewStream ClientConn ClientConnInterface ClientStream CallOption UnaryServerInterceptor Desc
TypeScript: abstract as async await class export extends from function get implements let never null number of private public readonly set static super this
throw typeof undefined unknown void while ts js mjs tsx json tsconfig node_modules node npx tsc strict compilerOptions target files include name version
dependencies console log Error es2022 ES2022 NodeNext noEmit types
Lean: theorem lemma def abbrev example instance structure inductive where by simp rfl decide exact intro have show fun match with do end namespace open
section variable universe macro elab syntax notation attribute deriving guard check eval axiom sorry term command tactic mut then at in Nat String List
Array Bool Prop Type Unit IO Option some none toString Repr BEq True False And Or Eq Lean Elab Meta Term Command Tactic Expr elabTerm mkNatLit pure lean
lean4 lake lakefile toml leanprover toolchain olean lean_lib lean_exe LEAN_PATH defaultTargets testDriver lintDriver roots root globs srcDir path wfail manifest
Shell: bash sh bin usr env echo exit timeout cat cp mv rm mkdir touch chmod printf sed grep ls git add commit ignore gitignore submodule status rev
parse HEAD origin branch checkout stash worktree python3 py os system read lock done wait or and not
CI: github workflows yml ci on push pull_request jobs steps run runs ubuntu latest uses actions build lint checks tests script scripts
mitos: mitos ask says lacks truth shows back direct directly all before base stop doctor setup rules COMPLETE OPEN YES NO missing none unless wrong written fits wide signature basis next PASSED FAILED DONE NOTHING
Nothing it holds BROKEN passed failed known code publishes handles topic wire follow link rel to extensions reads builds when skip pr draft dir
complete extra rule must leads reaches nothing there can be more".toList |> words |>.map String.ofList

/-- `extra` has the public names that this case needs, such as those of the standard packages of Go that it imports. -/
def allowed (extra : String → Bool) (w : List Char) : Bool :=
  madeUp w || number w || publicWords.contains (String.ofList w) || extra (String.ofList w)

/-- What a keyboard has. A letter from another alphabet can look the same as one of these. -/
def plain (c : Char) : Bool := 32 ≤ c.toNat && c.toNat < 127 || c == '\t'

/-- A text that somebody else wrote, for a terminal: no sign in it can move the cursor or hide a line. -/
def shown (s : String) : String := s.map fun c => if plain c || 160 ≤ c.toNat then c else '?'

/-- A place in a case. Line 0 is the path. -/
structure Place where
  path : String
  line : Nat
  deriving BEq, Repr

inductive Refusal where
  | size
  | path (path : String)
  | sign (at_ : Place)
  | word (at_ : Place) (word : String)
  deriving BEq, Repr

/-- What one line has that it must not have. -/
def refusedIn (extra : String → Bool) (at_ : Place) (line : String) : List Refusal :=
  (if line.toList.all plain then [] else [.sign at_]) ++
  ((words line.toList).filter fun w => !w.isEmpty && !allowed extra w).map fun w => .word at_ (String.ofList w)

/-- A case is written to a new folder and run there, so a path must not lead out of it, or into what Git keeps. -/
def pathFits (path : String) : Bool := (path.splitOn "/").all fun p => !["", ".", "..", ".git"].contains p.toLower

/-- Small enough that a person reads all of it. -/
def sizeFits (fs : List File) : Bool :=
  fs.length ≤ 12 && (fs.map fun f => f.lines.length + 1).sum ≤ 120 && fs.all fun f => (f.path :: f.lines).all (·.length ≤ 160)

/-- Why a case must not be shared or run. -/
def refused (extra : String → Bool) (fs : List File) : List Refusal :=
  (if sizeFits fs then [] else [.size]) ++
  (fs.filter fun f => !pathFits f.path).map (.path ·.path) ++
  fs.flatMap fun f => (f.path :: f.lines).zipIdx.flatMap fun (l, i) => refusedIn extra ⟨f.path, i⟩ l

def Refusal.text : Refusal → String
  | .size => "it has more than 12 files, 120 lines or 160 letters in a line"
  | .path p => s!"{shown p} is not a path below the folder"
  | .sign ⟨p, i⟩ => s!"{shown p}:{i} has a sign that is not on a plain keyboard"
  | .word ⟨p, i⟩ w => s!"{if i == 0 then s!"the path {shown p}" else s!"{shown p}:{i}"} has the word {w}"

end Cli.Case
