module

public section

/-!
# The words that a made-up project may use next to made-up names

Each is public: a language, a well-known package, a common tool, or `mitos` itself. A word that a case needs and that is missing
here can be added, if anybody can see it in public. `Words.lean` says what a word is.
-/

namespace Cli.Trial

def publicWords : List String := (" ".intercalate [
  -- Go
  "break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch",
  "type var any append bool byte cap clear close comparable complex copy delete error false float64 int int64 iota len make max min new nil panic",
  "print println real recover rune string true uint main init module require replace vendor internal sum mod test vet work golang google org",
  "fmt Print Printf Println Sprint Sprintf Errorf Stringer errors Is As Unwrap context Context Background sort Sort Less Len Swap sync Mutex Lock",
  "Unlock Once Do io Reader Writer Read Write http Handle HandleFunc HandlerFunc ServeHTTP ListenAndServe ResponseWriter Request net reflect Value Call",
  "grpc protobuf ServiceDesc ServiceName HandlerType Methods MethodDesc MethodName Handler Streams StreamDesc StreamName ServiceRegistrar",
  "RegisterService ServiceInfo GetServiceInfo Server NewServer Invoke NewStream ClientConn ClientConnInterface ClientStream CallOption",
  "UnaryServerInterceptor Desc",
  -- TypeScript
  "abstract as async await class export extends from function get implements let never null number of private public readonly set static super this throw",
  "typeof undefined unknown void while ts js mjs tsx json tsconfig node_modules node npx tsc strict compilerOptions target files include name version",
  "dependencies console log Error es2022 ES2022 NodeNext noEmit types",
  -- Lean
  "theorem lemma def abbrev example instance structure inductive where by simp rfl decide exact intro have show fun match with do end namespace open",
  "section variable universe macro elab syntax notation attribute deriving guard check eval axiom sorry term command tactic mut then at in",
  "Nat String List Array Bool Prop Type Unit IO Option some none toString Repr BEq True False And Or Eq Lean Elab Meta Term Command Tactic Expr",
  "elabTerm mkNatLit pure lean lean4 rc1 rc2 rc3 lake lakefile toml leanprover toolchain olean lean_lib lean_exe LEAN_PATH defaultTargets testDriver",
  "lintDriver roots root globs srcDir path wfail manifest",
  -- The shell, Git and CI
  "bash sh bin usr env echo exit timeout cat cp mv rm mkdir touch chmod printf sed grep ls git add commit ignore gitignore submodule status rev parse HEAD",
  "origin branch checkout stash worktree python3 py os system wait done lock github workflows yml ci on push pull_request jobs steps run runs ubuntu",
  "latest uses actions build lint tests script scripts",
  -- mitos
  "mitos ask checks says lacks truth shows back direct directly all before base stop doctor setup rules COMPLETE OPEN YES NO PASSED FAILED DONE NOTHING Nothing",
  "nothing it holds BROKEN passed failed not known can be more there reaches leads code publishes handles topic wire follow link rel to at extensions reads",
  "builds when skip pr draft dir complete extra rule never must use and or tools read"]).splitOn " "

end Cli.Trial
