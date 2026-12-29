module

public import Cli.Repo

public section

/-!
# One word of a command, as it is written
-/

namespace Cli

def unquote (s : String) : String :=
  if s.length > 1 && (s.startsWith "\"" && s.endsWith "\"" || s.startsWith "'" && s.endsWith "'") then ((s.drop 1).dropEnd 1).copy else s

/-- A folder as CI names it. `github.workspace` is the root. -/
def folder (at_ d : String) : String :=
  let names := ["${{ github.workspace }}", "${{github.workspace}}", "$GITHUB_WORKSPACE", "${GITHUB_WORKSPACE}"]
  match names.findSome? fun n => (unquote d).dropPrefix? n with
  | some rest => clean rest.copy
  | none => join at_ (unquote d)

def assigned (w : String) : Bool := match w.splitOn "=" with
  | v :: _ :: _ => v != "" && v.all fun (c : Char) => c.isAlphanum || c == '_'
  | _ => false

/-- What can stand before a command. -/
def before (w : String) : Bool :=
  assigned w || w.all Char.isDigit || ["if", "then", "elif", "else", "while", "until", "do", "!", "{", "time", "exec", "command", "nohup", "sudo", "env", "timeout"].contains w

/-- Whether a text has a value that only CI knows. `$( )` can run here too. -/
def ciOnly (text : String) : Bool :=
  ((text.splitOn "$").drop 1).any fun t =>
    !t.startsWith "(" && !["PWD", "HOME", "PATH"].contains (t.takeWhile fun (c : Char) => c.isAlphanum || c == '_').copy

end Cli
