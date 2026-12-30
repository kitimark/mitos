module

public import Cli.Repo

public section

/-!
# The text of a file that no reader has read

Such a file is only searched for a word. A word in a comment is no use, and a file that is not UTF-8 is a file all the same.
-/

namespace Cli

/-- What stands for a byte that is not UTF-8. It is no letter, so it ends a word. -/
def strange : Char := '\uFFFD'

def decoded (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD (String.ofList (bytes.toList.map fun b => if b < 128 then Char.ofNat b.toNat else strange))

#guard decoded ⟨#[0x63, 0xe9, 0x20, 0x46]⟩ == "c\uFFFD F" && decoded "é F".toUTF8 == "é F"

/-- `none` if nobody can read it. -/
def textOf (path : System.FilePath) : IO (Option String) := try some <$> decoded <$> IO.FS.readBinFile path catch _ => pure none

/-- The line above `package` that says when Go builds this file, such as `integration && !windows`. -/
def buildTag (file text : String) : Option String :=
  if !file.endsWith ".go" then none else
    ((text.splitOn "\n").takeWhile (!·.startsWith "package ")).findSome? fun l => (l.dropPrefix? "//go:build ").map (·.trimAscii.copy)

#guard buildTag "a.go" "// A\n\n//go:build e2e\r\n\npackage a" == some "e2e" && buildTag "a.go" "package a\n//go:build e2e" == none && buildTag "a.ts" "//go:build e2e" == none

/-- What a character of a Go file is a part of. -/
inductive Inside where
  | code | line | block
  | text (ending : Char)
  | raw

/-- The text with a space for each character of a comment `/* … */`. A line `// …` stays, since `//go:linkname` is one. -/
def uncomment : Inside → List Char → List Char
  | _, [] => []
  | .code, '/' :: '*' :: cs => ' ' :: ' ' :: uncomment .block cs
  | .code, '/' :: '/' :: cs => '/' :: '/' :: uncomment .line cs
  | .code, c :: cs => c :: uncomment (if c == '"' || c == '\'' then .text c else if c == '`' then .raw else .code) cs
  | .line, c :: cs => c :: uncomment (if c == '\n' then .code else .line) cs
  | .block, '*' :: '/' :: cs => ' ' :: ' ' :: uncomment .code cs
  | .block, c :: cs => (if c == '\n' then c else ' ') :: uncomment .block cs
  | .text e, '\\' :: c :: cs => '\\' :: c :: uncomment (if c == '\n' then .code else .text e) cs
  | .text e, c :: cs => c :: uncomment (if c == e || c == '\n' then .code else .text e) cs
  | .raw, c :: cs => c :: uncomment (if c == '`' then .code else .raw) cs

/-- The same in a loop, since a generated file can have millions of characters. -/
def uncommentLoop (out : Array Char) : Inside → List Char → List Char
  | _, [] => out.toList
  | .code, '/' :: '*' :: cs => uncommentLoop ((out.push ' ').push ' ') .block cs
  | .code, '/' :: '/' :: cs => uncommentLoop ((out.push '/').push '/') .line cs
  | .code, c :: cs => uncommentLoop (out.push c) (if c == '"' || c == '\'' then .text c else if c == '`' then .raw else .code) cs
  | .line, c :: cs => uncommentLoop (out.push c) (if c == '\n' then .code else .line) cs
  | .block, '*' :: '/' :: cs => uncommentLoop ((out.push ' ').push ' ') .code cs
  | .block, c :: cs => uncommentLoop (out.push (if c == '\n' then c else ' ')) .block cs
  | .text e, '\\' :: c :: cs => uncommentLoop ((out.push '\\').push c) (if c == '\n' then .code else .text e) cs
  | .text e, c :: cs => uncommentLoop (out.push c) (if c == e || c == '\n' then .code else .text e) cs
  | .raw, c :: cs => uncommentLoop (out.push c) (if c == '`' then .code else .raw) cs

theorem uncommentLoop_eq (out : Array Char) (i : Inside) (cs : List Char) : uncommentLoop out i cs = out.toList ++ uncomment i cs := by
  fun_induction uncommentLoop out i cs <;> simp_all [uncomment]

def uncommentFast (i : Inside) (cs : List Char) : List Char := uncommentLoop #[] i cs

@[csimp] theorem uncomment_fast : @uncomment = @uncommentFast := by
  funext i cs; simp [uncommentFast, uncommentLoop_eq]

/-- **A line keeps its place**: the text is as long as before, and each character is the one from before, or a space for one that ends no line. -/
theorem uncomment_places (i : Inside) (cs : List Char) :
    (uncomment i cs).length = cs.length ∧ ∀ p ∈ cs.zip (uncomment i cs), p.2 = p.1 ∨ p.2 = ' ' ∧ p.1 ≠ '\n' := by
  fun_induction uncomment i cs <;> simp_all <;> grind

/-- **Only a comment goes.** Text without `/*` stays as it is. This does not say that each `/*` that is taken for a comment is one: a test asks
the scanner of Go for that. -/
theorem uncomment_same (i : Inside) (cs : List Char) (hi : i ≠ .block) (h : ¬ ['/', '*'] <:+: cs) : uncomment i cs = cs := by
  have tail {c : Char} {cs : List Char} (h : ¬ ['/', '*'] <:+: c :: cs) : ¬ ['/', '*'] <:+: cs := fun hs => h (hs.trans (List.suffix_cons c cs).isInfix)
  fun_induction uncomment i cs with
  | case1 => rfl
  | case2 cs => exact absurd (List.prefix_append ['/', '*'] cs).isInfix h
  | case3 cs ih => rw [ih nofun (tail (tail h))]
  | case6 | case7 => exact absurd rfl hi
  | case8 e c cs ih => rw [ih (by split <;> nofun) (tail (tail h))]
  | _ => rename_i ih; rw [ih (by repeat (first | split | nofun)) (tail h)]

/-- What of a file can be a use. In TypeScript a `/*` can be in a pattern, so only a file of Go loses its comments. The comment above
`import "C"` is code in C. -/
def codeText (file text : String) : String :=
  if file.endsWith ".go" && (text.splitOn "/*").length > 1 && (text.splitOn "\"C\"").length == 1 then String.ofList (uncomment .code text.toList) else text

#guard codeText "a.go" "a /* F\nF */ b" == "a     \n     b"
#guard ["\"/*\" F", "`\"/*` F", "'\"' /", "// /*\nF", "'\\'' /* x", "\"\\\"/*\" F"].map (codeText "a.go") == ["\"/*\" F", "`\"/*` F", "'\"' /", "// /*\nF", "'\\''     ", "\"\\\"/*\" F"]
#guard codeText "a.go" "/* F() */\nimport \"C\"" == "/* F() */\nimport \"C\"" && codeText "a.ts" "/[/*]/; F()" == "/[/*]/; F()"

end Cli
