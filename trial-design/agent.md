# A trial of mitos on this project

It compares `mitos` with the tools that you already have, on three functions of this project. It works on copies in `<trial>`, and nothing in the
project itself changes. **Nothing leaves this computer, apart from what you as an agent always send to your own provider.** Do not give the code
to another provider, post nothing, and open no issue. Only the user shares something, after reading it.

<questions>

1. **Tell the user** the three functions. If they are about to change another function, start again with `<tool> start <Type.Method>`.
2. **Two answers that do not know each other.** Give each brief to a fresh context, one after the other, with the same model: a subagent, or a new
   session that the user opens, or your own command for one prompt. The whole prompt is "Follow <trial>/text/BRIEF.md", and then
   "Follow <trial>/mitos/BRIEF.md". Do not answer yourself, since you would know both.
3. **Compare:** `<tool> compare <trial>`.
4. **Decide each difference** in `<trial>/judge/code`, without asking either side. Add a parameter to the function and build. The compiler names a
   caller, or it does not. For a use as a value, or behind a package that does not build any more, repair and build again. If a language server is
   installed, ask it for all references too: that also finds what both missed. "Reading" is the weakest proof. Write it to `<trial>/judge/notes.md`.
5. **If mitos was wrong, make a small case** in `<trial>/case`: a new project that gives the same wrong answer. Do not cut down the real code. Think
   what kind of code misled it, and write that from nothing. **Every name is one letter, or one letter and one digit** (`f`, `T1`, `a/b.go`),
   strings and paths too. No comments, at most 120 lines. Say in the file `case` what to ask and what is true:

       ask: mitos uses f --use grpc
       says: COMPLETE
       lacks: main.g
       truth: go run .
       shows: main.g

   `says` is what is printed and wrong, `lacks` what is left out. Lines can repeat, and `do: <command>` runs something before the question. The check
   makes the Git repository itself. The best truth is a run: let `f` panic, and the stack shows who called it. `<tool> check <trial>/case` says whether it is ready. After 15
   minutes without a case, stop, and choose `case: no`.
6. **Fill the form:** `<tool> form <trial>` writes it, and the same command again checks it. Ask the user for `keep-using-it`.
   `about-the-same` is a difference below 15%. `finding` is about anything that mitos got wrong, also outside of the three questions: a user listed that
   is none is `a-use-is-not-one`, and `input-ignored-silently` is for a file or a setting that it did not read and did not mention.
7. **Show the user** all of `<trial>/result.txt`, word by word, and the wrong answers in one sentence each. Say that they can share this text, or not.
   Then offer `<tool> remove <trial>`, which deletes everything.
