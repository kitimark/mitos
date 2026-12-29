# Questions L (Lean code of `cli/`), asked while planning a refactor
"Use" means: appears in the type, value or proof of the user, also through dot notation. Name each user as a declaration with its file.
Ignore the tests in `cli/CliTest` unless a question says otherwise, and ignore `examples/`.

- L1. `Cli.join` (in `cli/Cli/Repo.lean`) moves to a new file. Which declarations use it directly?
- L2. The same for `Cli.lines` (in `cli/Cli/Repo.lean`).
- L3. List every declaration, theorems included, that rests on `Cli.globMatch`, directly or through others.
- L4. Which project declarations does `Cli.wired` use directly (functions, not types or fields)?
- L5. Can (a) `Cli.strictOf`, (b) `Cli.Reply.plan`, (c) `Cli.usesOf` lead to `Cli.sh` (run a process)? For a yes give one shortest way.
- L6. We want to delete the field `skip` of `Mitos.Query`. Which declarations use the field or build a `Query`, so need an edit? Tests count here.
- L7. Which declarations use the unnamed instance `Decidable (Takes q s t l)` in `cli/Mitos/Walk.lean`?
- L8. For each of `alike clean below many defaultBase changed` of `cli/Cli/Repo.lean`: in how many other files is it used directly, and which? Which can become `private`?
- L9. Which code decides the place of the files under `.git/mitos-*` (every such file or folder name, with the declaration that writes it)?
- L10. We change `cli/Cli/Lake.lean`. Which commands of CI have to run, and which other Lean files compile it in?
- L11. Which command compiles `cli/Mitos/Search.lean`? Would a false theorem in it be noticed by CI?
- L12. In `cli/Mitos/Answer.lean`, which theorems rest on `Accounted`, directly or not, in all of `cli/Mitos`?
