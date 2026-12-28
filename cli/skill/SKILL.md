---
name: mitos
description: "Finds which builds and tests a change to a Lean project can break, including separate Lake packages and nightly-only checks. Also follows how services reach each other, such as gRPC between Go modules. Use before saying that a Lean change is done, before pushing it, and when asked what a file affects, which checks to run, who calls an operation what a function reaches, or what uses a Lean definition or theorem."
---

# What do I have to check?

`lake build` builds one package. A change can break another package, a test driver or a case that only the nightly compiles. Ask before you call a change done:

```bash
mitos checks                    # everything that changed since the main branch
mitos checks path/to/File.lean  # what this file can affect, before you edit it
mitos run 'lake --dir eval/score build'   # run a check and remember that it passed
```

`mitos` is a program on your `PATH`. If a build of the project has a program with the same name, that is another one.

## Read the answer

1. **The first line is the verdict.** `COMPLETE` means that no check is missing, if the tools that it names are right. `OPEN` lists what is not known. Do not report an open answer as complete.
2. **`NO PULL REQUEST RUNS THESE`** comes first because CI will not catch such a break before the merge. Run them, or tell the user that you did not.
3. **`look first at`** names files that use what changed, or may use it. A break most likely shows there. This needs a build. Without one, the answer says so and names all files that import a change. `Run them last` lists checks where no use was found. They can still break.
4. **`[to run]`** has not passed on these exact files. `[passed]` has, through `mitos run`. Any edit makes a pass old.
5. **`NO CHECK BUILDS OR READS`** lists changed files, and files that import them, that nothing would catch. Tell the user, or add the file to a check in `mitos.toml`.

Run the narrow checks first. If nearly every check is listed, build the changed package first, then leave the wide ones to CI.

## What it does not know

- What a script does with a folder or a pattern, such as `cases/*`. Shell scripts that CI runs are followed, and a whole path in them counts. Documents that name a file are listed apart.
- What a Python script runs. When a check matters, look at the nightly workflow too.
- Whether the break is real. It says what can be affected. The build says what is.

## Who reaches what

```bash
mitos ask Server.Get                    # what it reaches. The end of a name is enough
mitos ask PaymentService/Charge --back  # what reaches it
mitos rules                             # the project's own rules
```

In a Lean project, `mitos ask Name --back --use lean` lists what rests on a declaration, also through tactics. Build first: a file
that is not built, or that changed since, opens the answer. Use it before you change or remove a lemma.

Add `--use grpc` if `mitos.toml` does not have `use`. A line under another one is the next step. `=>` is what comes after an
operation, and `DEAD END` an operation that nothing serves here. `Further away` counts what is not shown by the first step to it. Ask about that step, or add `--all`. Prefer this to a text search: it knows two functions with one name apart, and it crosses services.

## Set up a project

```bash
mitos setup    # drafts mitos.toml from CI and installs this skill
mitos doctor   # says what is not read, and which Lean files no check builds
```

The draft lists each `lake` command and each script of CI. Answers stay `OPEN` until you have read it and deleted `draft = true`. Improve it with what no tool can see:

- `when` and `pr`: say when CI runs it, and set `pr = false` if no pull request does.
- `builds`: Lean files that a test compiles by itself, such as `tests/cases/**`.
- `reads`: test data and other files that a check reads. A script in `run`, and each file that it names, is known.
- `ignore`: commands and scripts of CI that check nothing. A command whose name is in a variable stays open until it is listed here.
- `skip`: files that need no check, such as `docs/`.

Run `mitos doctor` until it lists nothing that surprises you.
