---
name: mitos-next
description: "Finds which builds and tests a change to a Lean project can break, including separate Lake packages and nightly-only checks. Use before saying that a Lean change is done, before pushing it, and when asked what a file affects or which checks to run."
---

# What do I have to check?

`lake build` builds one package. A change can break another package, a test driver or a case that only the nightly compiles. Ask before you call a change done:

```bash
mitos-next checks                    # everything that changed since the main branch
mitos-next checks path/to/File.lean  # what this file can affect, before you edit it
mitos-next run 'lake --dir eval/score build'   # run a check and remember that it passed
```

## Read the answer

1. **The first line is the verdict.** `COMPLETE` means that no check is missing, if the tools that it names are right. `OPEN` lists what is not known. Do not report an open answer as complete.
2. **`NO PULL REQUEST RUNS THESE`** comes first because CI will not catch such a break before the merge. Run them, or tell the user that you did not.
3. **`look first at`** names the affected files that a check compiles, those of its own package first. A break most likely shows there.
4. **`[to run]`** has not passed on these exact files. `[passed]` has, through `mitos-next run`. Any edit makes a pass old.
5. **`NO CHECK BUILDS OR READS`** lists changed files, and files that import them, that nothing would catch. Tell the user, or add the file to a check in `mitos.toml`.

Run the narrow checks first. If nearly every check is listed, build the changed package first, then leave the wide ones to CI.

## What it does not know

- A CI script that is neither `lake` nor a program built by it, if `mitos.toml` does not list it. When a check matters, look at the nightly workflow too.
- A file that only names a path in text, such as a script or a document. Use `rg` for those.
- Whether the break is real. It says what can be affected. The build says what is.

## Set up a project

```bash
mitos-next setup    # drafts mitos.toml from CI and installs this skill
mitos-next doctor   # says what is not read, and which Lean files no check builds
```

The draft lists each `lake` command of CI. Answers stay `OPEN` until you have read it and deleted `draft = true`. Improve it with what no tool can see:

- `when` and `pr`: say when CI runs it, and set `pr = false` if no pull request does.
- `builds`: Lean files that a test compiles by itself, such as `tests/cases/**`.
- `reads`: scripts and test data that a check reads.
- `skip`: files that need no check, such as `docs/`.

Run `mitos-next doctor` until it lists nothing that surprises you.
