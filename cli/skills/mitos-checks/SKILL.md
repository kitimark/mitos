---
name: mitos-checks
description: "Lists every build and test that a change to a Lean project can break, also in other packages and in checks that only the nightly runs. Use before you edit a Lean file that others import, before you say that a Lean change is done, and for 'what does this file affect'."
---

# Which checks can my change break?

```bash
mitos checks                    # all that changed since the main branch
mitos checks path/to/File.lean  # one file, also before you edit it
mitos run                       # run them all, one at a time, with a short result
mitos run 'lake test'           # only this one
mitos run --before 'lake test'  # does it also fail without my change?
```

1. Run what is under `NO PULL REQUEST RUNS THESE`, or say that you did not. CI does not catch a break there.
2. Open the files after `look first at`. A break most likely shows there.
3. Use `mitos run` for them. It shows the first errors and where the whole log is, and skips what passed on these files.
4. On `NOT DONE`, give the same command again. The run goes on meanwhile. Edit nothing until it ends.
5. If nearly all checks are listed, name the narrow ones and leave the wide ones to CI.
6. Never report an `OPEN` answer as complete. Say what it does not know. If that is about `mitos.toml`, read [mitos-setup](../mitos-setup/SKILL.md).
7. Tell the user about each file under `NO CHECK BUILDS OR READS`.

It does not see what a Python script runs, or files that a script finds by a pattern.

If `mitos` has no command `checks`, it is a program of the project with that name. Call the installed one by its path.

**Reply:** which checks passed, which you did not run, and what stayed open.
