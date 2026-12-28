---
name: mitos-checks
description: "Lists every build and test that a change to a Lean project can break, also in other packages and in checks that only the nightly runs. Use before you edit a Lean file that others import, before you say that a Lean change is done, and for 'what does this file affect'."
---

# Which checks can my change break?

```bash
mitos checks                    # all that changed since the main branch
mitos checks path/to/File.lean  # one file, also before you edit it
mitos run 'lake test'           # run a check, and remember that it passed on these files
```

1. Run what is under `NO PULL REQUEST RUNS THESE`, or tell the user that you did not. CI does not catch a break there.
2. Open the files after `look first at`. A break most likely shows there.
3. Run narrow checks before wide ones. If nearly every check is listed, leave the wide ones to CI.
4. Never report an `OPEN` answer as complete. Say what it does not know. If that is about `mitos.toml`, read [mitos-setup](../mitos-setup/SKILL.md).
5. Tell the user about each file under `NO CHECK BUILDS OR READS`.

It does not see what a Python script runs, or which files a script finds by a pattern such as `cases/*`.

If `mitos` says that it has no command `checks`, that is a program of the project with the same name. Call the installed one by its path.

**Reply:** the checks that passed, those that you did not run, and what stayed open.
