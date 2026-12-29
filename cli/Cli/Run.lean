module

public import Cli.Run.Watch

/-!
# Running checks, with a short result

Another process runs the checks, one at a time, and this one only watches it. So nothing is lost when the caller is cut
off, and the next call goes on watching the same run.

- `Run.Job`: what is known of a run, on disk
- `Run.Worker`: the process that runs the checks
- `Run.Errors`: the first errors of a log
- `Run.Watch`: the short result
-/
