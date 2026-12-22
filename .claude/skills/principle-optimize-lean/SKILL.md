---
name: principle-optimize-lean
description: "Apply when a Lean build, proof, executable or CI job is slow, or when considering @[csimp], caching or parallelism. Profile the critical path, test one change at a time and preserve verification coverage."
disable-model-invocation: true
---

# Optimize Lean

Start with the command the user waits for. Name the result that must stay identical and
the improvement that would justify the change.

- **Find the wait.** Trace one slow run. Is time going into elaboration, compiled code,
  child processes or an idle worker? Name the expensive operation, its count and its
  share of elapsed time. Take the profiler off for timings.
- **Remove repetition first.** Look for an unused result, a repeated scan, a redundant
  build or a retry. Count how often it happens before and after. Keep every required check.
- **Match the fix to the cost.** Try a proved `@[csimp]` replacement for a hot pure
  function. For repeated launches, test batching or reuse. For a long last job, inspect
  the schedule. Predict which counter should move before writing the patch.
- **Isolate the change.** Run a small experiment against the same input. If the counter
  stays flat, check that the changed code ran. If the counter moves but the full run
  stays flat, profile again before adding complexity.
- **Try to break the speedup.** Force a cache miss, a duplicate key or a rejected input.
  Compare the full workload and its evidence. Reject any gain that loses a check, changes
  an outcome or shifts the cost outside the timer.

Use the [Lean profiling guide](references/profile.md) for commands and the
[benchmark checklist](../../../.agents/skills/benchmark-checklist/SKILL.md) for the decision.

**The test** — What work disappeared? Which evidence stayed identical? Did the user's
command get faster by more than the usual variation?
