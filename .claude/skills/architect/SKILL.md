---
name: architect
description: "Sketch types, signatures, and module structure before code, then stay in the loop while implementation fills in. Use for /architect, 'architect this', 'design this', 'split a large file or module' (the module map in Outputs), or non-trivial work where jumping to code would lock in the wrong shape."
disable-model-invocation: true
---

# Architect

Sketch types, function signatures, class shapes, and module boundaries with `not implemented` bodies and pseudocode. Synthesize across multiple model perspectives, then fill in code against the chosen sketch.

## Start

A plan row that already carries an accepted build-depth design skips this skill unless a check against `main` finds drift, per the **poteto-mode** Feature playbook, steps 1–2.

Open a todolist with one entry per phase before starting.

1. Ground
2. Sketch
3. Agree
4. Implement
5. Scrap

## Phase A: Ground the problem

Build a real mental model of every system the new code touches. Run the **how** skill over the relevant subsystems. Naming a file isn't grounding. Produce the architectural explanation `how` prescribes. If the design redefines ownership or layering, also run the **why** skill on the existing shape so the rationale becomes a constraint, not a guess.

Skip Phase A only when the work is genuinely greenfield with no surrounding system to integrate.

## Phase B: Sketch

Run the **arena** skill with the design-sketch task and the Phase A grounding artifacts. Pass `references/runner-prompt.md` as each runner's prompt.

Take the runners from the **arena** skill's Phase A, one on `opus` and one on `sonnet`.

Design it twice. Require at least two structurally distinct candidates before synthesis, even when the first looks sufficient. This is the **exhaust-the-design-space** principle skill made concrete. Whole-shape alternatives, not point fixes inside one shape.

Screen every candidate against [`references/design-red-flags.md`](references/design-red-flags.md) before synthesis. Assume the next contributor is an agent that sees only the files it opened, copies the nearest example, and takes the shortest path that compiles. Prefer the design where a change that looks right from one file is right for the whole repo.

Compare viable candidates on interface depth. Prefer the design that hides more complexity behind a smaller, simpler public surface. A rich interface can keep call chains short by concentrating capability instead of scattering it across layers.

Arena returns one synthesized design package. Its synthesis decision fills the rationale's "Synthesis decision" section.

## Phase C: Agree (opt-in)

Default: proceed directly to implementation with the synthesized design. No human checkpoint.

Opt in to a checkpoint when the invoker explicitly asks: "/architect with checkpoint," "stop and show me before implementing," or similar. Then surface the synthesized design and pause for sign-off.

The synthesis can ship as its own commit either way, as the "scaffold first" mode of the **foundational-thinking** principle skill. Planned and scoped breakage during fill-in is fine, per the **outcome-oriented-execution** principle skill. For adversarial pressure on the design before implementing, run the **interrogate** skill on the synthesized sketch.

If the human pushes back on the shape (in a checkpoint or after the fact), treat that as Phase A evidence. Re-ground and re-run Phase B before writing more code.

## Phase D: Implement against the sketch

Replace `not implemented` bodies with code, pseudocode with logic. The synthesized sketch is the contract. Deviations from it are signal to surface, not friction to absorb silently. If a function needs a parameter the sketch didn't anticipate, ask whether the sketch was wrong, the requirement was missed, or the implementation is overreaching.

## Phase E: Scrap when the architecture is wrong

If implementation keeps producing friction the sketch can't absorb, throw the sketch out. Don't bolt fixes onto a wrong design, per the **redesign-from-first-principles** and **fix-root-causes** principle skills.

The signal is a *pattern*, not single instances. Tells:

- The same shape of workaround appearing repeatedly across unrelated code.
- Multiple unrelated edge cases that all need special-case branches.
- Types that need escape hatches (`any`, casts, optional fields always set in practice) to compile.
- The "we need a lock" reflex when the sketch said the state wasn't shared.
- Callers having to know the abstraction's internal rules to use it.
- Two or more independent Phase D deviations of the same shape across the implementation.

Use judgment. A few edge cases don't condemn an architecture. Some problems are legitimately complex. Complexity in the data is not complexity in the design.

When you scrap:

1. Re-run the **how** skill over what's been built.
2. Redesign as if the new constraints had been day-one assumptions, per redesign-from-first-principles.
3. Subtract before adding, per the **subtract-before-you-add** principle skill. The new sketch should be smaller than the old one before it grows.
4. Return to Phase B and re-run arena.

## Build depth

A plan row's design reaches build depth at plan time, or at its upgrade from a contract once the row it waits on merges (the **kitimark-mode** skill, `kitimark-mode/references/root.md`, Plan-time designs). Build depth is a sketch that type-checks plus named fixtures. At build depth, and again at each upgrade, also pin the threat model of the row's PR:

1. List each function that the threat model puts in scope.
2. Give each one a characterization: a plain theorem or a named statement that states its result on every input, as an `iff` or one equation per constructor. Write it in the sketch, so it type-checks with the rest. A fixture pins one input, not the function. With fixtures alone, each verifier can write one more wrong version that no case reaches, as on #756 (#759). Fixtures stay as the cheap check.
3. Move a function that cannot get such a theorem to the out-of-scope list, with its reason.
4. Say whether compiled code that differs from the kernel definition is in scope. A theorem and a decide fixture read the definition, not the code Lean compiles. Such code comes from `implemented_by`, `extern`, `init`, `builtin_init`, `csimp`, a `partial` or `unsafe` body, and a metaprogram that edits the environment. Name the check that covers it. Each source in this list is refused by the named check, or listed out of scope with its reason. #756's third round refused `implemented_by`, and its next verifier still built wrong versions with `init`.

A review of the design checks first that each in-scope function is characterized, before the build starts. All of this is written before the PR's first review, because a list written or widened after a bypass turns up does not count (the **kitimark-mode** skill, Rounds).

## Outputs

The caller's usage is written first and the type sketch derived from it. One file with new types and signatures for small changes. Module map plus type definitions for larger work. For a plan row, the module map is the Design block's `modules:` field (`tasks/TEMPLATE.md`). The rationale ships alongside, shaped per `references/rationale-template.md`, including the usage sketch and the synthesis decision.

For a plan row, the package lands in the row's task file or issue body, not in a scratchpad file, and later changes amend it there (the **kitimark-mode** skill, `kitimark-mode/references/root.md`, Plan-time designs).

For a plan row, the threat model is the Design block's `threat_model:` field (`tasks/TEMPLATE.md`). It holds each in-scope function with the theorem or statement that characterizes it, and the out-of-scope list with each reason, the compiled-code line included (Build depth). The row's PR body states both lists from it before its first review. A row whose PR states no threat model writes "none" and the reason.

Before a plan row's task file opens as a PR, an agent that did not write the design runs an attack pass on the synthesized design and edits nothing. For each in-scope line of the `threat_model:` field, it names the check that stops the threat and tries one way past that check. For each fixture case, it walks the checks in the order they run and names the first one that stops the case. Its findings go into the design before any PR round is spent. They are inputs, not a verdict. Under the **kitimark-mode** skill, the pass runs on `sonnet` when the agent that synthesized the design runs on `opus`, and on `opus` otherwise, at `xhigh`.

Under the **kitimark-mode** skill, each open question the rationale leaves for the human names the rule that leaves it to the user: a bullet of that skill's What stays with the user section, or another of its rules, such as those its Needs you bullet (`kitimark-mode/references/root.md`) names. A question that no rule leaves to the user becomes a default, and the synthesis decision records it with its reason.
