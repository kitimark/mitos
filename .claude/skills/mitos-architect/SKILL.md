---
name: mitos-architect
description: "Sketch types, signatures and module structure before code: the pstack architect skill with this repository's plan-row rules (build depth, the threat model, the module map and the attack pass). Use for /mitos-architect, 'architect this', 'design this', 'split a large file or module' (the module map in Outputs), or a plan row's design."
disable-model-invocation: true
---

# mitos architect

Read the **mitos-pstack** skill. Then read the pstack **architect** skill, `.claude/skills/pstack/skills/architect/SKILL.md` in Claude Code or `.agents/skills/architect/SKILL.md` elsewhere, and follow it with the changes below.

## Start

A plan row that already carries an accepted build-depth design skips this skill unless a check against `main` finds drift, per the **mitos-poteto-mode** skill's Feature playbook.

## Sketch

- For a plan row, and for any large or contested design, run the **mitos-arena** skill with the design-sketch task, with one runner on Opus and one on Sonnet. Require at least two structurally distinct candidates.
- Each candidate's package holds a type sketch, function signatures, a module map and a rationale. The module map gives each file, the one topic it owns, a rough line budget, and the existing file whose layout it copies, as the Design block's `modules:` field in `tasks/TEMPLATE.md` asks.
- State intent and invariants in the rationale, the types, named statements or fixtures, not in code comments a builder will copy.
- A sketch builds nothing. It compiles nothing and runs no tests or mutants, unless its brief gives it a build budget, such as the type-check a build-depth design needs. Name any evidence that needs a run as a test for the build instead.
- Screen every candidate for these red flags before synthesis:
  - **One file, several topics.** Section banners are the sign. Split it per the **principle-split-by-topic** skill. Splitting one topic into separate definitions, proofs and fixtures files is the same mistake. Flattening a long call chain merges layers of one flow, not topics.
  - **Hand-written library duplicate.** The design defines or proves something that a pinned or vendored library already has. Every Lean file may import every pinned library and use all of it. Use the library's definition or lemma when one exists.
  - **Meaning only in prose.** A rule lives only in a comment, a name or a position, such as an `Option` whose `none` means something, a positional tuple, a `Bool` explained by a comment, or a rule with no statement or fixture. Give the meaning a type, such as a named constructor or a structure with named fields, and pin each rule with a named statement or a fixture.

## Build depth

When a separate design is requested, it reaches build depth at plan time, or at its upgrade from a contract once the row it waits on merges (the **kitimark-mode** skill, `kitimark-mode/references/root.md`, Plan-time designs). Build depth is a sketch that type-checks plus named fixtures. At build depth, and again at each upgrade, also pin the threat model of the row's PR:

1. List each function that the threat model puts in scope.
2. Give each one a characterization: a plain theorem or a named statement that states its result on every input, as an `iff` or one equation per constructor. Write it in the sketch, so it type-checks with the rest. A fixture pins one input, not the function. With fixtures alone, each verifier can write one more wrong version that no case reaches, as on #756 (#759). Fixtures stay as the cheap check.
3. Move a function that cannot get such a theorem to the out-of-scope list, with its reason.
4. Say whether compiled code that differs from the kernel definition is in scope. A theorem and a decide fixture read the definition, not the code Lean compiles. Such code comes from `implemented_by`, `extern`, `init`, `builtin_init`, `csimp`, a `partial` or `unsafe` body, and a metaprogram that edits the environment. Name the check that covers it. Each source in this list is refused by the named check, or listed out of scope with its reason. #756's third round refused `implemented_by`, and its next verifier still built wrong versions with `init`.

A review of the design checks first that each in-scope function is characterized, before the build starts. All of this is written before the PR's first review, because a list written or widened after a bypass turns up does not count (the **kitimark-mode** skill, Rounds).

## Outputs

The caller's usage is written first and the type sketch derived from it. One file with new types and signatures for small changes. Module map plus type definitions for larger work. For a plan row, the module map is the Design block's `modules:` field (`tasks/TEMPLATE.md`). The rationale ships alongside, with the usage sketch and the synthesis decision.

For a plan row, the package lands in the row's task file or issue body, not in a scratchpad file, and later changes amend it there (the **kitimark-mode** skill, `kitimark-mode/references/root.md`, Plan-time designs).

For a plan row, the threat model is the Design block's `threat_model:` field (`tasks/TEMPLATE.md`). It holds each in-scope function with the theorem or statement that characterizes it, and the out-of-scope list with each reason, the compiled-code line included (Build depth). The row's PR body states both lists from it before its first review. A row whose PR states no threat model writes "none" and the reason.

Before a plan row's task file opens as a PR, an agent that did not write the design runs an attack pass on the synthesized design and edits nothing. For each in-scope line of the `threat_model:` field, it names the check that stops the threat and tries one way past that check. For each fixture case, it walks the checks in the order they run and names the first one that stops the case. Its findings go into the design before any PR round is spent. They are inputs, not a verdict. Under the **kitimark-mode** skill, the pass runs on Sonnet when the agent that synthesized the design runs on Opus, and on Opus otherwise, at xhigh.

Under the **kitimark-mode** skill, each open question the rationale leaves for the human names the rule that leaves it to the user: a bullet of that skill's What stays with the user section, or another of its rules, such as those its Needs you bullet (`kitimark-mode/references/root.md`) names. A question that no rule leaves to the user becomes a default, and the synthesis decision records it with its reason.
