# Design red flags

Screen every candidate before synthesis. A red flag is a reason to revise or reject the shape.

## Shallow module

A shallow module exposes a large interface while hiding little complexity. Judge depth by the capability and policy hidden behind the public surface relative to the size of that surface. Prefer a simple interface backed by substantial behavior.

Do not confuse a deep module with a deep call chain. A deep call chain scatters understanding across layers. A deep module concentrates capability behind one interface.

Look for these signs:

- Callers coordinate several methods to complete one operation.
- Public options expose internal stages or implementation choices.
- Learning the interface does not save the caller from learning the implementation.

## Information leakage

Information leakage makes multiple modules depend on the same internal decision. A representation, policy, or protocol detail appears in more than one place, so changing it requires coordinated edits.

Public re-exports of transport or wire types are leakage. Parse external data into domain types behind the interface. Keep storage schemas, framework objects, and protocol details private.

## Temporal decomposition

Temporal decomposition organizes modules by execution order instead of the knowledge they own. Separate load, validate, transform, and save stages often repeat one representation and its invariants across several boundaries.

Group code around domain knowledge and ownership. Methods that run at different times can still belong to one module when they protect the same decisions.

Splitting a topic into separate definitions, proofs and fixtures files is the same mistake, per the **split-by-topic** principle skill.

## One file, several topics

One file owns several topics, and section banners are the sign.

Split it per the **split-by-topic** principle skill.

## Pass-through method

A pass-through method forwards the same arguments to another method with the same shape. It adds a layer without hiding complexity.

Remove it or move responsibility to the module that can complete the operation. Keep a forwarding boundary only when it adds policy, adaptation, or a distinct abstraction.

## Split ownership

More than one module writes the same state or keeps its own copy of it. An agent that edits one writer can't see the others, so their rules diverge.

Give each piece of state one owner. Other modules read it or ask the owner to change it.

## Two ways to do one task

The design supports more than one way to do the same task. An agent copies whichever way it finds first, so every way keeps gaining callers.

Keep one way. Move callers off the others and delete them in the same change.

## Importable internals

A caller can import a module's internals. An agent takes the shortest path that compiles, so it imports them directly and they become part of the interface.

Make internals unreachable from outside the module, so an import from outside fails the build.

## Hand-synced list

Two or more places list the same items, and adding an item means editing every list. An agent that sees one list updates only that one.

Keep one list and derive the others from it. If a list can't be derived, make the build fail when the lists disagree.

## Hand-written library duplicate

The design defines or proves something that a pinned library (`Init`, `Std`, Mathlib, Batteries, or the seam's L4YAML) already has, in a layer that may import it. An agent copies the nearest local lemma, so the duplicate grows its own callers and never moves to the library.

Use the library's name and import the narrowest module that declares it. Keep an own definition only when the library's does not reduce under `decide +kernel` where a fixture needs it, or the layer may not import the library, and then state its meaning against the library's with a bridge theorem in a file that may import it. Record either case in the task file's `library:` field. When the design touches an existing duplicate, its refactor is an earlier row.

## Meaning only in prose

A rule lives only in a comment, a name or a position. A builder copies the comment into code or drops it, and a caller never sees the rule.

Look for these signs:

- An `Option` whose `none` means something.
- A positional tuple.
- A `Bool` explained by a comment.
- A rule with no statement or fixture.

Give the meaning a type, such as a named constructor or a structure with named fields, and pin each rule with a named statement or a fixture.
