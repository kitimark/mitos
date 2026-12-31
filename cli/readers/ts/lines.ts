// What the reader prints: one of these lines each. `../README.md` says what they mean.

export const relations = ["uses", "can-be", "takes", "sends", "serves"] as const;
export type Relation = (typeof relations)[number];

/** `from` does `rel` to `to`, seen at `file:line`. */
export interface Link { unit: string; rel: Relation; from: string; to: string; at: string }

/** This name was read, in this file. */
export interface Name { unit: string; rel: "uses"; name: string; in: string }

/** Where the missing link can lead: to one name, to a group of names, or to everything if neither is there. */
export type End = { to: string } | { among: string } | Record<never, never>;

/** A link can be missing here, and why. */
export type Hole = { unit: string; rel: Relation; from?: string; hole: string } & End;

/** In this unit, each link of this relation is printed or is under a hole. */
export interface Read { unit: string; rel: Relation; reader: string; read: true }

/** A set of names, for holes. A name has to be under one of the folders, and to end with one of the words. `loosely` compares
 * them without case, `_` and `$`. */
export interface Group { group: string; under?: string[]; words?: string[]; names?: string[]; loosely?: true }

/** An argument of a call: a constant text, a function or a variable by its name, or neither. */
export type Argument = { text: string } | { name: string } | Record<never, never>;

/** A call that an extension asked for. */
export interface Call { unit: string; call: true; from: string; to: string; path: string; line: number; args?: Argument[] }

/** No link is missing at the holes with these reasons, unless this sentence is true. With `direct` it is only so in a question about who uses a
 * thing directly: there each use is found that writes the name, and what these holes hide does not. */
export interface Unless { unless: string; holes: string[]; direct?: true }

/** Files that run alone: no program has code of two of them. A link of `rels` never leaves a program. */
export interface Alone { alone: string[]; rels: Relation[] }

export type Line = Link | Name | Hole | Read | Group | Call | Alone | Unless;

/** What a piece of code can mean when it is not known what it means. */
export type Unknown =
  /** Anything at all, such as code in a text. */
  | { kind: "anything" }
  /** A member whose name is computed: `x[key]` of an `any`. What stands at the top of a module is none, unless somebody has it as a value. */
  | { kind: "keyed" }
  /** A module that is not found, of which only members are used that the code names. It runs, and what it has as `default` or `then` is used without a name. */
  | { kind: "module" }
  /** Something with one of these names. `x.get()` runs it, and `f(x.get)` hands it on. `x.get` alone can be a plain value, so
   * these two only matter if there is code with the name. An operation that is handed on is not known here, so it always matters. */
  | { kind: "named"; words: string[]; how: "runs" | "hands on" | "takes" }
  /** Code of this repository with one of these names, as when the text of a file has them. It is no operation. */
  | { kind: "code named"; words: string[] }
  /** An operation that a client or a server in this file can mean, because its text has these words. */
  | { kind: "operation in text"; file: string; words: string[] }
  /** Something of this package, which is not installed. */
  | { kind: "of package"; name: string }
  /** One of these names, which are all that a module exports. */
  | { kind: "one of"; names: string[]; of: string }
  /** A function that somebody uses as a value. */
  | { kind: "value" };
