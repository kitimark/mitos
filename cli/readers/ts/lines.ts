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
export interface Group { group: string; under?: string[]; words?: string[]; names?: string[]; loosely?: true; own?: true }

/** An argument of a call: a constant text, a function or a variable by its name, or neither. */
export type Argument = { text: string } | { name: string } | Record<never, never>;

/** A call that an extension asked for. */
export interface Call { unit: string; call: true; from: string; to: string; path: string; line: number; args?: Argument[] }

/** Why the checker does not say what a place means. `uses` lists these places by kind, and none of them opens its answer: what the checker resolves is listed, and
 * nobody can know all the ways by which JavaScript gets to a thing. */
export const kinds = {
  written: "the name is written there, and the type does not say of what",
  stored: "a function is called there that was stored or handed over",
  made: "something is taken there by a name that the code makes, or without a name",
  module: "a module is loaded there, and nobody knows which one or what is in it",
  text: "code in a text runs there",
  given: "something is put there where a type asks for it",
  library: "a library gets a whole module there",
  itself: "the language or a library can run it there by itself",
  package: "a package is not installed",
  unread: "a file is not read, and its text has the name",
  broken: "code or settings with an error",
  operation: "an operation is not known there",
} as const;
export type Kind = keyof typeof kinds;

/** The holes with these reasons are of one kind. With `only` they are places where a name can be used and nobody resolved it, and they open no walk. */
export interface Unless { unless: string; holes: string[]; direct: true; only?: true }

/** What this reader finds is what TypeScript resolves. An answer about who uses a name of it says no more than that. */
export interface Resolves { resolves: string }

/** Files that run alone: no program has code of two of them. A link of `rels` never leaves a program. */
export interface Alone { alone: string[]; rels: Relation[] }

export type Line = Link | Name | Hole | Read | Group | Call | Alone | Unless | Resolves;

/** What a piece of code can mean when it is not known what it means. */
export type Unknown =
  /** Anything at all, such as `x[key]` of an `any`. */
  | { kind: "anything" }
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
  | { kind: "value" }
  /** A getter. It runs where only a plain value is asked for. */
  | { kind: "getter" };
