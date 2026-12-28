// The lines of all units. Holes wait until every name is known, because they say which names they can lead to.
import type { Call, End, Group, Line, Relation, Unknown } from "./lines.js";

export const lastPart = (name: string): string => name.split("/").at(-1)?.split(".").at(-1) ?? name;

const upper = (w: string): string => w.charAt(0).toUpperCase() + w.slice(1);
const lower = (w: string): string => w.charAt(0).toLowerCase() + w.slice(1);
const sorted = (xs: Iterable<string>): string[] => [...new Set(xs)].sort();

/** The set that a map has for a key, made if it is not there. */
export function setOf<K, V>(map: Map<K, Set<V>>, key: K): Set<V> {
  let set = map.get(key);
  if (!set) map.set(key, (set = new Set()));
  return set;
}

interface Open { unit: string; from: string; what: Unknown; why: string }

const valueGroup = "functions that are used as values";

export class Out {
  unit = "";
  readonly lines: Line[] = [];
  /** Each name with its file. */
  readonly names = new Map<string, string>();
  /** The names that an export has besides its own, with what it exports. */
  readonly exportedAs = new Map<string, Set<string>>();
  /** Functions and operations that are handed on, so that others call them. */
  readonly taken = new Set<string>();
  /** Whose code has functions without a name that go around as values. */
  readonly loose = new Set<string>();
  /** Parameters that are called, with the functions that have them. */
  readonly parameters: { unit: string; names: string[]; why: string }[] = [];
  private readonly printed = new Set<string>();
  private readonly outside = new Set<string>();
  private readonly operations = new Set<string>();
  private readonly open: Open[] = [];

  /** `wants` are the functions whose calls an extension asked for, by the end of their name. */
  constructor(private readonly wants: string[]) {}

  get asked(): boolean { return this.wants.length > 0; }
  isWanted(name: string): boolean { return this.wants.some((w) => name === w || name.endsWith("." + w) || name.endsWith("/" + w)); }

  private say(line: Line, key = JSON.stringify(line)): void {
    if (this.printed.has(key)) return;
    this.printed.add(key);
    this.lines.push(line);
  }

  name(name: string, file: string): void {
    this.names.set(name, file);
    this.say({ unit: this.unit, rel: "uses", name, in: file }, "name " + name);
  }

  /** A link is one fact, also if it is seen in two places or by two units. */
  link(rel: Relation, from: string, to: string, at: string): void {
    this.say({ unit: this.unit, rel, from, to, at }, [rel, from, to].join("\n"));
    if (rel === "sends" || rel === "serves") this.operations.add(to);
    else this.outside.add(to);
  }

  call(call: Omit<Call, "unit" | "call">): void { this.say({ unit: this.unit, call: true, ...call }); }

  hole(rel: Relation, from: string | undefined, why: string, end: End = {}): void {
    this.say({ unit: this.unit, rel, ...(from !== undefined && { from }), ...end, hole: why });
  }

  /** The code of `from` means something, and it is not known what. */
  unknown(from: string, what: Unknown, why: string): void { this.open.push({ unit: this.unit, from, what, why }); }

  /** Print the holes that waited, and give the groups that they name. */
  close(): Group[] {
    const byWord = new Map<string, Set<string>>();
    for (const n of this.names.keys()) setOf(byWord, lastPart(n)).add(n);
    for (const [word, names] of this.exportedAs) for (const n of names) setOf(byWord, word).add(n);

    const under = this.folders();
    const groups = new Map<string, Group>();
    const typescript = (): string => {
      if (!groups.has("")) groups.set("", { group: "TypeScript", under });
      return "TypeScript";
    };
    const named = (words: string[]): string => {
      const key = words.join(" ");
      const known = groups.get(key);
      if (known) return known.group;
      const label = `TypeScript that is named ${words.length > 4 ? `one of ${words.length} words, ${groups.size}` : words.join(" or ")}`;
      groups.set(key, { group: label, under, words });
      return label;
    };
    const operationsNamed = (words: string[]): string => {
      const label = "operations: " + words.join(" ");
      if (!groups.has(label)) groups.set(label, { group: label, words });
      return label;
    };

    for (const { unit, names, why } of this.parameters) {
      this.unit = unit;
      // Each call of a function gives its parameters, unless somebody else can call it too.
      for (const n of names) if (this.taken.has(n)) this.unknown(n, { kind: "value" }, why);
    }
    const values = [...this.taken, ...this.loose];
    const takenOperations = values.filter((v) => this.operations.has(v));
    const functions = values.filter((v) => !this.operations.has(v));
    if (functions.length && this.open.some((o) => o.what.kind === "value")) {
      groups.set(valueGroup, { group: valueGroup, under, words: sorted(functions.map(lastPart)) });
    }

    for (const { unit, from, what, why } of this.open) {
      this.unit = unit;
      switch (what.kind) {
        case "anything":
          this.hole("uses", from, why, { among: typescript() });
          this.hole("sends", from, why);
          break;
        case "of package": {
          const group = "the package " + what.name;
          groups.set(group, { group, under: [what.name] });
          this.hole("uses", from, why, { among: group });
          break;
        }
        case "operation in text": {
          const group = "operations in the text of " + what.file;
          groups.set(group, { group, words: this.operationWords(sorted(what.words)) });
          for (const rel of ["sends", "serves"] as const) this.hole(rel, from, why, { among: group });
          break;
        }
        case "value":
          this.hole("uses", from, why, { among: groups.has(valueGroup) ? valueGroup : typescript() });
          for (const to of takenOperations) this.hole("sends", from, why, { to });
          break;
        case "named":
        case "code named": {
          const words = sorted(what.words);
          if (!words.length) break;
          if (what.kind === "named" && what.how === "takes" && !words.some((w) => byWord.has(w))) break;
          this.hole("uses", from, why, { among: named(words) });
          // An export can have another name where it is used.
          for (const w of words) for (const to of byWord.get(w) ?? []) if (lastPart(to) !== w) this.hole("uses", from, why, { to });
          if (what.kind === "named") this.hole("sends", from, why, { among: operationsNamed(this.operationWords(words)) });
          break;
        }
      }
    }
    return [...groups.values()];
  }

  /** The last parts of the operations that a client has under one of these names: `getUser` for `GetUser`. */
  private operationWords(words: string[]): string[] {
    const all = words.flatMap((w) => [w, upper(w)]);
    for (const op of this.operations) {
      const member = lastPart(op).replace(/_+(\w)/g, (_, c: string) => c.toUpperCase());
      if (words.includes(lower(member))) all.push(lastPart(op));
    }
    return sorted(all);
  }

  /** What all names start with. No link leads from TypeScript to the code of another language, but by an operation. */
  private folders(): string[] {
    const all = new Set<string>();
    for (const [n, file] of this.names) all.add(n.split(file.includes("/") ? "/" : ".")[0] ?? "");
    for (const n of this.outside) {
      if (this.names.has(n)) continue;
      const [first = "", second = ""] = n.split("/");
      all.add(n.startsWith("@") ? `${first}/${second.split(".")[0] ?? ""}` : (first.split(".")[0] ?? ""));
    }
    all.delete("");
    return sorted(all);
  }
}
