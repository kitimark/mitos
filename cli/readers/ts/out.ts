// The lines of all units. Holes wait until every name is known, because they say which names they can lead to.
import { kinds, type Call, type End, type Group, type Kind, type Line, type Link, type Relation, type Unknown } from "./lines.js";

export const lastPart = (name: string): string => name.split("/").at(-1)?.split(".").at(-1) ?? name;

const sorted = (xs: Iterable<string>): string[] => [...new Set(xs)].sort();

/** The set that a map has for a key, made if it is not there. */
export function setOf<K, V>(map: Map<K, Set<V>>, key: K): Set<V> {
  let set = map.get(key);
  if (!set) map.set(key, (set = new Set()));
  return set;
}

/** Words for the name of a group. A key such as `x["get or put"]` is one word, and two groups never get one name. */
const quoted = (words: readonly string[]): string[] => words.map((w) => (/^[\w$]+$/.test(w) ? w : JSON.stringify(w)));

/** `a.ts:3,8` as the file and its lines. */
function splitPlace(at: string): [string, number[]] {
  const [, file = at, lines] = /^(.*):([\d,]+)$/.exec(at) ?? [];
  return [file, lines?.split(",").map(Number) ?? []];
}

interface Open { unit: string; from: string; what: Unknown; why: string; kind: Kind; only: boolean }

/** The kind of a hole, if the place does not say another one. */
const usual: Record<Unknown["kind"], Kind> = {
  anything: "text", named: "written", "code named": "written", "operation in text": "unread", "of package": "package", "one of": "library", value: "stored", getter: "made",
};

const valueGroup = "functions that are used as values";

export class Out {
  unit = "";
  readonly lines: Line[] = [];
  /** Each name with its file. */
  readonly names = new Map<string, string>();
  /** Files that load a module and do not say which. */
  readonly computed = new Set<string>();
  /** The names that an export has besides its own, with what it exports. */
  readonly exportedAs = new Map<string, Set<string>>();
  /** Members that hold a value of type `any`, which can be a function, with the code that puts it there. */
  readonly mayHold = new Map<string, Set<string>>();
  readonly getters = new Set<string>();
  /** From a function that makes objects to those that inherit from it. */
  readonly subclasses = new Map<string, Set<string>>();
  /** Whether something of the repository can have to do with gRPC. If not, no code can send an operation. */
  carries = true;
  /** Whether something of it can send an HTTP request. */
  web = false;
  /** Folders that have code in Go, themselves or below. */
  readonly withGo = new Set<string>();
  /** Functions that get a value of type `any`, which can be a function. */
  readonly vague = new Set<string>();
  /** Functions and operations that are handed on, so that others call them. */
  readonly taken = new Set<string>();
  /** Whose code has functions without a name that go around as values. */
  readonly loose = new Set<string>();
  /** Parameters that are called, with the functions that have them. `own` is the name of the parameter, if it has one. */
  readonly parameters: { unit: string; names: string[]; own: string | undefined; why: string }[] = [];
  /** Functions with the name of a parameter. `keeps` says that they do more with it than to call it. */
  readonly called: { unit: string; from: string; to: string; at: string; keeps: boolean }[] = [];
  private readonly printed = new Set<string>();
  private readonly outside = new Set<string>();
  private readonly operations = new Set<string>();
  private readonly open: Open[] = [];
  /** Values without a name of their own that were put somewhere. */
  private readonly made = new Set<string>();
  /** From a method to those of its base class and of other classes below that one, which can stand where it is asked for. */
  readonly beside = new Map<string, Set<string>>();
  /** From a method of a class to those of other classes whose values were put where that class is asked for. */
  private readonly landed = new Map<string, Set<string>>();
  /** Links to what stands somewhere, of which only the type is known. */
  private readonly byType = new Set<Link>();
  private readonly puts: { name: string; act: () => void }[] = [];
  /** What to print about such a value, if it is put somewhere. */
  private readonly waits = new Map<string, (() => void)[]>();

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

  /** A value without a name of its own is put somewhere, so it gets one. Whether this is new. */
  make(name: string, file: string): boolean {
    if (this.made.has(name)) return false;
    this.made.add(name);
    this.name(name, file);
    for (const act of this.waits.get(name) ?? []) act();
    this.waits.delete(name);
    return true;
  }

  /** Something stands for a member that has no line of its own so far. `file` is there if the member is of the repository. */
  stand(name: string, file: string | undefined): void {
    if (file !== undefined) this.make(name, file);
    else if (!this.made.has(name)) {
      this.made.add(name);
      for (const act of this.waits.get(name) ?? []) act();
      this.waits.delete(name);
    }
  }

  isMade(name: string): boolean { return this.made.has(name); }

  /** Do this once the value is put somewhere, and never if it is not. */
  whenMade(name: string, act: () => void): void {
    const { unit } = this;
    if (this.made.has(name)) return act();
    const list = this.waits.get(name) ?? [];
    list.push(() => { const now = this.unit; this.unit = unit; act(); this.unit = now; });
    this.waits.set(name, list);
  }

  /** Do this if something is put into a place with this name, also later, and never if nothing is. */
  whenPut(name: string, act: () => void): void {
    const { unit } = this;
    this.puts.push({ name, act: () => { const now = this.unit; this.unit = unit; act(); this.unit = now; } });
  }

  /** What stands in one place can stand in the next one, so this goes on until nothing is new. */
  settle(): void {
    for (let found = true; found;) {
      found = false;
      for (const p of this.puts.splice(0)) {
        if (this.made.has(p.name) || this.waits.has(p.name)) { p.act(); found = true; }
        else this.puts.push(p);
      }
    }
  }

  private readonly linked = new Map<string, Link>();

  /** A link is one fact, also if two units see it. Another line in the same file is one more place of it, and another file has a line of its own: a type that stands
   * in one file can lead to a link of a function in another one, and the lines of that function count too. */
  link(rel: Relation, from: string, to: string, at: string, exact = false): void {
    const line = { unit: this.unit, rel, from, to, at };
    const [file, more] = splitPlace(at);
    const key = [rel, from, to, file].join("\n");
    const known = this.linked.get(key);
    if (known) {
      const [, lines] = splitPlace(known.at);
      if (lines.length && more.length) known.at = `${file}:${[...new Set([...lines, ...more])].sort((a, b) => a - b).join(",")}`;
    } else {
      this.linked.set(key, line);
      this.lines.push(line);
    }
    if (!exact) this.byType.add(known ?? line);
    if (rel === "sends" || rel === "serves") this.operations.add(to);
    else this.outside.add(to);
  }

  call(call: Omit<Call, "unit" | "call">): void { this.say({ unit: this.unit, call: true, ...call }); }

  /** The kinds of each reason, and whether a hole with it opens a walk. */
  private readonly reasons = new Map<string, { kind: Kind; only: boolean }>();

  hole(rel: Relation, from: string | undefined, why: string, end: End = {}, kind: Kind = "operation", only = false): void {
    const known = this.reasons.get(why);
    this.reasons.set(why, { kind: known?.kind ?? kind, only: (known?.only ?? true) && only });
    if (!this.carries && (rel === "sends" || rel === "serves")) {
      if (this.web && rel === "sends" && !("to" in end || "among" in end)) this.httpHole(from, why, undefined);
      return;
    }
    this.say({ unit: this.unit, rel, ...(from !== undefined && { from }), ...end, hole: why });
  }

  /** An HTTP request whose operation is not known, or a server whose routes are not. It is none of gRPC, and with its `method` it is one of these. */
  httpHole(from: string | undefined, why: string, method: string | undefined, rel: "sends" | "serves" = "sends"): void {
    const all = method === undefined ? ["GET", "HEAD", "OPTIONS", "POST", "PUT", "PATCH", "DELETE", "CONNECT", "TRACE"] : method === "HEAD" ? ["HEAD", "GET"] : [method]; // a server answers HEAD where it has GET
    const group = method === undefined ? "HTTP operations" : `HTTP operations with ${method}`;
    // Several projects can have one file.
    const key = [rel, from, group, why].join("\n");
    if (this.printed.has(key)) return;
    this.printed.add(key);
    this.httpReasons.add(why);
    this.http.set(group, { group, under: [...all, "*"].map((m) => m + " ") });
    this.say({ unit: this.unit, rel, ...(from !== undefined && { from }), among: group, hole: why });
  }
  /** A request that only this operation can be, and it is not sure that it is ever sent. */
  oneHole(from: string | undefined, why: string, to: string): void {
    const key = ["sends", from, to, why].join("\n");
    if (this.printed.has(key)) return;
    this.printed.add(key);
    this.httpReasons.add(why);
    this.say({ unit: this.unit, rel: "sends", ...(from !== undefined && { from }), to, hole: why });
  }
  private readonly http = new Map<string, Group>();
  private readonly httpReasons = new Set<string>();

  /** The code of `from` means something, and it is not known what. */
  unknown(from: string, what: Unknown, why: string, kind: Kind = usual[what.kind], only = false): void { this.open.push({ unit: this.unit, from, what, why, kind, only }); }

  /** `animal.speak()` can be `Dog.speak`, also if a class between them has none. */
  linkSubclasses(): void {
    for (const base of this.subclasses.keys()) {
      const below = new Set<string>();
      const add = (x: string): void => { for (const s of this.subclasses.get(x) ?? []) if (!below.has(s)) { below.add(s); add(s); } };
      add(base);
      for (const n of [...this.names.keys()]) {
        if (!n.startsWith(base + ".")) continue;
        for (const s of below) {
          const to = s + n.slice(base.length);
          const file = this.names.get(to);
          if (file !== undefined && to !== n) { this.link("can-be", n, to, file); this.taken.add(to); }
        }
      }
    }
  }

  /** A value with the method `other` goes where one with `own` is asked for. */
  standsBeside(own: string, other: string): void { if (own !== other) setOf(this.landed, own).add(other); }

  /** All that can stand where `own` is asked for: what was put there, and what was put where that is asked for. */
  private standing(own: string): Set<string> {
    const all = new Set<string>();
    const add = (x: string): void => { for (const y of this.landed.get(x) ?? []) if (y !== own && !all.has(y)) { all.add(y); add(y); } };
    add(own);
    return all;
  }

  /** Who calls `own.get()` can run `Base.get`, and what is put into `Base.get` can be in `own`. */
  private linkBeside(): void {
    for (const own of [...this.landed.keys()]) for (const b of this.standing(own)) setOf(this.beside, own).add(b);
    for (const { unit, rel, from, to, at } of [...this.byType]) {
      this.unit = unit;
      for (const b of this.beside.get(to) ?? []) if (b !== from) this.link(rel, from, b, at);
      if (rel === "can-be") for (const [own, all] of this.beside) if (all.has(from) && own !== to) this.link(rel, own, to, at);
    }
  }

  /** Print the holes that waited, and give the groups that they name. */
  close(): Group[] {
    // A plain field has a name if the top of a file puts something into it, as `X.last = ""` does.
    for (const [name, acts] of [...this.waits]) if (this.names.has(name)) { this.waits.delete(name); for (const act of acts) act(); }
    this.linkBeside();
    const byWord = new Map<string, Set<string>>();
    for (const n of this.names.keys()) setOf(byWord, lastPart(n)).add(n);
    for (const [word, names] of this.exportedAs) for (const n of names) setOf(byWord, word).add(n);

    const { under, apart } = this.folders();
    // A name that no folder can stand for has a hole of its own.
    const uses = ({ from, why, kind, only }: Open, group: string, words?: readonly string[]): void => {
      this.hole("uses", from, why, { among: group }, kind, only);
      for (const to of apart) if (!words || words.includes(lastPart(to))) this.hole("uses", from, why, { to }, kind, only);
    };
    const groups = new Map<string, Group>();
    const typescript = (): string => {
      if (!groups.has("")) groups.set("", { group: "TypeScript", under, own: true });
      return "TypeScript";
    };
    const named = (words: string[]): string => {
      const key = JSON.stringify(words);
      const known = groups.get(key);
      if (known) return known.group;
      const label = `TypeScript that is named ${words.length > 4 ? `one of ${words.length} words, ${groups.size}` : quoted(words).join(" or ")}`;
      groups.set(key, { group: label, under, words, own: true });
      return label;
    };
    // Each generator of clients spells an operation in its own way: `ListAPIKeys` can be `listAPIKeys` or `listApiKeys`.
    const operationsNamed = (label: string, words: string[]): string => {
      if (!groups.has(label)) groups.set(label, { group: label, words, loosely: true });
      return label;
    };

    // Each call of a function gives its parameters, unless somebody else can call it too.
    const anybody = this.open.some((o) => o.what.kind === "anything" && !o.only);
    const byName = new Set(this.open.flatMap((o) => (o.what.kind === "named" && o.what.how === "runs" ? o.what.words : [])).flatMap((w) => [...(byWord.get(w) ?? [])]));
    for (const { unit, names, own, why } of this.parameters) {
      this.unit = unit;
      for (const n of names) {
        if (!(anybody || this.taken.has(n) || this.vague.has(n) || byName.has(n))) continue;
        this.unknown(n, { kind: "value" }, why, "stored");
        if (own !== undefined) this.unknown(own, { kind: "value" }, why, "stored");
      }
    }
    // Who is called through a value may not be named by who hands something over.
    for (const { unit, from, to, at, keeps } of this.called) {
      this.unit = unit;
      this.link(keeps || this.taken.has(from) ? "uses" : "takes", from, to, at);
    }
    const values = [...this.taken, ...this.loose];
    const takenOperations = values.filter((v) => this.operations.has(v));
    const functions = values.filter((v) => !this.operations.has(v));
    const functionWords = sorted(functions.map(lastPart));
    const besideValues = apart.filter((to) => functionWords.includes(lastPart(to)));
    if (functions.length && this.open.some((o) => o.what.kind === "value")) {
      groups.set(valueGroup, { group: valueGroup, under, words: functionWords, own: true });
    }

    for (const o of this.open) {
      const { unit, from, what, why, kind, only } = o;
      this.unit = unit;
      switch (what.kind) {
        case "anything":
          uses(o, typescript());
          // The hole in `uses` leads to each function that sends, so for HTTP one more says nothing new.
          if (!only && this.carries) this.hole("sends", from, why, {}, kind);
          break;
        case "of package": {
          const group = "the package " + what.name;
          groups.set(group, { group, under: [what.name] });
          this.hole("uses", from, why, { among: group }, kind, only);
          break;
        }
        case "one of": {
          const known = what.names.filter((n) => this.names.has(n));
          if (!known.length) break;
          const group = "what " + what.of + " exports";
          groups.set(group, { group, names: sorted(known), own: true });
          this.hole("uses", from, why, { among: group }, kind, only);
          break;
        }
        case "operation in text": {
          const group = operationsNamed("operations in the text of " + what.file, sorted(what.words));
          for (const rel of ["sends", "serves"] as const) this.hole(rel, from, why, { among: group }, kind, only);
          break;
        }
        case "value":
          if (groups.has(valueGroup)) {
            this.hole("uses", from, why, { among: valueGroup }, kind, only);
            for (const to of besideValues) this.hole("uses", from, why, { to }, kind, only);
          } else uses(o, typescript());
          for (const to of takenOperations) this.hole("sends", from, why, { to }, kind, only);
          break;
        case "getter": {
          if (!this.getters.size) break;
          const group = "getters";
          groups.set(group, { group, names: sorted(this.getters), own: true });
          this.hole("uses", from, why, { among: group }, kind, only);
          break;
        }
        case "named":
        case "code named": {
          const words = sorted(what.words);
          if (!words.length) break;
          const operations = (): string => operationsNamed("operations: " + quoted(words).join(" "), words);
          if (what.kind === "named" && what.how !== "runs" && !words.some((w) => byWord.has(w) || (what.how === "hands on" && this.mayHold.has(w)))) {
            if (what.how === "hands on") this.hole("sends", from, why, { among: operations() }, kind, only);
            break;
          }
          uses(o, named(words), words);
          // An export can have another name where it is used.
          for (const w of words) {
            const held = what.kind === "named" && what.how !== "takes" ? this.mayHold.get(w) : undefined;
            for (const to of [...(byWord.get(w) ?? []), ...(held ?? [])]) if (lastPart(to) !== w) this.hole("uses", from, why, { to }, kind, only);
          }
          if (what.kind === "named") this.hole("sends", from, why, { among: operations() }, kind, only);
          break;
        }
      }
    }
    // The same reason can stand at a hole in `uses`, and then it has the kind that it has there.
    for (const why of this.httpReasons) this.reasons.set(why, { kind: this.reasons.get(why)?.kind ?? "operation", only: false });
    // A hole with an open end, such as that of a file that does not compile, is one for each name of this language.
    const all = "all of TypeScript";
    for (const l of this.lines) {
      if (!("hole" in l) || !["uses", "can-be", "takes"].includes(l.rel)) continue;
      const open = { ...(l.from === undefined && { "from-among": all }), ...(!("to" in l || "among" in l) && { among: all }) };
      if (!Object.keys(open).length) continue;
      groups.set(all, { group: all, own: true });
      Object.assign(l, open);
    }
    this.lines.push({ resolves: "TypeScript" });
    const byKind = new Map<string, { kind: Kind; only: boolean; holes: string[] }>();
    for (const [why, { kind, only }] of this.reasons) {
      const key = kind + String(only);
      const all = byKind.get(key);
      if (all) all.holes.push(why);
      else byKind.set(key, { kind, only, holes: [why] });
    }
    for (const { kind, only, holes } of byKind.values()) this.lines.push({ unless: kinds[kind], holes: sorted(holes), direct: true, ...(only && { only: true as const }) });
    return [...groups.values(), ...this.http.values()];
  }

  /** What the names start with. No link leads from TypeScript to the code of another language, but by an operation. So a
   * folder that also has code in Go does not stand for its TypeScript, and what is below it does. `apart` are
   * the names that are under no such folder: a file next to Go, and names of a package such as Node's `util`, if Go has a
   * folder with this name. */
  private folders(): { under: string[]; apart: string[] } {
    const all = new Set<string>();
    const apart = new Set<string>();
    const starts = (n: string, folder: string): boolean => n.startsWith(folder + ".") || n.startsWith(folder + "/");
    for (const [n, file] of this.names) {
      let end = file.indexOf("/");
      while (end >= 0 && this.withGo.has(file.slice(0, end))) end = file.indexOf("/", end + 1);
      const own = end >= 0 ? file.slice(0, end) : file.replace(/\.[^/]*$/, "");
      if (n === own) apart.add(n);
      else all.add(starts(n, own) ? own : (n.split(file.includes("/") ? "/" : ".")[0] ?? ""));
    }
    for (const n of this.outside) {
      if (this.names.has(n)) continue;
      const [first = "", second = ""] = n.split("/");
      const top = n.startsWith("@") ? `${first}/${second.split(".")[0] ?? ""}` : (first.split(".")[0] ?? "");
      if (this.withGo.has(top)) apart.add(n);
      else all.add(top);
    }
    all.delete("");
    return { under: sorted(all), apart: sorted(apart) };
  }
}
