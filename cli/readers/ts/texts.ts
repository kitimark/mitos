// What the text of an expression can be, from the code alone.
//
// Only the forms on a short list are known: a text in the code, a template, `+`, a condition, `||`, `??`, a constant, a function of the repository that a call names surely, and a few
// functions of the language. A variable is known if nothing can have changed it before it is read. Everything else is a piece that is not known. A type is no value: that `m` is
// `"GET" | "POST"` does not say which.
//
// The answer is the list of all texts that are possible. A parameter stays a piece of its own until somebody looks at a caller. Two choices that depend on one condition are made
// together: `b ? "/a" : "/b"` never meets the method of the other side.
import ts from "typescript";
import { bare, isAssignment, isFunctionValue, memberName, whole, type Names } from "./names.js";
import type { Program } from "./program.js";
import { here, joined, slash } from "./route.js";

/** A parameter, or a member below it. `or` is what stands for it if it is `undefined`, the first that is not. */
export interface Slot { param: ts.ParameterDeclaration; path: readonly string[]; or?: readonly ts.Expression[] }
export type Bit = string | { unknown: "part" | "any" } | Slot;
/** A text in pieces, or nothing. `is` says that it counts as true or not, where the pieces do not. `number` keeps `0` apart from `"0"`, and `gone` is
 * `undefined` for a member that is not there at all. `given` says that the type of a text allows no `undefined`,
 * and `full` that it allows no empty text either. */
export type Value = { bits: readonly Bit[]; is?: boolean; number?: true; given?: true; full?: true; nil?: never } | { nil: "null" | "undefined" | "gone"; bits?: never; is?: never; number?: never; given?: never; full?: never };

/** What a condition asks of a value. */
type Ask = "true" | "filled" | "nullish" | "null" | "undefined" | "gone" | { text: string; number: boolean };
/** How a condition has to turn out. `test` can be decided once it is known what a caller hands over. `instead` marks what stands for a value that is not there: if the value
 * is not known, that says enough. */
interface Choice { is: string; in: ts.Node; test?: { slot: Slot; ask: Ask }; instead?: true }
export type When = ReadonlyMap<string, Choice>;
/** Values that are there together, and when. */
export interface Option { all: readonly Value[]; when: When }

const always: When = new Map();
export const missing: Value = { nil: "undefined" };
const text = (t: string, more: { is?: boolean; number?: true } = {}): Value => ({ bits: t === "" ? [] : [t], ...more });
const unknown = (kind: "part" | "any", is?: boolean): { bits: readonly Bit[] } => ({ bits: [{ unknown: kind }], ...(is !== undefined && { is }) });
const one = (v: Value, when = always): Option => ({ all: [v], when });
const lost = (): Option[] => [one(unknown("any"))];
export const isSlot = (b: Bit | undefined): b is Slot => typeof b === "object" && "param" in b;

/** The text, if all of it is known. */
export const known = (v: Value): string | undefined => (v.bits?.every((b) => typeof b === "string") ? joined(v.bits.join("")) : undefined);

/** `!yes` is each other choice than `yes`. */
function meet(a: Choice, b: Choice): Choice | undefined {
  if (a.is === b.is) return a;
  if (a.is.startsWith("!")) return a.is.slice(1) === b.is ? undefined : b;
  return b.is.startsWith("!") && b.is.slice(1) !== a.is ? a : undefined;
}

/** Marks a value of two conditions that something can have changed in between. */
export const unsure = "?";

/** Marks what is there only if `is` holds: a text is empty whose type says only that it is there, or a value that nobody knows is missing. After `ifLoose` the rest of the value can
 * still have that text in it. */
export const ifOnly = "0", ifLoose = "0~";
const only = (is: string, at: ts.Node, mark = ifOnly): [string, Choice] => [`${mark} ${is}`, { is, in: at.getSourceFile() }];
const nameOfSlot = (s: Slot): string => [...(ts.isIdentifier(s.param.name) ? [s.param.name.text] : []), ...s.path].join(".");
const asksEmpty = (ask: Ask, yes: boolean): boolean => (ask === "filled" || ask === "true") && !yes;

/** Marks a request whose address an interceptor changes if one of these words is in it. */
export const replaces = "!";

function both(a: When, b: When): When | undefined {
  if (!a.size) return b;
  if (!b.size) return a;
  const all = new Map(a);
  for (const [k, c] of b) {
    const mine = all.get(k);
    if (mine && k.startsWith("~")) { if (mine.is !== c.is) all.set(unsure, { is: "yes", in: c.in.getSourceFile() }); continue; }
    const x = mine ? meet(mine, c) : c;
    if (!x) return undefined;
    all.set(k, x);
  }
  return all;
}

/** Each pair that can be true together. */
export const pairs = (a: readonly Option[], b: readonly Option[], f: (x: readonly Value[], y: readonly Value[]) => readonly Value[]): Option[] =>
  a.flatMap((x) => b.flatMap((y) => { const when = both(x.when, y.when); return when ? [{ all: f(x.all, y.all), when }] : []; }));
const second = (_: readonly Value[], y: readonly Value[]): readonly Value[] => y;

const piece = (v: Value | undefined): readonly Bit[] => v?.bits ?? [{ unknown: "any" }];
const concat = (a: readonly Option[], b: readonly Option[]): Option[] => pairs(a, b, (x, y) => [{ bits: [...piece(x[0]), ...piece(y[0])] }]);

const numbers = new WeakMap<object, number>();
let last = 0;
export function idOf(n: object): number {
  let i = numbers.get(n);
  if (i === undefined) numbers.set(n, (i = ++last));
  return i;
}
const keyOfSlot = (s: Slot): string => `${idOf(s.param)}.${s.path.join(".")}`;
const withOr = (s: Slot): string => keyOfSlot(s) + (s.or ?? []).map((e) => "?" + idOf(e)).join("");
const keyOfBit = (b: Bit): string => (typeof b === "string" ? JSON.stringify(b) : isSlot(b) ? withOr(b) : b.unknown);
const keyOfAsk = (s: Slot, ask: Ask): string => `${keyOfSlot(s)} ${typeof ask === "string" ? ask : JSON.stringify(ask)}`;
export const keyOf = (o: Option): string =>
  o.all.map((v) => (v.bits ? v.bits.map(keyOfBit).join("+") + (v.is ?? "") + (v.number ?? "") : v.nil)).join("|") + [...o.when].map(([k, c]) => `;${k}=${c.is}`).sort().join("");

/** More than this many texts of one expression are as good as none. */
const most = 64;
/** How deep expressions are looked into. */
const deepest = 60;

const within = (n: ts.Node, root: ts.Node): boolean => n.getSourceFile() === root.getSourceFile() && n.pos >= root.pos && n.end <= root.end;
export function functionOf(n: ts.Node): ts.Node {
  let f = n.parent;
  while (!ts.isSourceFile(f) && !ts.isFunctionLike(f)) f = f.parent;
  return f;
}

/** What a `Location` has. Its host and its scheme are not in the name of an operation. */
const location: Readonly<Record<string, string>> = { origin: "http://" + here, host: here, hostname: here, protocol: "http:" };

export type Call = ts.CallExpression | ts.NewExpression | ts.JsxOpeningLikeElement;
/** A place that writes a name: `get`, or `"get"` in `api["get"]`. */
export type Mention = ts.Identifier | ts.StringLiteralLike;

/** What happens to a variable or to its object. `value` is there if it gets one plainly. A `touch` can change each member, and a `deep` one only what is below a member, as somebody can
 * who has a copy of the object or one thing out of it. */
interface Event { node: ts.Node; kind: "set" | "add" | "member" | "touch"; member?: string | undefined; value?: ts.Expression; deep?: true }

/** Functions of the language that only look at what they get. */
const looks = /^((React\.)?use(Effect|LayoutEffect|InsertionEffect|Memo|Callback|ImperativeHandle)|console\.\w+|JSON\.stringify|Object\.(keys|hasOwn|is)|Array\.isArray|String|Number|Boolean|encodeURIComponent|structuredClone)$/;
/** Those that give the object back, or a list of what it has. */
const gives = /^(Object\.(values|entries|freeze)|Array\.from)$/;
const mutates = /^(push|pop|shift|unshift|splice|sort|reverse|fill|copyWithin|set|add|delete|clear|append)$/;

/** A result, what it asked, and how many levels below its own it went. */
interface Known { all: Option[]; asked: ReadonlyMap<ts.Node, Call | undefined>; ran: ReadonlyMap<ts.Node, boolean>; deep: number }

export class Texts {
  private readonly checker: ts.TypeChecker;
  private readonly names: Names;
  private readonly events = new Map<ts.Symbol, Event[]>();
  private readonly asked = new Set<ts.Symbol>();
  private readonly running = new Set<ts.Node>();
  /** The call for which the code of a function is read. */
  private readonly calls = new Map<ts.SignatureDeclaration, Call>();
  private depth = 0;
  /** What was worked out before. A result holds again where each thing that it asked of `calls` and `running` has the same answer, and where it does not go too deep. */
  private readonly known = new Map<ts.Node, Map<string, Known[]>>();
  /** What the result that is worked out now has asked so far, each with the first answer. Who changes one of these for a while has asked it before, so the first answer is the one from outside. */
  private now: { asked: Map<ts.Node, Call | undefined>; ran: Map<ts.Node, boolean>; deep: number } | undefined;

  /** `special` knows the forms of a client, such as `axios.create`. `isClient` says that a call only sends what it gets. */
  constructor(private readonly p: Program, private readonly special: (e: ts.Expression, path: readonly string[], texts: Texts) => Option[] | undefined,
    private readonly keyFor: (call: ts.Node, f?: ts.Node) => ts.Expression | undefined, private readonly isClient: (call: ts.CallExpression | ts.NewExpression) => boolean) {
    this.checker = p.checker;
    this.names = p.names;
  }

  /** What this expression can be, or the member below it that `path` names. */
  of(value: ts.Expression, path: readonly string[] = []): Option[] {
    const e = bare(value);
    if (this.now) this.now.deep = Math.max(this.now.deep, this.depth);
    if (this.depth > deepest) return lost();
    let by = this.known.get(e);
    if (!by) this.known.set(e, (by = new Map()));
    const key = JSON.stringify(path);
    const before = by.get(key) ?? [];
    const old = before.find((k) => this.depth + k.deep <= deepest && [...k.asked].every(([f, c]) => this.calls.get(f as ts.SignatureDeclaration) === c) && [...k.ran].every(([f, is]) => this.running.has(f) === is));
    if (old) { this.asks(old, this.depth + old.deep); return old.all; }
    const outer = this.now;
    const mine = this.now = { asked: new Map<ts.Node, Call | undefined>(), ran: new Map<ts.Node, boolean>(), deep: this.depth };
    this.depth++;
    try {
      const all = this.limit(this.special(e, path, this) ?? this.find(e, path));
      // One that went too deep holds only for this depth.
      if (mine.deep <= deepest) by.set(key, [...before, { all, asked: mine.asked, ran: mine.ran, deep: mine.deep - this.depth + 1 }]);
      return all;
    } finally {
      this.depth--;
      this.now = outer;
      this.asks(mine, mine.deep);
    }
  }

  /** What a part asked, its whole asked too. */
  private asks({ asked, ran }: Pick<Known, "asked" | "ran">, deep: number): void {
    const { now } = this;
    if (!now) return;
    now.deep = Math.max(now.deep, deep);
    for (const [f, c] of asked) if (!now.asked.has(f)) now.asked.set(f, c);
    for (const [f, is] of ran) if (!now.ran.has(f)) now.ran.set(f, is);
  }

  private callOf(f: ts.SignatureDeclaration): Call | undefined {
    const c = this.calls.get(f);
    if (this.now && !this.now.asked.has(f)) this.now.asked.set(f, c);
    return c;
  }
  private isRunning(f: ts.Node): boolean {
    const is = this.running.has(f);
    if (this.now && !this.now.ran.has(f)) this.now.ran.set(f, is);
    return is;
  }

  private limit(all: Option[]): Option[] {
    if (all.length < 2) return all;
    const by = new Map(all.map((o) => [keyOf(o), o]));
    return by.size > most ? lost() : [...by.values()];
  }

  // ### What is not known

  /** Only that it is a number can still help: then it has no `/`. */
  private ofType(type: ts.Type): Option[] {
    const t = this.checker.getNonNullableType(type);
    const number = ts.TypeFlags.NumberLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.BooleanLike;
    return [one(unknown((t.isUnion() ? t.types : [t]).every((x) => x.flags & number) ? "part" : "any"))];
  }
  private opaque(e: ts.Node, path: readonly string[] = []): Option[] {
    if (path.length) return lost();
    const t = this.checker.getTypeAtLocation(e);
    return this.isStrict && isText(t) ? [one({ ...unknown("any"), given: true, ...(isFull(t) && { full: true }) })] : this.ofType(t);
  }

  private ofSlot(s: Slot): Option[] {
    const t = this.typeOfSlot(s);
    return t ? this.ofType(t) : lost();
  }

  /** Whether the type of a parameter allows no such answer: `undefined` for a text that is always given. That such a text is empty is allowed, and only said to be possible. */
  private isAgainstType({ slot, ask }: { slot: Slot; ask: Ask }, yes: boolean): boolean | "empty" {
    const t = this.typeOfSlot(slot);
    if (!this.isStrict || !isText(t)) return false;
    if (asksEmpty(ask, yes)) return isFull(t) || "empty";
    return !slot.or && typeof ask === "string" && ask !== "true" && ask !== "filled" && yes;
  }

  private get isStrict(): boolean { return this.p.options.strictNullChecks ?? this.p.options.strict ?? false; }

  private typeOfSlot(s: Slot): ts.Type | undefined {
    let t: ts.Type | undefined = this.checker.getTypeAtLocation(s.param);
    for (const x of s.path) {
      const m: ts.Symbol | undefined = t && this.checker.getPropertyOfType(this.checker.getNonNullableType(t), x);
      t = m && this.checker.getTypeOfSymbol(m);
    }
    return t;
  }

  /** A parameter of a function that nobody follows here is not known. The functions around `inside` are followed. */
  settle(all: readonly Option[], inside?: ts.Node): Option[] {
    const stays = (s: Slot): boolean => inside !== undefined && within(inside, s.param.parent);
    return this.limit(all.flatMap((o) => {
      const when = new Map<string, Choice>();
      const none = new Set<string>();
      for (const [k, c] of o.when) {
        if (!c.test || stays(c.test.slot)) { when.set(k, c); continue; }
        const is = this.isAgainstType(c.test, c.is === "yes");
        if (is === true) return [];
        if (is === "empty") { when.set(...only(`${nameOfSlot(c.test.slot)} is empty`, c.test.slot.param)); none.add(keyOfSlot(c.test.slot)); }
      }
      let now: Option[] = [{ all: [], when }];
      for (const w of o.all) {
        const v = w.bits && none.size ? { ...w, bits: w.bits.filter((b) => !isSlot(b) || !none.has(keyOfSlot(b))) } : w;
        let bits: Option[] = [one(v.bits ? { ...v, bits: [] } : v)];
        if (v.bits?.some((b) => isSlot(b) && !stays(b))) for (const b of v.bits) bits = concat(bits, isSlot(b) && !stays(b) ? this.ofSlot(b) : [one({ bits: [b] })]);
        else bits = [one(v)];
        now = pairs(now, bits, (x, y) => [...x, ...y]);
      }
      return now;
    }));
  }

  // ### Conditions

  /** Whether this has the same value wherever it stands in its function. A member has it if no code writes a member with this name, but for the start in a constructor. */
  private isStable(e: ts.Node): boolean {
    if (ts.isIdentifier(e)) {
      const s = this.p.meaning(e).symbol;
      const d = s?.valueDeclaration;
      if (!s || !d) return e.text === "undefined";
      return ts.isEnumDeclaration(d) || ((ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isParameter(d)) && !this.eventsOf(s, d, e.text).some((w) => w.kind === "set" || w.kind === "add"));
    }
    if (ts.isPropertyAccessExpression(e)) return this.isStable(e.expression) && !this.isWrittenSomewhere(e.name.text) && !this.isFilled(this.checker.getTypeAtLocation(e.expression));
    if (ts.isBinaryExpression(e)) return !/^([^=!<>]*[^=!<>])?=$/.test(e.operatorToken.getText()) && this.isStable(e.left) && this.isStable(e.right);
    if (ts.isPrefixUnaryExpression(e)) return e.operator === ts.SyntaxKind.ExclamationToken && this.isStable(e.operand);
    if (ts.isParenthesizedExpression(e) || ts.isTypeOfExpression(e) || ts.isNonNullExpression(e)) return this.isStable(e.expression);
    return ts.isLiteralExpression(e) || e.kind === ts.SyntaxKind.ThisKeyword || e.kind === ts.SyntaxKind.NullKeyword || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword;
  }

  private readonly writtenNames = new Map<string, boolean>();
  private isWrittenSomewhere(name: string): boolean {
    let is = this.writtenNames.get(name);
    if (is === undefined) {
      is = this.mentions(name).some((n) => {
        const x = this.reference(n);
        return x !== undefined && x !== n && this.isWritten(x) && !((x as ts.PropertyAccessExpression).expression.kind === ts.SyntaxKind.ThisKeyword && ts.isConstructorDeclaration(functionOf(x)));
      });
      this.writtenNames.set(name, is);
    }
    return is;
  }

  /** The declarations that a condition asks, and `this`. */
  private rootsOf(e: ts.Node): number[] {
    const ids: number[] = [];
    const visit = (n: ts.Node): void => {
      if (ts.isPropertyAccessExpression(n)) return visit(n.expression);
      if (ts.isIdentifier(n)) { const d = this.p.meaning(n).symbol?.valueDeclaration; if (d) ids.push(idOf(d)); }
      if (n.kind === ts.SyntaxKind.ThisKeyword) ids.push(idOf(functionOf(n)));
      ts.forEachChild(n, visit);
    };
    visit(e);
    return ids;
  }

  private readonly moments = new Map<ts.Node, readonly { end: number; name: string | undefined }[]>();
  /** Two places of a function have the same moment if no code between them can change something: no call, no `await` and no write to a member. */
  private momentOf(e: ts.Node): string {
    const f = functionOf(e);
    let all = this.moments.get(f);
    if (!all) {
      const ends: { end: number; name: string | undefined }[] = [];
      const visit = (n: ts.Node): void => {
        if (ts.isFunctionLike(n) && n !== f) return;
        const isCall = (ts.isCallExpression(n) && !/^(encodeURI(Component)?|String|Number|Boolean|JSON\.stringify|Array\.isArray|Object\.(keys|entries|values))$/.test(n.expression.getText())) || ts.isNewExpression(n) || ts.isAwaitExpression(n) || ts.isYieldExpression(n) || ts.isTaggedTemplateExpression(n) || ts.isDeleteExpression(n) || (ts.isForOfStatement(n) && !!n.awaitModifier);
        const isWrite = (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) || ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && /\+\+|--/.test(n.getText()));
        const to = isWrite ? (ts.isBinaryExpression(n) ? n.left : (n as ts.PrefixUnaryExpression).operand) : undefined;
        if (isCall || isWrite) ends.push({ end: n.end, name: to && ts.isIdentifier(to) ? to.text : undefined });
        ts.forEachChild(n, visit);
      };
      ts.forEachChild(f, visit);
      this.moments.set(f, (all = ends));
    }
    // Who writes a variable changes no condition without it.
    const words = new Set(e.getText().match(/[\w$]+/g));
    return `${idOf(f)}@${all.filter((x) => x.end <= e.getStart() && (x.name === undefined || words.has(x.name))).map((x) => x.end).at(-1) ?? 0}`;
  }

  /** The same, with the member: `first` of `this`. */
  private changingIn(e: ts.Node): string[] {
    const all = new Set<string>();
    const visit = (n: ts.Node): void => {
      if (ts.isPropertyAccessExpression(n) && !this.isStable(n)) for (const id of this.rootsOf(n)) all.add(`${id}.${n.name.text}`);
      if (ts.isIdentifier(n) && !ts.isPropertyAccessExpression(n.parent) && !this.isStable(n)) for (const id of this.rootsOf(n)) all.add(String(id));
      if (ts.isCallExpression(n)) for (const id of this.rootsOf(n.expression)) all.add(`${id}()`);
      ts.forEachChild(n, visit);
    };
    visit(e);
    return [...all];
  }

  private textOf(e: ts.Node): string { return e.getText().replace(/\s+/g, "") + "#" + this.rootsOf(e).join(","); }

  /** The ways in which this condition can turn out like this: none if it never does, and one that asks nothing if it always does. A value that has a choice of its own keeps it, so
   * `id ? "/users/" + id : "/users"` never has the `0` of `on ? 0 : 7`. */
  private condition(value: ts.Expression, holds: boolean): When[] {
    const e = bare(value);
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return this.condition(e.operand, !holds);
    const op = ts.isBinaryExpression(e) ? /^([!=])=(=?)$/.exec(e.operatorToken.getText()) : null;
    const turn = op?.[1] === "!" ? !holds : holds;
    // What can change is asked once at most. A second place that asks the same thing makes the value unsure.
    const loose: When = new Map(this.isStable(e) ? [] : this.changingIn(e).map((x): [string, Choice] => ["~" + x, { is: x.endsWith("()") ? String(idOf(e)) : this.momentOf(topOf(e)), in: functionOf(e) }]));
    const choice = (key: string, test?: Choice["test"], to = turn): When => new Map([[key, { is: to ? "yes" : "!yes", in: test ? test.slot.param.parent : functionOf(e), ...(test && { test }) }], ...loose]);
    const filled = this.askedLength(e);
    const ask = (all: readonly Option[], a: Ask, key: string, to = turn): When[] => all.flatMap((o) => {
      const v = o.all[0]!;
      const is = decided(v, a);
      if (is !== undefined) { const when = is === to ? both(o.when, loose) : undefined; return when ? [when] : []; }
      const slot = soleSlot(v);
      const own = slot && !slot.or ? choice(keyOfAsk(slot, a), { slot, ask: a }, to) : choice(key, undefined, to);
      const when = both(o.when, v.given && asksEmpty(a, to) ? new Map([...own, only(`${(filled?.of ?? e).getText().slice(0, 40)} is empty`, e, ifLoose)]) : own);
      return when ? [when] : [];
    });
    const written = filled && !this.isTextOf(filled.of) ? this.written(filled.of, (l) => l.elements.length > 0) : undefined;
    if (written !== undefined) return written === (filled!.not ? !holds : holds) ? [always] : [];
    if (filled && this.isTextOf(filled.of)) return ask(this.of(filled.of), "filled", (this.isStable(filled.of) ? this.textOf(filled.of) : this.keyNow(filled.of)) + ".length", filled.not ? !holds : holds);
    if (op && ts.isBinaryExpression(e)) {
      const key = this.isStable(e) ? `${this.textOf(e.left)}=${this.textOf(e.right)}` : this.keyNow(e);
      const sides = [this.of(e.left), this.of(e.right)] as const;
      for (const [v, w] of [sides, [sides[1], sides[0]] as const]) {
        const only = w.length === 1 && !w[0]!.when.size ? w[0]!.all[0]! : undefined;
        const t = only && known(only);
        const a: Ask | undefined = only?.nil ? (op[2] ? (only.nil === "null" ? "null" : "undefined") : "nullish") : t !== undefined && only?.is === undefined ? { text: t, number: only!.number ?? false } : undefined;
        if (a) return ask(v, a, key);
      }
      return [choice(key)];
    }
    const logic = ts.isBinaryExpression(e) ? e.operatorToken.kind : undefined;
    if (ts.isBinaryExpression(e) && (logic === ts.SyntaxKind.AmpersandAmpersandToken || logic === ts.SyntaxKind.BarBarToken)) {
      // `a && b` holds with both, and fails with `!a` or with `a` and `!b`. The other way around for `||`.
      const isAnd = logic === ts.SyntaxKind.AmpersandAmpersandToken;
      const next = this.meetAll(this.condition(e.left, isAnd), this.condition(e.right, holds));
      return holds === isAnd ? next : [...this.condition(e.left, holds), ...next];
    }
    if (ts.isIdentifier(e)) {
      // `const isNew = !id` asks what `!id` asks, also in a function inside, since both stay as they are.
      const d = this.p.meaning(e).symbol?.valueDeclaration;
      if (d && ts.isVariableDeclaration(d) && ts.isIdentifier(d.name) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const && this.isStable(d.initializer) && !ts.isLiteralExpression(bare(d.initializer))) return this.condition(d.initializer, holds);
    }
    return ask(this.of(e), "true", this.isStable(e) ? this.textOf(e) : this.keyNow(e));
  }

  private isTextOf(e: ts.Expression): boolean { return (this.checker.getNonNullableType(this.checker.getTypeAtLocation(e)).flags & ts.TypeFlags.StringLike) !== 0; }

  /** What `use` says of the list that this is, if the list is written in place, or in the call that is looked at: `more` of `build({ more: ["a"] })`. */
  private written<T>(value: ts.Expression, use: (list: ts.ArrayLiteralExpression) => T): T | undefined {
    const e = bare(value);
    const list = this.list(e);
    if (list) return use(list);
    const way: string[] = [];
    let root = e;
    for (; ts.isPropertyAccessExpression(root); root = bare(root.expression)) way.unshift(root.name.text);
    const s = ts.isIdentifier(root) ? this.p.meaning(root).symbol : undefined;
    const d = s?.valueDeclaration;
    const f = d && ts.isParameter(d) ? d.parent as ts.SignatureDeclaration : undefined;
    const call = f && this.callOf(f);
    if (!s || !d || !f || !call || ts.isJsxOpeningLikeElement(call) || this.eventsOf(s, d, (root as ts.Identifier).text).length) return undefined;
    let at: ts.Expression | undefined = call.arguments?.some(ts.isSpreadElement) ? undefined : call.arguments?.[this.p.parametersOf(f).indexOf(d as ts.ParameterDeclaration)];
    for (const name of way) {
      const o = at && bare(at);
      const m = o && ts.isObjectLiteralExpression(o) && !o.properties.some((x) => ts.isSpreadAssignment(x) || (x.name && ts.isComputedPropertyName(x.name))) ? o.properties.find((x) => x.name && memberName(x.name) === name) : undefined;
      at = m && ts.isPropertyAssignment(m) ? m.initializer : undefined;
    }
    if (!at) return undefined;
    this.calls.delete(f);
    try { return this.written(at, use); } finally { this.calls.set(f, call); }
  }

  /** The text in `x.length`, `x.length > 0` and the like, which asks whether it is empty. A list too. */
  private askedLength(e: ts.Expression): { of: ts.Expression; not: boolean } | undefined {
    const of = (x: ts.Expression): ts.Expression | undefined => {
      const f = bare(x);
      const t = ts.isPropertyAccessExpression(f) && f.name.text === "length" ? this.checker.getNonNullableType(this.checker.getTypeAtLocation(f.expression)) : undefined;
      return t && (t.flags & ts.TypeFlags.StringLike || this.checker.isArrayLikeType(t)) ? (f as ts.PropertyAccessExpression).expression : undefined;
    };
    if (!ts.isBinaryExpression(e)) { const x = of(e); return x && { of: x, not: false }; }
    const x = of(e.left);
    const way = x && `${e.operatorToken.getText()}${bare(e.right).getText()}`;
    return !way ? undefined : /^(>|!==?)0$|^>=1$/.test(way) ? { of: x, not: false } : /^(===?|<=)0$|^<1$/.test(way) ? { of: x, not: true } : undefined;
  }

  /** What can change has one answer at one moment, if no call is in the question. */
  private keyNow(e: ts.Expression): string {
    const asks = (n: ts.Node): boolean => ts.isCallExpression(n) || ts.isNewExpression(n) || ts.isAwaitExpression(n) || !!ts.forEachChild(n, asks);
    return asks(e) ? String(idOf(e)) : `${this.textOf(e)} ${this.momentOf(topOf(e))}`;
  }

  private meetAll(a: readonly When[], b: readonly When[]): When[] { return a.flatMap((x) => b.flatMap((y) => { const w = both(x, y); return w ? [w] : []; })); }

  /** The value, if it is only one. */
  private plain(e: ts.Expression): Value | undefined {
    const all = this.of(e);
    return all.length === 1 && !all[0]!.when.size ? all[0]!.all[0] : undefined;
  }

  private if(cond: ts.Expression, holds: boolean, then: () => Option[]): Option[] {
    const ways = this.condition(cond, holds);
    return ways.length ? this.under([ways], then()) : [];
  }

  /** What holds where a call stands: the conditions around it and `if (!url) return;` before it, each with its ways. Of the functions around its own only what they ask of their
   * parameters. */
  holdsAt(n: ts.Node, top?: ts.Node): When[][] {
    const all: When[][] = [];
    let near = true;
    for (let c = n; !ts.isSourceFile(c) && c !== top; c = c.parent) {
      const up = c.parent;
      const add = (e: ts.Expression, holds: boolean): void => {
        const ways = this.condition(e, holds);
        if (near || ways.every((w) => [...w.values()].every((y) => y.test))) all.push(ways);
      };
      if ((ts.isIfStatement(up) || ts.isConditionalExpression(up)) && c !== (ts.isIfStatement(up) ? up.expression : up.condition)) add(ts.isIfStatement(up) ? up.expression : up.condition, c === (ts.isIfStatement(up) ? up.thenStatement : up.whenTrue));
      if (ts.isBlock(up)) for (const s of up.statements) if (s.pos < c.pos && ts.isIfStatement(s) && !s.elseStatement && leaves(s.thenStatement)) add(s.expression, false);
      if (ts.isFunctionLike(c)) near = false;
    }
    return all;
  }

  /** The same for what a call sends where it stands. Here two guards can ask one thing at two times, and only a value that asks it again is unsure. */
  guarded(at: ts.Node, all: readonly Option[]): Option[] {
    const plain = (w: When): When => new Map([...w].filter(([k]) => !k.startsWith("~")));
    const guards = this.holdsAt(at);
    const asks = new Map(guards.flat().flatMap((w) => [...w].filter(([k]) => k.startsWith("~"))));
    const isAsked = (o: Option): boolean => [...asks].some(([k, c]) => { const mine = o.when.get(k); return mine !== undefined && mine.is !== c.is; });
    return this.under(guards.map((ways) => ways.map(plain)), all.map((o) => (isAsked(o) ? { ...o, when: new Map([...o.when, [unsure, { is: "yes", in: at.getSourceFile() }]]) } : o)));
  }

  under(guards: readonly (readonly When[])[], all: readonly Option[]): Option[] {
    return guards.reduce<Option[]>((now, ways) => this.limit(ways.flatMap((when) => pairs([{ all: [], when }], now, second))), [...all]);
  }

  // ### Expressions

  private find(e: ts.Expression, path: readonly string[]): Option[] {
    if (path.length) {
      if (ts.isObjectLiteralExpression(e)) return this.inObject(e.properties, path);
      if (ts.isArrayLiteralExpression(e)) {
        const i = Number(path[0]);
        const x = Number.isInteger(i) && !e.elements.slice(0, i + 1).some(ts.isSpreadElement) ? e.elements[i] : undefined;
        if (i >= e.elements.length && !e.elements.some(ts.isSpreadElement)) return [one({ nil: path.length > 1 ? "gone" : "undefined" })];
        return x && !ts.isOmittedExpression(x) ? this.of(x, path.slice(1)) : lost();
      }
    } else {
      if (ts.isStringLiteralLike(e)) return [one(text(e.text))];
      if (ts.isNumericLiteral(e)) return [one(text(e.text, { number: true }))];
      if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return [one(text(e.getText(), { is: e.kind === ts.SyntaxKind.TrueKeyword }))];
      if (ts.isTemplateExpression(e)) return e.templateSpans.reduce((now, s, i) => this.limit(concat(i || e.head.text ? concat(now, this.of(s.expression)) : asBase(this.of(s.expression)), [one(text(s.literal.text))])), [one(text(e.head.text))]);
      if (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || isFunctionValue(e) || ts.isRegularExpressionLiteral(e)) return [one(unknown("any", true))];
    }
    if (e.kind === ts.SyntaxKind.NullKeyword) return [one({ nil: path.length ? "gone" : "null" })];
    if (ts.isVoidExpression(e)) return [one({ nil: path.length ? "gone" : "undefined" })];
    if (ts.isConditionalExpression(e)) return [...this.if(e.condition, true, () => this.of(e.whenTrue, path)), ...this.if(e.condition, false, () => this.of(e.whenFalse, path))];
    if (ts.isBinaryExpression(e)) return this.binary(e, path);
    if (ts.isIdentifier(e)) {
      const s = this.p.meaning(e).symbol;
      return e.text === "undefined" && !s ? [one({ nil: path.length ? "gone" : "undefined" })] : s ? this.declared(s, e, path) : lost();
    }
    if (ts.isPropertyAccessExpression(e)) return this.member(e, e.name.text, this.p.meaning(e.name).symbol, path);
    if (ts.isElementAccessExpression(e)) {
      const key = this.plain(e.argumentExpression);
      const word = key && known(key);
      return word === undefined ? this.opaque(e, path) : this.member(e, word, this.checker.getPropertyOfType(this.checker.getTypeAtLocation(e.expression), word), path);
    }
    if (ts.isNewExpression(e)) return path.length ? lost() : this.made(e);
    if (ts.isCallExpression(e)) return this.call(e, path);
    if (ts.isAwaitExpression(e) && ts.isCallExpression(bare(e.expression))) return this.call(bare(e.expression) as ts.CallExpression, path, true);
    return this.opaque(e, path);
  }

  private binary(e: ts.BinaryExpression, path: readonly string[]): Option[] {
    const next = (o: Option): Option[] => pairs([o], this.of(e.right, path), second);
    switch (e.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        // Only with a text on one side it puts texts together.
        return !path.length && this.checker.getTypeAtLocation(e).flags & ts.TypeFlags.StringLike ? concat(ts.isBinaryExpression(bare(e.left)) ? this.of(e.left) : asBase(this.of(e.left)), this.of(e.right)) : this.opaque(e, path);
      case ts.SyntaxKind.BarBarToken: case ts.SyntaxKind.QuestionQuestionToken: {
        const ask = e.operatorToken.kind === ts.SyntaxKind.BarBarToken ? "true" as const : "nullish" as const;
        return this.of(e.left).flatMap((o) => {
          const v = o.all[0]!;
          const is = decided(v, ask);
          const mine = (): Option[] => (path.length ? pairs([o], this.of(e.left, path), second) : [o]);
          if (is !== undefined) return is === (ask === "true") ? mine() : next(o);
          const slot = soleSlot(v);
          if (slot && !slot.or) return this.orElse(v, ask, mine(), next(o));
          // The second can have other parts than the first, so it is not lost.
          return [...mine(), ...pairs(next(o), [{ all: [], when: new Map([only(`${e.left.getText().slice(0, 40)} is ${ask === "nullish" ? "missing" : v.given ? "empty" : "empty or missing"}`, e, ifLoose)]) }], (x) => x)];
        });
      }
      case ts.SyntaxKind.AmpersandAmpersandToken:
        return [...this.if(e.left, true, () => this.of(e.right, path)), ...this.if(e.left, false, () => [one(unknown("any", false))])];
      default: return this.opaque(e, path);
    }
  }

  /** The member of an object that is written in place, from its end, since the last one counts. */
  private inObject(properties: readonly (ts.ObjectLiteralElementLike | ts.JsxAttributeLike)[], path: readonly string[]): Option[] {
    const [name = "", ...rest] = path;
    if (name.startsWith("#")) return lost();
    for (let i = properties.length - 1; i >= 0; i--) {
      const m = properties[i]!;
      if (ts.isSpreadAssignment(m) || ts.isJsxSpreadAttribute(m)) {
        const before = this.inObject(properties.slice(0, i), path);
        return this.of(m.expression, path).flatMap((o) => {
          const v = o.all[0]!;
          if (v.nil) return v.nil === "gone" ? pairs([o], before, second) : [o];
          return soleSlot(v) && !before.every((b) => b.all[0]!.nil === "gone") ? this.orElse(v, "gone", [o], pairs([o], before, second)) : [o];
        });
      }
      if (ts.isJsxAttribute(m)) {
        if (m.name.getText() !== name) continue;
        const v = m.initializer;
        return v && ts.isStringLiteral(v) && !rest.length ? [one(text(v.text))] : v && ts.isJsxExpression(v) && v.expression ? this.of(v.expression, rest) : lost();
      }
      const own = memberName(m.name) ?? (m.name && ts.isStringLiteralLike(m.name) ? m.name.text : undefined);
      if (own === undefined || own.startsWith("[")) return lost();
      if (own !== name) continue;
      if (ts.isPropertyAssignment(m)) return this.of(m.initializer, rest);
      return ts.isShorthandPropertyAssignment(m) ? this.of(m.name, rest) : lost();
    }
    return [one({ nil: "gone" })];
  }

  /** `x ?? "/a"`, `x || "/a"` and `{ method: "GET", ...x }`, where a caller says what `x` is: the second counts only if it gives nothing. */
  orElse(v: Value, ask: "true" | "nullish" | "gone" | "undefined", mine: readonly Option[], next: readonly Option[]): Option[] {
    const slot = soleSlot(v);
    if (!slot || slot.or) return lost();
    const choice = (is: string, instead?: true): Option => ({ all: [], when: new Map([[keyOfAsk(slot, ask), { is, in: slot.param.parent, test: { slot, ask }, ...(instead && { instead }) }]]) });
    const [yes, no] = ask === "true" ? ["yes", "!yes"] : ["!yes", "yes"];
    return [...pairs(mine, [choice(yes!)], (x) => x), ...pairs(next, [choice(no!, true)], (x) => x)];
  }

  private member(e: ts.PropertyAccessExpression | ts.ElementAccessExpression, name: string, s: ts.Symbol | undefined, path: readonly string[]): Option[] {
    // Two objects that both have it: then only the value itself can say more.
    const d = (s?.declarations?.length ?? 0) > 1 ? undefined : s?.valueDeclaration;
    if (d && !this.names.isInside(d)) {
      if (!path.length && name in location && this.names.module(d.getSourceFile()) === "js" && ts.isInterfaceDeclaration(d.parent) && d.parent.name.text === "Location") return [one(text(location[name]!))];
      if (name === "href" && !path.length && this.isAddress(e.expression)) return this.of(e.expression);
      if (!ts.isTypeElement(d) && !ts.isPropertyDeclaration(d)) return this.opaque(e, path);
    }
    if (d && ts.isEnumMember(d)) {
      const v = this.checker.getConstantValue(d);
      return v === undefined || path.length ? this.opaque(e, path) : [one(text(String(v), typeof v === "number" ? { number: true } : {}))];
    }
    if (s && d && ts.isVariableDeclaration(d)) return this.declared(s, e, path); // `users.path` of `import * as users`
    if (d && ts.isPropertyDeclaration(d) && this.names.isInside(d)) return this.field(d, e, path);
    const root = bare(e.expression);
    if (root.kind === ts.SyntaxKind.ThisKeyword || this.checker.getTypeAtLocation(root).flags & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike)) return this.opaque(e, path);
    const all = this.of(root, [name, ...path]);
    return all.length === 1 && all[0]!.all[0]!.is === undefined && all[0]!.all[0]!.bits?.length === 1 && keyOfBit(all[0]!.all[0]!.bits[0]!) === "any" ? this.opaque(e, path) : all;
  }

  /** A field of a class: what it starts with if nobody changes it, or what the constructor puts into it once. */
  private field(d: ts.PropertyDeclaration, e: ts.Expression, path: readonly string[]): Option[] {
    const name = memberName(d.name);
    const c = d.parent;
    if (name === undefined || !ts.isClassLike(c) || this.isRunning(d) || this.isReplaced(d) || this.isFilled(this.checker.getTypeAtLocation(c))) return this.opaque(e, path);
    this.running.add(d);
    try {
      const sets: ts.Expression[] = [];
      for (const n of this.mentions(name)) {
        if (path.length && this.isTakenApart(n, d)) return this.opaque(e, path);
        const x = this.reference(n);
        if (!x || n === d.name) continue;
        const s = this.symbolAt(n);
        if (s ? s.valueDeclaration !== d : !this.isUnknownAccess(n)) continue;
        const w = this.eventAt(x);
        if (!w) continue;
        const up = whole(x).parent;
        const at = ts.isExpressionStatement(up.parent) ? up.parent.parent : undefined;
        if (w.kind === "set" && w.value && at && ts.isBlock(at) && ts.isConstructorDeclaration(at.parent) && at.parent.parent === c && s) sets.push(w.value);
        else if (w.kind === "set" || w.kind === "add" || (path.length && (w.kind === "touch" ? path.length > (w.deep ? 1 : 0) : w.member === undefined || w.member === path[0]))) return this.opaque(e, path);
      }
      if (sets.length + (d.initializer ? 1 : 0) !== 1) return this.opaque(e, path);
      return this.settle(this.of(d.initializer ?? sets[0]!, path));
    } finally { this.running.delete(d); }
  }

  /** `const { opts } = api`, where the code below changes `opts`. */
  private isTakenApart(n: Mention, d: ts.Declaration): boolean {
    const up = n.parent;
    if (!ts.isBindingElement(up) || (up.propertyName ?? up.name) !== n || !ts.isObjectBindingPattern(up.parent)) return false;
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(up.parent));
    const s = this.checker.getPropertyOfType(t, n.text);
    return (s ? s.valueDeclaration === d : this.p.isUnknown(t)) && this.isChangedBy(up.name);
  }

  /** Types of what code writes to without the name of a member: `Object.assign(x, y)` and `x[key] = y`. */
  private fillings: ts.Type[] | undefined;
  /** Whether such code can write to an object of this type. */
  isFilled(owner: ts.Type): boolean {
    if (!this.fillings) {
      const all = this.fillings = [];
      const add = (e: ts.Expression): void => { if (!ts.isObjectLiteralExpression(bare(e))) (all as ts.Type[]).push(this.checker.getNonNullableType(this.checker.getTypeAtLocation(e))); };
      this.mentions(""); // it finds these too
      for (const n of this.byKey) {
        if (ts.isCallExpression(n)) { if (n.arguments[0] && /^(Object\.(assign|definePropert(y|ies)|setPrototypeOf)|Reflect\.(set|defineProperty)|_\.(merge|assign|set|extend|defaults))$/.test(n.expression.getText())) add(n.arguments[0]); }
        else if (this.isWritten(n) && !this.checker.isArrayLikeType(this.checker.getTypeAtLocation(n.expression))) add(n.expression);
      }
    }
    const mine = this.checker.getNonNullableType(owner);
    const isPlain = (t: ts.Type): boolean => this.checker.getPropertiesOfType(t).length === 0;
    return this.fillings.some((t) => this.p.isUnknown(t) || (!isPlain(t) && (this.checker.isTypeAssignableTo(mine, t) || this.checker.isTypeAssignableTo(t, mine))));
  }

  private isAddress(e: ts.Node): boolean {
    const t = this.checker.getTypeAtLocation(e);
    return t.symbol?.name === "URL" && !!t.symbol.declarations?.every((d) => !this.names.isInside(d));
  }

  /** Whether an identifier is one of the runtime, such as `encodeURIComponent`. */
  isGlobal(e: ts.Expression, name: string): boolean {
    const f = bare(e);
    const n = ts.isIdentifier(f) ? f : ts.isPropertyAccessExpression(f) && /^(window|globalThis|self)$/.test(f.expression.getText()) ? f.name : undefined;
    if (!n || !ts.isIdentifier(n) || n.text !== name) return false;
    const s = this.p.meaning(n).symbol;
    return !s || !!s.declarations?.every((d) => !this.names.isInside(d));
  }

  /** `new URL("/users", base)`, as the runtime puts the two together. */
  private made(e: ts.NewExpression): Option[] {
    const [a, b] = e.arguments ?? [];
    if (!this.isGlobal(e.expression, "URL") || !a) return [one(unknown("any", true))];
    return pairs(this.of(a), b ? this.of(b) : [one(missing)], ([x], [y]) => {
      const [first, base] = [known(x!), y!.nil ? undefined : known(y!)];
      const start = x!.bits?.[0];
      if (typeof start === "string" && /^[a-z][a-z\d+.-]*:\/\//i.test(start)) return [x!];
      if (first !== undefined && base !== undefined) {
        try { return [text(new URL(first, base.replaceAll(here, "own.invalid")).href.replace("//own.invalid", "//" + here))]; } catch { return [unknown("any")]; }
      }
      if (base !== undefined && typeof start === "string" && /^\/(?!\/)/.test(start)) {
        const origin = /^[a-z]+:\/\/[^/?#]+/i.exec(base)?.[0];
        return [{ bits: [origin ?? { unknown: "any" }, ...x!.bits!] }];
      }
      // The folder of the base comes first. If that is not known, only a text that begins with `/` still says something.
      return typeof start === "string" && /^\/(?!\/)/.test(start) ? [{ bits: [{ unknown: "any" }, ...x!.bits!] }] : [unknown("any")];
    });
  }

  private call(e: ts.CallExpression, path: readonly string[], awaited = false): Option[] {
    const f = bare(e.expression);
    const [a, b] = e.arguments;
    if (!path.length && !e.arguments.some(ts.isSpreadElement)) {
      const isGiven = (all: Option[]): Option[] => all.map((o) => (o.all[0]!.bits ? { ...o, all: [{ ...o.all[0]!, given: true as const, ...(!o.all[0]!.given && decided(o.all[0]!, "filled") && { full: true as const }) }] } : o));
      if (a && (this.isGlobal(f, "String") || this.isGlobal(f, "encodeURI"))) return isGiven(this.of(a));
      if (a && this.isGlobal(f, "encodeURIComponent")) return this.of(a).map((o) => { const t = known(o.all[0]!); return one(t === undefined ? { ...unknown("part"), given: true } : text(encodeURIComponent(t)), o.when); });
      if (ts.isPropertyAccessExpression(f)) {
        const name = f.name.text;
        const { flags } = this.checker.getTypeAtLocation(f.expression);
        if (this.isPath(f.expression)) return name === "join" ? this.joined(e.arguments) : this.opaque(e);
        if (name === "toString" && !a && (this.isAddress(f.expression) || flags & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike))) return this.of(f.expression);
        if (flags & ts.TypeFlags.StringLike) {
          if (name === "trim") return this.of(f.expression).map((o) => { const t = known(o.all[0]!); return one(t === undefined ? unknown("any") : text(t.trim()), o.when); });
          if (name === "concat") return e.arguments.reduce((now, x) => this.limit(concat(now, this.of(x))), this.of(f.expression));
          if (/^replace(All)?$/.test(name) && a && b) return this.replaced(this.of(f.expression), a, b, name === "replaceAll");
        }
        // A list that is not known can have several parts.
        const by = name === "join" ? (a ? this.plain(a) : text(",")) : undefined;
        const put = by && this.written(f.expression, (l) => l.elements.reduce<Option[]>((now, x, i) => this.limit(i ? concat(concat(now, [one(by)]), this.of(x)) : this.of(x)), [one(text(""))]));
        if (put) return put;
        if (by && (known(by) ?? "/").includes("/") && !ts.isArrayLiteralExpression(bare(f.expression))) return [one({ bits: [{ unknown: "any" }, { unknown: "any" }] })];
        const list = bare(f.expression);
        if (name === "join" && a && ts.isArrayLiteralExpression(list) && !list.elements.some((x) => ts.isSpreadElement(x) || ts.isOmittedExpression(x))) {
          return list.elements.reduce<Option[]>((now, x, i) => this.limit(i ? concat(concat(now, this.of(a)), this.of(x)) : this.of(x)), [one(text(""))]);
        }
      }
    }
    const code = this.oneFunction(f);
    // Without `await` it is a promise.
    if (!code || (!awaited && ts.canHaveModifiers(code) && ts.getModifiers(code)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword))) return this.opaque(e, path);
    if (this.callOf(code)) return lost();
    // With what this call gives most conditions have one answer.
    this.calls.set(code, e);
    try {
      const all = this.through(this.returned(code, path), code, e);
      // Of a function that is not understood the type still says something.
      const isLost = all.every((o) => o.all[0]!.is === undefined && o.all[0]!.bits?.length === 1 && typeof o.all[0]!.bits[0] === "object" && !isSlot(o.all[0]!.bits[0]) && !o.all[0]!.given);
      return isLost ? this.opaque(e, path) : all;
    } finally { this.calls.delete(code); }
  }

  /** The function that a call runs, if the code leaves no doubt: a declared function, a constant that holds one, a member of a constant object or a module, or a method of `this`. */
  oneFunction(callee: ts.Expression): ts.SignatureDeclaration | undefined {
    const f = bare(callee);
    if (isFunctionValue(f)) return f;
    if (ts.isIdentifier(f)) return this.functionAt(this.p.meaning(f).symbol, f.text);
    if (!ts.isPropertyAccessExpression(f)) return undefined;
    const s = this.p.meaning(f.name).symbol;
    const name = f.name.text;
    const root = bare(f.expression);
    const of = ts.isIdentifier(root) ? this.p.meaning(root).symbol : undefined;
    if (of?.declarations?.some(ts.isSourceFile)) return this.functionAt(s, name);
    const withCode = s?.declarations?.filter((d) => this.codeOf(d) !== undefined || !ts.isFunctionLike(d)) ?? [];
    const [d] = withCode;
    if (!s || !d || new Set(withCode.map((x) => this.codeOf(x) ?? x)).size !== 1 || this.isSet(d, name)) return undefined;
    if (ts.isMethodDeclaration(d) && ts.isClassLike(d.parent)) {
      const isOwn = root.kind === ts.SyntaxKind.ThisKeyword || (of?.valueDeclaration !== undefined && ts.isClassLike(of.valueDeclaration));
      return root.kind === ts.SyntaxKind.SuperKeyword || this.isNew(root) || (isOwn && !this.isReplaced(d)) ? this.codeOf(d) : undefined;
    }
    // `const api = { path() {} }` and `export default { path() {} }`
    const holder = ts.isObjectLiteralExpression(d.parent) ? whole(d.parent).parent : undefined;
    const isIt = holder !== undefined && (ts.isVariableDeclaration(holder) || ts.isExportAssignment(holder)) && of?.declarations?.length === 1 && of.declarations[0] === holder &&
      (ts.isExportAssignment(holder) || !this.eventsOf(of, holder, (holder.name as ts.Identifier).text).some((w) => (w.kind === "touch" && !w.deep) || w.kind === "set" || w.kind === "add" || (w.kind === "member" && (w.member === undefined || w.member === name))));
    if (!isIt) return undefined;
    const value = ts.isPropertyAssignment(d) ? bare(d.initializer) : undefined;
    return ts.isMethodDeclaration(d) ? this.codeOf(d) : value && isFunctionValue(value) ? value : ts.isShorthandPropertyAssignment(d) ? this.functionAt(this.p.meaning(d.name).symbol, d.name.text) : undefined;
  }

  private functionAt(s: ts.Symbol | undefined, name: string): ts.SignatureDeclaration | undefined {
    const [d] = s?.declarations ?? [];
    if (!s || !d || !this.names.isInside(d)) return undefined;
    if (s.declarations!.every(ts.isFunctionDeclaration)) {
      const code = s.declarations!.filter((x) => x.body);
      return code.length === 1 && !this.eventsOf(s, d, name).some((w) => w.kind === "set" || w.kind === "add") ? code[0] : undefined;
    }
    if (s.declarations!.length !== 1 || !ts.isVariableDeclaration(d) || !d.initializer || !ts.isIdentifier(d.name)) return undefined;
    const value = bare(d.initializer);
    return isFunctionValue(value) && !this.eventsOf(s, d, name).some((w) => w.kind === "set" || w.kind === "add") ? value : undefined;
  }

  /** `new Api()`, also through a constant. */
  private isNew(e: ts.Expression): boolean {
    if (ts.isNewExpression(e)) return true;
    const d = ts.isIdentifier(e) ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    return !!d && ts.isVariableDeclaration(d) && !!d.initializer && (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) !== 0 && ts.isNewExpression(bare(d.initializer));
  }

  /** Whether some code puts something else into this member. */
  isSet(d: ts.Declaration, name: string): boolean {
    if ((ts.isClassLike(d.parent) || ts.isObjectLiteralExpression(d.parent)) && this.isFilled(this.checker.getTypeAtLocation(d.parent))) return true;
    return this.mentions(name).some((n) => {
      const x = this.reference(n);
      if (!x || n.parent === d) return false;
      const s = this.symbolAt(n);
      if (s ? !s.declarations?.includes(d) : !this.isUnknownAccess(n)) return false;
      // Only `writeAt` finds a new value. `eventAt` would also follow the calls that get it, and for that it asks `isSet` again, without an end.
      return writeAt(whole(x)) !== undefined;
    });
  }

  /** Whether a class below has another member with this name. Then this one does not say what a value has. */
  isReplaced(d: ts.Node): boolean {
    const c = d.parent;
    const name = ts.isClassElement(d) ? memberName(d.name) : undefined;
    if (!ts.isClassLike(c) || name === undefined || ts.getCombinedModifierFlags(d as ts.ClassElement) & ts.ModifierFlags.Private) return false;
    const isBelow = (x: ts.ClassLikeDeclaration, depth = 10): boolean => {
      const up = x.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0]?.expression;
      if (!up) return false;
      const next = this.p.named(bare(up))?.declarations?.find(ts.isClassLike);
      return !next || next === c || (depth > 0 && isBelow(next, depth - 1));
    };
    return this.mentions(name).some((n) => ts.isClassElement(n.parent) && n.parent.name === n && n.parent.parent !== c && ts.isClassLike(n.parent.parent) && isBelow(n.parent.parent));
  }

  /** The place where the code of a declared function is. */
  codeOf(d: ts.Node): ts.SignatureDeclaration | undefined {
    if (ts.isFunctionLike(d) && "body" in d && d.body) return d;
    if (!(ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isConstructorDeclaration(d))) return undefined;
    const s = ts.isConstructorDeclaration(d) ? undefined : d.name && this.checker.getSymbolAtLocation(d.name);
    const own = ts.isConstructorDeclaration(d) ? d.parent.members.find((m) => ts.isConstructorDeclaration(m) && m.body) : s?.declarations?.find((x) => ts.isFunctionLike(x) && "body" in x && x.body);
    return own && ts.isFunctionLike(own) ? own : undefined;
  }

  private isPath(e: ts.Expression): boolean {
    let x = bare(e);
    if (ts.isPropertyAccessExpression(x) && x.name.text === "posix") x = bare(x.expression);
    const local = ts.isIdentifier(x) ? this.p.meaning(x).local : undefined;
    let up: ts.Node | undefined = local;
    while (up && !ts.isImportDeclaration(up) && !ts.isSourceFile(up)) up = up.parent;
    return !!up && ts.isImportDeclaration(up) && ts.isStringLiteral(up.moduleSpecifier) && /^(node:)?path(\/posix)?$|^path-browserify$/.test(up.moduleSpecifier.text);
  }

  /** `path.join` puts one `/` between its parts, whatever they have. An empty one counts for nothing, and only the caller of a function can know that. */
  private joined(parts: readonly ts.Expression[]): Option[] {
    return parts.reduce<Option[]>((now, x) => this.limit(pairs(now, this.of(x), ([l], [r]) => [{ bits: !l!.bits?.length ? piece(r) : !piece(r).length ? l!.bits : [...l!.bits, slash, ...piece(r)] }])), [one(text(""))]);
  }

  /** `x.replace("{id}", id)`, and `/:id/g` in place of the text. All of `x` has to be known, but for an unknown start, if each place is replaced and none can lie across its end. */
  private replaced(own: readonly Option[], what: ts.Expression, by: ts.Expression, all: boolean): Option[] {
    const e = bare(what);
    const literal = ts.isRegularExpressionLiteral(e) ? /^\/((?:[\w:{}<>@-]|\\[/{}.:$])+)\/([gi]*)$/.exec(e.text) : undefined;
    const word = literal ? literal[1]!.replace(/\\(.)/g, "$1") : ts.isRegularExpressionLiteral(e) ? undefined : ((v) => v && known(v))(this.plain(e));
    if (!word || isFunctionValue(bare(by))) return lost();
    const each = literal ? literal[2]!.includes("g") : all;
    const fold = (x: string): string => (literal?.[2]!.includes("i") ? x.toLowerCase() : x);
    return pairs(own, this.of(by), ([x], [y]) => {
      const bits = piece(x);
      const rest = bits.slice(typeof bits[0] === "string" ? 0 : 1);
      const t = known({ bits: rest });
      const start = rest.length === bits.length ? undefined : bits[0]!;
      const isAcross = start !== undefined && [...word].some((_, i) => i > 0 && fold(t ?? "").startsWith(fold(word.slice(i))));
      // `$&` in the new text means the old one.
      if (t === undefined || (start !== undefined && (!each || isAcross)) || piece(y).some((b) => typeof b === "string" && b.includes("$"))) return [unknown("any")];
      const out: Bit[] = start === undefined ? [] : [start];
      let left = t;
      for (let i; (i = fold(left).indexOf(fold(word))) >= 0;) {
        out.push(left.slice(0, i), ...piece(y));
        left = left.slice(i + word.length);
        if (!each) break;
      }
      return [{ bits: [...out, left].filter((b) => b !== "") }];
    });
  }

  // ### Functions

  /** What this function returns. Its parameters are pieces of it. Only `return` and `if` are understood, and no loop, `switch` or `try` around a `return`. */
  returned(f: ts.SignatureDeclaration, path: readonly string[]): Option[] {
    if (this.isRunning(f) || !("body" in f) || !f.body || ("asteriskToken" in f && f.asteriskToken)) return lost();
    const body = f.body as ts.ConciseBody;
    this.running.add(f);
    try {
      if (!ts.isBlock(body)) return this.of(body, path);
      let isPlain = true;
      const out: Option[] = [];
      const visit = (n: ts.Node, isOdd: boolean): void => {
        if (ts.isFunctionLike(n) || ts.isClassLike(n)) return;
        if (ts.isReturnStatement(n)) {
          if (isOdd) isPlain = false;
          out.push(...this.under(this.holdsAt(n, body), n.expression ? this.of(n.expression, path) : [one(missing)]));
        }
        ts.forEachChild(n, (c) => visit(c, isOdd || ts.isIterationStatement(n, false) || ts.isSwitchStatement(n) || ts.isTryStatement(n) || ts.isLabeledStatement(n)));
      };
      visit(body, false);
      const end = body.statements.at(-1);
      if (!end || !leaves(end)) {
        const last = end && ts.isIfStatement(end) && !end.elseStatement && leaves(end.thenStatement) ? [this.condition(end.expression, false)] : [];
        out.push(...this.under([...(end ? this.holdsAt(end, body) : []), ...last], [one(missing)]));
      }
      return isPlain ? this.limit(out) : lost();
    } finally { this.running.delete(f); }
  }

  /** Put what a call hands over in the place of the parameters of `f`. */
  through(options: readonly Option[], f: ts.SignatureDeclaration, call: Call): Option[] {
    const given = new Map<string, Option[]>();
    const get = (s: Slot): Option[] => {
      const k = withOr(s);
      let all = given.get(k);
      if (!all) given.set(k, (all = this.argument(f, call, s)));
      return all;
    };
    const out: Option[] = [];
    for (const o of options) {
      const slots = new Map<string, Slot>();
      const want = (s: Slot): void => { if (s.param.parent === f) slots.set(withOr(s), s); };
      for (const v of o.all) for (const b of v.bits ?? []) if (isSlot(b)) want(b);
      for (const c of o.when.values()) if (c.test) want(c.test.slot);
      const order = [...slots.keys()];
      // A parameter that stands in two places is the same in both.
      let picks: Option[] = [{ all: [], when: always }];
      for (const s of slots.values()) picks = pairs(picks, get(s), (x, y) => [...x, ...y]);
      if (picks.length > most * 4) return [{ all: o.all.map(() => unknown("any")), when: always }];
      for (const pick of picks) {
        const at = (s: Slot): Value => pick.all[order.indexOf(withOr(s))]!;
        const when = new Map<string, Choice>();
        const none = new Set<string>();
        let fits = true;
        for (const [k, c] of o.when) {
          if (c.test?.slot.param.parent === f) {
            const { ask } = c.test;
            const v = at(c.test.slot);
            const is = decided(v, ask);
            const slot = soleSlot(v);
            if (is !== undefined) { if (is !== (c.is === "yes")) fits = false; continue; }
            if (v.given && asksEmpty(ask, c.is === "yes")) { when.set(...only(`${nameOfSlot(c.test.slot)} is empty`, f)); none.add(keyOfSlot(c.test.slot)); continue; }
            // The caller has it from its own caller, so the question goes on to that one.
            if (!slot || slot.or) { if (c.instead) when.set(...only(`${nameOfSlot(c.test.slot)} is ${ask === "true" ? "empty or missing" : "missing"}`, f, ifLoose)); continue; }
            const next: Choice = { ...c, in: slot.param.parent, test: { slot, ask } };
            const key = keyOfAsk(slot, ask);
            const now = when.has(key) ? meet(when.get(key)!, next) : next;
            if (now) when.set(key, now);
            else fits = false;
          } else if (!within(c.in, f)) when.set(k, c);
        }
        const all = fits ? both(when, pick.when) : undefined;
        if (all) out.push({ all: o.all.map((v) => put(v, f, (x) => (none.has(keyOfSlot(x)) ? text("") : at(x)))), when: all });
      }
    }
    return this.limit(out);
  }

  /** What a call gives to this parameter, or to the member below it. `undefined` takes the default, and `null` does not. */
  private argument(f: ts.SignatureDeclaration, call: Call, s: Slot): Option[] {
    const i = this.p.parametersOf(f).indexOf(s.param);
    if (i < 0 || s.param.dotDotDotToken) return lost();
    const own = s.path.length || !s.param.initializer ? s.or ?? [] : [s.param.initializer, ...(s.or ?? [])];
    const or = (all: readonly Option[], by = own): Option[] => {
      const [first, ...more] = by;
      if (!first) return [...all];
      return or(all.flatMap((o) => {
        const v = o.all[0]!;
        const slot = soleSlot(v);
        if (isUndefined(v)) return pairs([o], this.of(first), second);
        return slot ? [{ ...o, all: [{ bits: [{ ...slot, or: [...(slot.or ?? []), first] }] }] }] : [o];
      }), more);
    };
    if (ts.isJsxOpeningLikeElement(call)) return i || !s.path.length ? lost() : or(this.inObject(call.attributes.properties, s.path));
    if (this.isEach(f, call) && !(i === 0 && this.listOf(f, call as ts.CallExpression))) return this.ofSlot(s);
    const list = ts.isCallExpression(call) && i === 0 ? this.listOf(f, call) : undefined;
    if (list) return or(this.each(list, call, s.path));
    const key = this.keyFor(call);
    // Version 1 gives each of a list, and version 2 the list.
    if (key) return !i ? or(this.key(key, s.path)) : this.isListKey(key) ? lost() : or([one({ nil: s.path.length ? "gone" : "undefined" })]);
    const args = call.arguments ?? [];
    if (args.slice(0, i + 1).some(ts.isSpreadElement)) return lost();
    const a = args[i];
    if (s.path.length && s.param.initializer) {
      // `f({ url } = {})`: whether the default is taken depends on all of the argument.
      const all = a ? this.of(a) : [one(missing)];
      return all.every((o) => isUndefined(o.all[0]!)) ? or(this.of(s.param.initializer, s.path)) : all.every((o) => decided(o.all[0]!, "undefined") === false) ? or(this.of(a!, s.path)) : lost();
    }
    return or(a ? this.of(a, s.path) : [one({ nil: s.path.length ? "gone" : "undefined" })]);
  }

  private isListKey(e: ts.Expression): boolean {
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(e));
    return (t.isUnion() ? t.types : [t]).some((x) => this.p.isUnknown(x) || this.checker.isArrayLikeType(x) || x.getCallSignatures().some((c) => this.checker.isArrayLikeType(this.checker.getNonNullableType(c.getReturnType()))));
  }

  /** What a function gets for the key of `useSWR(key, f)`. The first of a list is the address. Without a key nothing is called. */
  key(e: ts.Expression, path: readonly string[] = []): Option[] {
    const f = this.p.isCallable(e) ? this.oneFunction(e) : undefined;
    if (!f && this.p.isCallable(e)) return lost();
    const sig = f && this.checker.getSignatureFromDeclaration(f);
    const t = this.checker.getNonNullableType(sig ? this.checker.getReturnTypeOfSignature(sig) : this.checker.getTypeAtLocation(e));
    const isList = (t.isUnion() ? t.types : [t]).some((x) => this.checker.isArrayLikeType(x));
    const way = isList && !path.length ? ["0"] : path;
    const at = (x: readonly string[]): Option[] => (f ? this.settle(this.returned(f, x), e) : this.of(e, x));
    const isThere = (o: Option): boolean => decided(o.all[0]!, "true") !== false;
    // Without a key there is no call, also where a member of it is asked for.
    return way.length ? pairs(at([]).filter(isThere), at(way), second).filter((o) => path.length > 0 || isThere(o)) : at([]).filter(isThere);
  }

  /** `[a, b].map((x) => …)`: the list that is written there, if `f` gets each of it. */
  listOf(f: ts.Node, call: ts.CallExpression): ts.ArrayLiteralExpression | undefined {
    const by = bare(call.expression);
    if (!call.arguments[0] || bare(call.arguments[0]) !== f || !ts.isPropertyAccessExpression(by) || !/^(map|forEach|filter|flatMap)$/.test(by.name.text)) return undefined;
    return this.list(by.expression);
  }

  /** `all.map((x) => …)`, also of a list that is not known. */
  isEach(f: ts.Node, call: ts.Node): boolean {
    if (!ts.isCallExpression(call) || !call.arguments[0] || bare(call.arguments[0]) !== f) return false;
    const by = bare(call.expression);
    return ts.isPropertyAccessExpression(by) && /^(map|forEach|filter|flatMap)$/.test(by.name.text) && this.checker.isArrayLikeType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(by.expression)));
  }

  private list(value: ts.Expression): ts.ArrayLiteralExpression | undefined {
    let e = bare(value);
    const s = ts.isIdentifier(e) ? this.p.meaning(e).symbol : undefined;
    const d = s?.valueDeclaration;
    if (s && d && ts.isVariableDeclaration(d) && d.initializer && ts.isIdentifier(d.name) && !this.eventsOf(s, d, d.name.text).length) e = bare(d.initializer);
    return ts.isArrayLiteralExpression(e) && !e.elements.some((x) => ts.isSpreadElement(x) || ts.isOmittedExpression(x)) ? e : undefined;
  }

  /** Each of a list, one at a time. */
  private each(list: ts.ArrayLiteralExpression, by: ts.Node, path: readonly string[]): Option[] {
    return list.elements.flatMap((x, i) => pairs(this.of(x, path), [{ all: [], when: new Map([[`each ${idOf(by)}`, { is: String(i), in: functionOf(by) }]]) }], (y) => y));
  }

  // ### Variables

  private declared(s: ts.Symbol, use: ts.Expression, path: readonly string[]): Option[] {
    const d = s.valueDeclaration;
    if (!d || !this.names.isInside(d) || s.declarations?.length !== 1) return this.opaque(use, path);
    if (ts.isVariableDeclaration(d) && ts.isIdentifier(d.name)) {
      const loop = d.parent.parent;
      const list = ts.isForOfStatement(loop) ? this.list(loop.expression) : undefined;
      if (ts.isForOfStatement(loop) || ts.isForInStatement(loop) || ts.isCatchClause(d.parent)) return list && !this.eventsOf(s, d, d.name.text).length ? this.each(list, loop, path) : this.opaque(use, path);
      if (!d.initializer && ts.getCombinedModifierFlags(d) & ts.ModifierFlags.Ambient) return this.opaque(use, path);
      return this.changed(s, d, d.name.text, use, path, () => (d.initializer ? this.of(d.initializer, path) : [one(missing)]));
    }
    if (ts.isParameter(d) && ts.isIdentifier(d.name)) return this.changed(s, d, d.name.text, use, path, () => (d.dotDotDotToken ? undefined : this.parameter({ param: d, path })));
    if (ts.isBindingElement(d) && ts.isIdentifier(d.name)) return this.changed(s, d, d.name.text, use, path, () => this.bound(d, path));
    return this.opaque(use, path);
  }

  /** A parameter: what the call that is looked at gives, or a piece that waits for a caller. */
  private parameter(s: Slot): Option[] {
    const f = s.param.parent as ts.SignatureDeclaration;
    const call = this.callOf(f);
    if (!call) return [one({ bits: [s] })];
    // What the call gives stands in the code around it.
    this.calls.delete(f);
    try { return this.argument(f, call, s); } finally { this.calls.set(f, call); }
  }

  /** `{ a: { b = "x" } }` of a parameter or of an expression, and `...rest`, which has what no other name took. */
  private bound(d: ts.BindingElement, path: readonly string[]): Option[] | undefined {
    const way: string[] = [];
    if (d.dotDotDotToken) {
      const [next] = path;
      if (next === undefined || !ts.isObjectBindingPattern(d.parent)) return undefined;
      const taken = d.parent.elements.filter((x) => x !== d).map((x) => memberName(x.propertyName ?? x.name));
      if (taken.includes(undefined)) return undefined;
      if (taken.includes(next)) return [one(missing)];
    }
    let n: ts.Node = d;
    while (ts.isBindingElement(n)) {
      const pattern: ts.BindingPattern = n.parent;
      const key = ts.isArrayBindingPattern(pattern) ? String(pattern.elements.indexOf(n)) : memberName(n.propertyName ?? n.name);
      if (!(n === d && d.dotDotDotToken)) {
        if (n.dotDotDotToken || key === undefined || key.startsWith("[") || (n !== d && n.initializer)) return undefined;
        way.unshift(key);
      }
      n = pattern.parent;
    }
    if (path.length && d.initializer) return undefined;
    if (ts.isParameter(n)) return n.dotDotDotToken ? undefined : this.parameter({ param: n, path: [...way, ...path], ...(d.initializer && { or: [d.initializer] }) });
    if (!ts.isVariableDeclaration(n) || !n.initializer) return undefined;
    return this.of(n.initializer, [...way, ...path]).flatMap((o) => {
      const v = o.all[0]!;
      const slot = soleSlot(v);
      if (!d.initializer) return [o];
      if (isUndefined(v)) return pairs([o], this.of(d.initializer, path), second);
      return slot ? [{ ...o, all: [{ bits: [{ ...slot, or: [...(slot.or ?? []), d.initializer] }] }] }] : [o];
    });
  }

  /** The expression that a name stands in: `x` or `a.x`, or nothing if it declares something or stands in a type or an import. */
  reference(n: Mention): ts.Expression | undefined {
    const up = n.parent;
    if (ts.isPropertyAccessExpression(up) && up.name === n) return up;
    if (ts.isElementAccessExpression(up) && up.argumentExpression === n) return up;
    if (!ts.isIdentifier(n)) return undefined;
    if (ts.isShorthandPropertyAssignment(up)) return n;
    if (ts.isImportSpecifier(up) || ts.isExportSpecifier(up) || ts.isImportClause(up) || ts.isNamespaceImport(up)) return undefined;
    if ("name" in up && up.name === n) return undefined;
    if (ts.isBindingElement(up) && up.propertyName === n) return undefined;
    for (let t: ts.Node = up; ts.isTypeNode(t) || ts.isQualifiedName(t); t = t.parent) if (!ts.isExpressionWithTypeArguments(t)) return undefined;
    return n;
  }

  /** What a mention names. */
  symbolAt(n: Mention): ts.Symbol | undefined {
    if (ts.isIdentifier(n)) return this.p.meaning(n).symbol;
    return ts.isElementAccessExpression(n.parent) ? this.checker.getPropertyOfType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(n.parent.expression)), n.text) : undefined;
  }

  /** `x.name` where nothing is known of `x`. */
  isUnknownAccess(n: Mention): boolean {
    const up = n.parent;
    return (ts.isPropertyAccessExpression(up) || ts.isElementAccessExpression(up)) && this.p.isUnknown(this.checker.getTypeAtLocation(up.expression));
  }

  /** Whether something is put into this place. */
  isWritten(x: ts.Expression): boolean { return writeAt(whole(x)) !== undefined; }

  /** The member of `x` that is changed here, `?` if that is not known, and nothing if it is only read. */
  changeOf(x: ts.Expression): string | undefined { const w = this.eventAt(x); return w && (w.kind === "member" ? w.member ?? "?" : "?"); }

  /** What happens to `x` where it stands. Nothing if it is only read. */
  private eventAt(x: ts.Expression): Event | undefined {
    const n = whole(x);
    const up = n.parent;
    const set = writeAt(n);
    if (set) return set;
    if ((ts.isPropertyAccessExpression(up) || ts.isElementAccessExpression(up)) && up.expression === n) {
      const key = ts.isPropertyAccessExpression(up) ? up.name.text : ts.isStringLiteralLike(up.argumentExpression) ? up.argumentExpression.text : undefined;
      const access = whole(up);
      if (ts.isCallExpression(access.parent) && access.parent.expression === access) {
        return this.isObject(n) || this.isAddress(n) ? this.calledOn(access.parent, key) : undefined;
      }
      const below = this.eventAt(up);
      if (!below) return undefined;
      const value = below.kind === "set" ? below.value : undefined;
      const member = key === "length" ? undefined : key;
      return { node: below.node, kind: "member", member, ...(value && member !== undefined && { value }) };
    }
    // The syntax says it for most, and a type takes longer.
    const reads = ts.isTypeOfExpression(up) || ts.isPrefixUnaryExpression(up) || ts.isIfStatement(up) || ts.isExpressionStatement(up) ||
      ts.isTemplateSpan(up) || (ts.isConditionalExpression(up) && up.condition === n) || (ts.isBinaryExpression(up) && !/^(=|\|\||\?\?|&&|,)$/.test(up.operatorToken.getText())) || ts.isExpressionWithTypeArguments(up);
    if (reads || !this.isObject(n)) return undefined;
    if (ts.isCallExpression(up) || ts.isNewExpression(up)) {
      if (up.expression === n || looks.test(up.expression.getText()) || this.isClient(up)) return undefined;
      const by = up.expression.getText();
      if (gives.test(by)) return this.given(up, by !== "Object.freeze");
      return ts.isCallExpression(up) && this.isOnlyRead(up, n) ? undefined : { node: up, kind: "touch" };
    }
    // `x || {}` gives it on.
    if ((ts.isBinaryExpression(up) && /^(\|\||\?\?|&&|,)$/.test(up.operatorToken.getText())) || (ts.isConditionalExpression(up) && up.condition !== n)) {
      const w = this.eventAt(up);
      return w && { node: w.node, kind: "touch" }; // or it happens to the other one
    }
    // `useEffect(f, [x])` only compares it.
    if (ts.isArrayLiteralExpression(up) && ts.isCallExpression(up.parent) && looks.test(up.parent.expression.getText())) return undefined;
    if (ts.isVariableDeclaration(up)) return this.isChangedBy(up.name) ? { node: up, kind: "touch", ...(!ts.isIdentifier(up.name) && { deep: true }) } : undefined;
    // A copy has the same objects below it.
    if (ts.isSpreadAssignment(up) || ts.isSpreadElement(up)) return this.hasObjects(n) ? this.given(up.parent, true) : undefined;
    if (ts.isJsxSpreadAttribute(up)) return this.hasObjects(n) ? { node: up, kind: "touch", deep: true } : undefined;
    if (ts.isForOfStatement(up) && up.expression === n) return ts.isVariableDeclarationList(up.initializer) && !up.initializer.declarations.some((d) => this.isChangedBy(d.name)) ? undefined : { node: up, kind: "touch", deep: true };
    return { node: up, kind: "touch" };
  }

  /** What happens to an object through a call of its method: by the method, by a function that it hands its parts to, or by who gets the result. */
  private calledOn(call: ts.CallExpression, key: string | undefined): Event | undefined {
    const touch: Event = { node: call, kind: "touch" };
    const d = this.checker.getResolvedSignature(call)?.declaration;
    if (!d || this.names.isInside(d) || key === undefined || mutates.test(key)) return touch;
    if (this.names.module(d.getSourceFile()) !== "js") return undefined;
    for (const a of call.arguments) {
      const f = bare(a);
      if (isFunctionValue(f)) { if (f.parameters.some((x) => this.isChangedBy(x.name)) || /\barguments\b/.test(f.getText())) return { ...touch, deep: true }; }
      else if (this.p.isCallable(f) && !/^(String|Number|Boolean|encodeURIComponent)$/.test(f.getText())) return touch;
    }
    // Of these the result has only what the function gave back.
    return /^(map|flatMap|forEach|reduce|reduceRight|then|catch)$/.test(key) ? undefined : this.given(call, true);
  }

  /** What happens to an object by who gets this value, which has it or parts of it. */
  private given(value: ts.Expression | ts.Node, deep: boolean): Event | undefined {
    if (ts.isJsxAttributes(value)) return { node: value, kind: "touch", ...(deep && { deep: true }) };
    const w = this.eventAt(value as ts.Expression);
    return w && { node: w.node, kind: "touch", ...(deep && { deep: true }) };
  }

  /** Whether a function of the repository only reads what it gets here. */
  private isOnlyRead(call: ts.CallExpression, a: ts.Node): boolean {
    const f = this.oneFunction(call.expression);
    const i = call.arguments.findIndex((x) => x === a);
    if (!f || i < 0 || call.arguments.slice(0, i).some(ts.isSpreadElement) || /\barguments\b/.test(f.getText())) return false;
    const by = this.p.parametersOf(f)[i];
    return by === undefined ? !this.p.parametersOf(f).some((x) => x.dotDotDotToken) : !by.dotDotDotToken && !this.isChangedBy(by.name);
  }

  /** Whether the code changes what one of these names has, or hands it to somebody who can. */
  private isChangedBy(name: ts.BindingName): boolean {
    if (!ts.isIdentifier(name)) return name.elements.some((x) => !ts.isOmittedExpression(x) && this.isChangedBy(x.name));
    const s = this.isObject(name) ? this.checker.getSymbolAtLocation(name) : undefined;
    return s !== undefined && this.eventsOf(s, name.parent as ts.Declaration, name.text).length > 0;
  }

  /** Whether a copy of this can share something with it. */
  private hasObjects(n: ts.Node): boolean {
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(n));
    if (this.p.isUnknown(t) || t.isUnion() || t.getStringIndexType() || t.getNumberIndexType()) return true;
    return this.checker.getPropertiesOfType(t).some((m) => {
      const own = this.checker.getNonNullableType(this.checker.getTypeOfSymbol(m));
      return (own.isUnion() ? own.types : [own]).some((x) => !(x.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.Null | ts.TypeFlags.Undefined)));
    });
  }

  /** Whether somebody who has this value can change something in it. */
  private isObject(n: ts.Node): boolean {
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(n));
    return (t.isUnion() ? t.types : [t]).some((x) => (x.flags & (ts.TypeFlags.Object | ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.Intersection | ts.TypeFlags.TypeParameter | ts.TypeFlags.NonPrimitive)) !== 0);
  }

  /** All that happens to a variable, in the order of the code. */
  private eventsOf(s: ts.Symbol, d: ts.Declaration, name: string): readonly Event[] {
    const known = this.events.get(s);
    if (known) return known;
    // Two functions that hand it to each other: nobody follows that.
    if (this.asked.has(s)) return [{ node: d, kind: "touch" }];
    this.asked.add(s);
    const all: Event[] = [];
    let scope: ts.Node = d;
    while (!ts.isSourceFile(scope) && !ts.isFunctionLike(scope)) scope = scope.parent;
    const words = ts.isSourceFile(scope) ? [name, ...this.otherNames(d, name)] : [name];
    for (const w of words) for (const n of ts.isSourceFile(scope) ? this.mentions(w) : this.mentionsIn(w, scope)) {
      if (this.symbolAt(n) !== s) continue;
      if (ts.isExportAssignment(n.parent)) continue; // each import of it is looked at
      const x = this.reference(n);
      const e = x && this.eventAt(x);
      // `x = x || {}` hands it to itself.
      if (e && !(e.kind === "touch" && ts.isBinaryExpression(e.node) && ts.isIdentifier(e.node.left) && this.symbolAt(e.node.left) === s)) all.push(e);
    }
    this.asked.delete(s);
    this.events.set(s, all);
    return all;
  }

  /** What a variable has at this place. It has its start, unless something can have happened to it before. Then only the last change counts, if it surely ran: a statement of its own in a
   * block around this place. */
  private changed(s: ts.Symbol, d: ts.VariableDeclaration | ts.ParameterDeclaration | ts.BindingElement, name: string, use: ts.Expression, path: readonly string[], first: () => Option[] | undefined): Option[] {
    const isUrl = !path.length && this.isAddress(use);
    const isFixed = path.length < 2 && ts.isVariableDeclaration(d) && !!d.initializer && (/^Object\.freeze\(/.test(d.initializer.getText()) || (ts.isAsExpression(d.initializer) && d.initializer.type.getText() === "const"));
    const home = functionOf(d);
    const events = this.eventsOf(s, d, name).filter((w) => !within(use, w.node) && (w.kind === "set" || w.kind === "add" ||
      ((path.length > 0 || isUrl) && !isFixed && (w.kind === "touch" ? isUrl || path.length > (w.deep ? 1 : 0) : w.member === undefined || (isUrl ? !/^(search|hash|searchParams)$/.test(w.member) : w.member === path[0])))));
    if (ts.isFunctionLike(home) && ts.isParameter(d) && /\barguments\b/.test(home.getText())) return this.opaque(use, path);
    // A URL that got a query has it at its end, so what is put behind it is a part of that.
    const hasQuery = isUrl && this.eventsOf(s, d, name).some((w) => /^(search|hash|searchParams)$/.test(w.member ?? ""));
    const start = (): Option[] => { const all = first() ?? this.opaque(use, path); return hasQuery ? concat(all, [one({ bits: ["?", { unknown: "any" }] })]) : all; };
    if (!events.length) return start();
    // Code in a function inside runs later than where it stands, so all has to have happened before that function is made.
    let anchor: ts.Node = use;
    for (let f = functionOf(use); f !== home; f = functionOf(f)) {
      if (ts.isSourceFile(f)) return this.opaque(use, path);
      if (!isFunctionValue(f)) return this.opaque(use, path);
      anchor = f;
    }
    const isLater = (w: Event): boolean => w.node.pos > anchor.pos;
    // An object that goes on from here is read at another time, and each change after this place can come before that. And one that another name has too can be changed there.
    const isInner = path.length > 0;
    if (isInner && !this.isReadHere(use, path.length) && events.some(isLater)) return this.opaque(use, path);
    if (isInner && events.some((w) => w.kind === "member") && !(ts.isVariableDeclaration(d) && [d.initializer, ...events.map((w) => (w.kind === "set" ? w.value : undefined))].every((e) => !e || isFresh(e)))) return this.opaque(use, path);
    if (events.some((w) => functionOf(w.node) !== home || (isLater(w) && anchor !== use) || (loopOf(w.node, d) !== undefined && within(anchor, loopOf(w.node, d)!)))) return this.opaque(use, path);
    let now: Option[] | undefined;
    for (const w of events) {
      if (isLater(w)) continue;
      const at = whole(w.node).parent;
      const guards = ts.isExpressionStatement(at) ? this.guardsOf(at, anchor) : undefined;
      if (!guards || !w.value || isUrl) { now = lost(); continue; }
      const before = now;
      const value = w.kind === "add" ? concat(before ?? start(), this.of(w.value)) : this.of(w.value, w.kind === "member" ? path.slice(1) : path);
      now = guards.length ? this.limit([...this.under(guards.map((g) => this.condition(g.cond, g.holds)), value), ...this.under([this.failsOf(guards)], before ?? start())]) : value;
    }
    return now ?? start();
  }

  /** The conditions under which a statement runs before this place does, from the outside. Nothing if more than `if` decides that. */
  private guardsOf(statement: ts.Statement, place: ts.Node): { cond: ts.Expression; holds: boolean }[] | undefined {
    const all: { cond: ts.Expression; holds: boolean }[] = [];
    for (let n: ts.Node = statement; ; n = n.parent) {
      const up = n.parent;
      if (ts.isSourceFile(up) || (ts.isBlock(up) && within(place, up))) return all;
      if (ts.isIfStatement(up) && n !== up.expression) all.unshift({ cond: up.expression, holds: n === up.thenStatement });
      else if (!ts.isBlock(up) || !(ts.isBlock(up.parent) || ts.isIfStatement(up.parent) || ts.isSourceFile(up.parent))) return undefined;
      // Code before it that leaves the block does not come to the place either, since no `try` and no label stands between the two.
    }
  }

  /** The ways in which not all of these hold: the first does not, or it does and the next does not. */
  private failsOf(guards: readonly { cond: ts.Expression; holds: boolean }[]): When[] {
    const [first, ...rest] = guards;
    return first ? [...this.condition(first.cond, !first.holds), ...this.meetAll(this.condition(first.cond, first.holds), this.failsOf(rest))] : [];
  }

  /** Whether the member that `path` names is taken out right here: `o.u`, `const { u } = o`, `{ ...o }`, or what a client gets. */
  private isReadHere(use: ts.Expression, deep: number): boolean {
    let n = whole(use);
    for (; (ts.isPropertyAccessExpression(n.parent) || ts.isElementAccessExpression(n.parent)) && n.parent.expression === n; n = whole(n.parent)) deep--;
    const up = n.parent;
    return deep <= 0 || (deep === 1 && (ts.isSpreadAssignment(up) || (ts.isVariableDeclaration(up) && !ts.isIdentifier(up.name)))) || ((ts.isCallExpression(up) || ts.isNewExpression(up)) && up.expression !== n && this.isClient(up));
  }

  // ### Files

  private found: Map<string, Mention[]> | undefined;
  /** Each `x[key]`, and each call of `Object` and the like, which can take or put a member without its name. `mentions` finds them. */
  readonly byKey: (ts.ElementAccessExpression | ts.CallExpression)[] = [];

  /** Each place where the code of the repository writes this name. */
  mentions(name: string): readonly Mention[] {
    if (!this.found) {
      const all = this.found = new Map<string, Mention[]>();
      const visit = (n: ts.Node): void => {
        if (ts.isElementAccessExpression(n) ? !ts.isStringLiteralLike(n.argumentExpression) : ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ts.isIdentifier(n.expression.expression) && /^(Object|Reflect|_)$/.test(n.expression.expression.text)) this.byKey.push(n as ts.ElementAccessExpression | ts.CallExpression);
        if ((ts.isIdentifier(n) || ts.isStringLiteralLike(n)) && n.text) { const l = all.get(n.text); if (l) l.push(n); else all.set(n.text, [n]); }
        ts.forEachChild(n, visit);
      };
      for (const sf of this.p.program.getSourceFiles()) if (!sf.isDeclarationFile && this.names.inside(sf.fileName) !== undefined) visit(sf);
    }
    return this.found.get(name) ?? [];
  }

  /** Those inside of a function. They stand in the order of the code. */
  private mentionsIn(name: string, scope: ts.Node): readonly Mention[] {
    const all = this.mentions(name);
    const sf = scope.getSourceFile();
    let own = this.byFile.get(name);
    if (!own) {
      this.byFile.set(name, (own = new Map()));
      for (const [i, n] of all.entries()) { const f = n.getSourceFile(); if (!own.has(f)) own.set(f, i); }
    }
    const out: Mention[] = [];
    for (let i = own.get(sf) ?? all.length; i < all.length && all[i]!.pos < scope.end && all[i]!.getSourceFile() === sf; i++) if (all[i]!.pos >= scope.pos) out.push(all[i]!);
    return out;
  }
  private readonly byFile = new Map<string, Map<ts.SourceFile, number>>();

  /** Other names of what is exported: `b` for `import { a as b }`, each name of a default import, and `default` itself, as in `(await import("./a")).default`. */
  otherNames(d: ts.Node, name: string): string[] {
    if (!this.others) {
      this.others = new Map();
      for (const [word, ids] of this.imported()) for (const x of new Set(ids.flatMap((id) => this.p.meaning(id).symbol?.declarations ?? []))) this.others.set(x, [...(this.others.get(x) ?? []), word]);
    }
    const all = (this.others.get(d) ?? []).filter((word) => word !== name);
    const isDefault = (ts.getCombinedModifierFlags(d as ts.Declaration) & ts.ModifierFlags.Default) !== 0 ||
      d.getSourceFile().statements.some((x) => ts.isExportAssignment(x) && ts.isIdentifier(bare(x.expression)) && this.p.meaning(bare(x.expression) as ts.Identifier).symbol?.declarations?.includes(d as ts.Declaration));
    if (isDefault && name !== "default" && !all.includes("default")) all.push("default");
    return all;
  }

  private others: Map<ts.Node, string[]> | undefined;
  private renamed: Map<string, ts.Identifier[]> | undefined;
  /** What an import or an export gives another name than it has. */
  private imported(): Map<string, ts.Identifier[]> {
    if (this.renamed) return this.renamed;
    const all = this.renamed = new Map<string, ts.Identifier[]>();
    const add = (id: ts.Node | undefined): void => { if (id && ts.isIdentifier(id)) all.set(id.text, [...(all.get(id.text) ?? []), id]); };
    for (const sf of this.p.program.getSourceFiles()) {
      if (sf.isDeclarationFile || this.names.inside(sf.fileName) === undefined) continue;
      for (const s of sf.statements) {
        const named = ts.isImportDeclaration(s) ? s.importClause?.namedBindings : ts.isExportDeclaration(s) ? s.exportClause : undefined;
        if (ts.isImportDeclaration(s)) add(s.importClause?.name);
        if (named && (ts.isNamedImports(named) || ts.isNamedExports(named))) for (const e of named.elements) if (e.propertyName) add(e.name);
      }
    }
    return all;
  }
}

/** The parameter that is all of this value. */
export const soleSlot = (v: Value): Slot | undefined => (v.bits?.length === 1 && isSlot(v.bits[0]) ? v.bits[0] : undefined);

const isUndefined = (v: Value): boolean => v.nil === "undefined" || v.nil === "gone";

/** Whether a value is what is asked for, if that is known. */
export function decided(v: Value, ask: Ask): boolean | undefined {
  const t = known(v);
  if (v.full && (ask === "true" || ask === "filled")) return true;
  if (ask === "true") return v.nil ? false : v.is ?? (t !== undefined ? t !== "" && !(v.number && Number(t) === 0) : v.bits!.some((b) => typeof b === "string" && b !== "") ? true : undefined);
  if (ask === "filled") return v.nil ? false : t !== undefined ? t !== "" : v.bits!.some((b) => (typeof b === "string" ? b !== "" : !v.given && !isSlot(b) && b.unknown === "part")) ? true : undefined;
  if (typeof ask === "string" && v.given) return false;
  if (typeof ask === "string") return v.nil ? ask === "nullish" || ask === v.nil || (ask === "undefined" && v.nil === "gone") : v.is !== undefined || t !== undefined || v.bits!.some((b) => typeof b === "string" && b !== "") ? false : undefined;
  if (v.nil) return false;
  return t !== undefined && v.is === undefined && (v.number ?? false) === ask.number ? t === ask.text : undefined;
}

function put(v: Value, f: ts.Node, at: (s: Slot) => Value): Value {
  if (!v.bits) return v;
  // All of it is the parameter, so it can also be nothing.
  const sole = soleSlot(v);
  if (sole) return sole.param.parent === f ? at(sole) : v;
  return { ...v, bits: v.bits.flatMap((x) => (isSlot(x) && x.param.parent === f ? piece(at(x)) : [x])) };
}

/** All of the condition that this is a part of. It is asked at one time. */
function topOf(e: ts.Node): ts.Node {
  let n = e;
  while (ts.isParenthesizedExpression(n.parent) || ts.isPrefixUnaryExpression(n.parent) || (ts.isBinaryExpression(n.parent) && /^(&&|\|\||[!=]==?|[<>]=?)$/.test(n.parent.operatorToken.getText()))) n = n.parent;
  return n;
}

/** Whether nothing after this statement runs. */
const leaves = (s: ts.Statement): boolean => ts.isReturnStatement(s) || ts.isThrowStatement(s) || (ts.isBlock(s) && s.statements.length > 0 && leaves(s.statements.at(-1)!)) ||
  (ts.isIfStatement(s) && !!s.elseStatement && leaves(s.thenStatement) && leaves(s.elseStatement));

/** Whether a type is a text, and never `undefined` or `null`. */
const isText = (t: ts.Type | undefined): boolean => !!t && (t.isUnion() ? t.types : [t]).every((x) => (x.flags & ts.TypeFlags.StringLike) !== 0);

/** Whether it is only some texts that are written there, and none is empty: `"a" | "b"`. */
const isFull = (t: ts.Type | undefined): boolean => !!t && (t.isUnion() ? t.types : [t]).every((x) => x.isStringLiteral() && x.value !== "");

/** The start of an address. If one of its texts ends with `/`, as in `base || "/"`, the code puts the next part right behind it, so one that is not known ends with `/` too. */
function asBase(all: Option[]): Option[] {
  const ends = all.some((o) => { const b = o.all[0]!.bits?.at(-1); return typeof b === "string" && b.endsWith("/"); });
  return ends ? all.map((o) => { const v = o.all[0]!; const b = v.bits?.at(-1); return typeof b === "object" && !isSlot(b) && b.unknown === "any" ? { ...o, all: [{ bits: [...v.bits!, slash] }] } : o; }) : all;
}

/** An object that nobody else has yet. */
const isFresh = (value: ts.Expression): boolean => {
  const e = bare(value);
  return ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isLiteralExpression(e) || e.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(e) && e.text === "undefined");
};

/** The loop around a node that does not have the declaration in it. */
function loopOf(n: ts.Node, d: ts.Node): ts.Node | undefined {
  for (let l = n.parent; !ts.isSourceFile(l) && !ts.isFunctionLike(l); l = l.parent) if (ts.isIterationStatement(l, false) && !within(d, l)) return l;
  return undefined;
}

/** `x = v`, `x += v`, `x++`, `delete x`, and `x` in a pattern that something is put into. */
function writeAt(n: ts.Node): Event | undefined {
  const up = n.parent;
  if (ts.isBinaryExpression(up) && up.left === n) {
    const kind = up.operatorToken.kind;
    if (kind === ts.SyntaxKind.EqualsToken) return { node: up, kind: "set", value: up.right };
    if (kind === ts.SyntaxKind.PlusEqualsToken) return { node: up, kind: "add", value: up.right };
    if (kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment) return { node: up, kind: "set" };
  }
  if (ts.isPostfixUnaryExpression(up) || ts.isDeleteExpression(up) || (ts.isPrefixUnaryExpression(up) && (up.operator === ts.SyntaxKind.PlusPlusToken || up.operator === ts.SyntaxKind.MinusMinusToken))) return { node: up, kind: "set" };
  if ((ts.isForOfStatement(up) || ts.isForInStatement(up)) && up.initializer === n) return { node: up, kind: "set" };
  let o = n;
  for (;;) {
    const q: ts.Node = o.parent;
    if ((ts.isPropertyAssignment(q) && q.initializer === o) || ts.isShorthandPropertyAssignment(q) || ts.isObjectLiteralExpression(q) || ts.isArrayLiteralExpression(q) || ts.isSpreadElement(q) || ts.isSpreadAssignment(q) || (isAssignment(q) && q.left === o && o !== n)) {
      if (isAssignment(q)) return { node: q, kind: "set" };
      o = q;
    } else if (o !== n && ts.isParenthesizedExpression(q)) o = q;
    else return o !== n && (ts.isForOfStatement(q) || ts.isForInStatement(q)) && q.initializer === o ? { node: q, kind: "set" } : undefined;
  }
}
