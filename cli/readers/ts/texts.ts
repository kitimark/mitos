// What the text of an expression can be, from the code alone: through constants, templates, functions of the repository and what a variable gets.
//
// The answer is a list of the texts that are possible, and it leaves none out. What is not known is a piece of a text, and a parameter stays one until somebody looks at
// a caller. Two choices that depend on one condition are made together: `b ? "/a" : "/b"` never meets the `GET` of the other side.
import ts from "typescript";
import { bare, isAssignment, isFunctionValue, memberName, whole, type Names } from "./names.js";
import type { Program } from "./program.js";
import { joined, slash } from "./route.js";

/** A parameter, or a member below it. `or` is what a pattern gives if it is not there. */
export interface Slot { param: ts.ParameterDeclaration; path: readonly string[]; or?: ts.Expression }
export type Bit = string | { unknown: "part" | "any" } | Slot;
/** A text in pieces. Without `bits` nothing is there: `undefined`, `null`, or a member that an object lacks. `made` is a request that was made elsewhere. */
export type Value = { bits: readonly Bit[]; is?: boolean; made?: true } | { bits?: never; is?: never; made?: never };

/** How a condition has to turn out. `test` can be decided once it is known what a caller hands over. */
interface Choice { is: string; in: ts.Node; test?: { slot: Slot; equals: string | null | undefined } }
export type When = ReadonlyMap<string, Choice>;
/** Values that are there together, and when. */
export interface Option { all: readonly Value[]; when: When }

const always: When = new Map();
const nothing: Value = {};
const text = (t: string, is?: boolean): Value => ({ bits: t === "" ? [] : [t], ...(is !== undefined && { is }) });
const unknown = (kind: "part" | "any"): { bits: readonly Bit[] } => ({ bits: [{ unknown: kind }] });
const one = (v: Value, when = always): Option => ({ all: [v], when });
export const isSlot = (b: Bit): b is Slot => typeof b === "object" && "param" in b;

/** The text, if all of it is known. */
export const known = (v: Value): string | undefined => (v.bits?.every((b) => typeof b === "string") ? joined(v.bits.join("")) : undefined);

/** `!yes` is each other choice than `yes`. */
function meet(a: Choice, b: Choice): Choice | undefined {
  if (a.is === b.is) return a;
  if (a.is.startsWith("!")) return a.is.slice(1) === b.is ? undefined : b;
  return b.is.startsWith("!") && b.is.slice(1) !== a.is ? a : undefined;
}

function both(a: When, b: When): When | undefined {
  if (!a.size) return b;
  if (!b.size) return a;
  const all = new Map(a);
  for (const [k, c] of b) {
    const mine = all.get(k);
    const x = mine ? meet(mine, c) : c;
    if (!x) return undefined;
    all.set(k, x);
  }
  return all;
}

/** Each pair that can be true together. */
export const pairs = (a: readonly Option[], b: readonly Option[], f: (x: readonly Value[], y: readonly Value[]) => readonly Value[]): Option[] =>
  a.flatMap((x) => b.flatMap((y) => { const when = both(x.when, y.when); return when ? [{ all: f(x.all, y.all), when }] : []; }));

const glue = (x: Value | undefined, y: Value | undefined): Value => ({ bits: [...(x?.bits ?? [{ unknown: "any" }]), ...(y?.bits ?? [{ unknown: "any" as const }])] });
const concat = (a: readonly Option[], b: readonly Option[]): Option[] => pairs(a, b, (x, y) => [glue(x[0], y[0])]);

const numbers = new WeakMap<object, number>();
let last = 0;
export function idOf(n: object): number {
  let i = numbers.get(n);
  if (i === undefined) numbers.set(n, (i = ++last));
  return i;
}
const keyOfBit = (b: Bit): string => (typeof b === "string" ? JSON.stringify(b) : isSlot(b) ? `${idOf(b.param)}.${b.path.join(".")}` : b.unknown);
export const keyOf = (o: Option): string =>
  o.all.map((v) => (v.bits ? v.bits.map(keyOfBit).join("+") : "-")).join("|") + [...o.when].map(([k, c]) => `;${k}=${c.is}`).sort().join("");

/** More than this many texts of one expression are as good as none. */
const most = 32;

const within = (n: ts.Node, root: ts.Node): boolean => n.getSourceFile() === root.getSourceFile() && n.pos >= root.pos && n.end <= root.end;
export function functionOf(n: ts.Node): ts.Node {
  let f = n.parent;
  while (!ts.isSourceFile(f) && !ts.isFunctionLike(f)) f = f.parent;
  return f;
}
const isLoop = (n: ts.Node): boolean => ts.isIterationStatement(n, false);

/** A change of a variable: of all of it, by `+=`, or of one member. */
interface Write { node: ts.Node; value: ts.Expression; adds: boolean; member: string | undefined }

/** What a `Location` has. Its host and its scheme are not in the name of an operation. */
const location: Readonly<Record<string, string>> = { origin: "http://localhost", host: "localhost", hostname: "localhost", protocol: "http:" };

export type Call = ts.CallExpression | ts.NewExpression | ts.JsxOpeningLikeElement;

export class Texts {
  private readonly checker: ts.TypeChecker;
  private readonly names: Names;
  private readonly writes = new Map<ts.Symbol, Write[] | undefined>();
  private readonly running = new Set<ts.Node>();
  private depth = 0;

  /** `base` gives the base address of a client that `axios.create` made. */
  constructor(private readonly p: Program, private readonly special: (e: ts.Expression, path: readonly string[], texts: Texts) => Option[] | undefined) {
    this.checker = p.checker;
    this.names = p.names;
  }

  /** What this expression can be, or the member below it that `path` names. */
  of(value: ts.Expression, path: readonly string[] = []): Option[] {
    const e = bare(value);
    if (this.depth > 60) return [one(unknown("any"))];
    this.depth++;
    try { return this.limit(this.special(e, path, this) ?? this.find(e, path)); } finally { this.depth--; }
  }

  private limit(all: Option[]): Option[] {
    if (all.length < 2) return all;
    const by = new Map(all.map((o) => [keyOf(o), o]));
    return by.size > most ? [one(unknown("any"))] : [...by.values()];
  }

  // ### What is not known

  /** The type can still say something. */
  private opaque(e: ts.Node, path: readonly string[] = []): Option[] {
    const t = this.below(this.checker.getTypeAtLocation(e), path);
    return t === "none" ? [one(nothing)] : this.ofType(t, `${this.stable(e) ? this.textOf(e) : idOf(e)}.${path.join(".")}`, e);
  }

  private ofType(type: ts.Type | undefined, key: string, at: ts.Node): Option[] {
    if (!type) return [one(unknown("any"))];
    const t = this.checker.getNonNullableType(type);
    const parts = t.isUnion() ? t.types : [t];
    const texts = parts.flatMap((x) => (x.isStringLiteral() || x.isNumberLiteral() ? [String(x.value)] : []));
    if (texts.length === parts.length && texts.length <= 16) return texts.map((x) => one(text(x), texts.length > 1 ? new Map([["type " + key, { is: x, in: functionOf(at) }]]) : always));
    return [one(unknown(parts.every((x) => x.flags & (ts.TypeFlags.NumberLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.BooleanLike)) ? "part" : "any"))];
  }

  /** A parameter of a function that nobody follows here is not known. */
  settle(all: readonly Option[], inside?: ts.Node): Option[] {
    const stays = (s: Slot): boolean => inside !== undefined && within(inside, s.param.parent);
    let out: Option[] = [];
    for (const o of all) {
      let now: Option[] = [{ all: [], when: new Map([...o.when].filter(([, c]) => !c.test || stays(c.test.slot))) }];
      for (const v of o.all) {
        let bits: Option[] = [one(v.bits ? { ...v, bits: [] } : v)];
        for (const b of v.bits ?? []) bits = concat(bits, isSlot(b) && !stays(b) ? this.ofSlot(b) : [one({ bits: [b] })]);
        if (v.made || v.is !== undefined) bits = [one(v)];
        now = pairs(now, bits, (x, y) => [...x, ...y]);
      }
      out = [...out, ...now];
    }
    return this.limit(out);
  }

  private ofSlot(s: Slot): Option[] {
    const t = this.below(this.checker.getTypeAtLocation(s.param), s.path);
    return t === "none" ? [one(nothing)] : this.ofType(t, keyOfBit(s), s.param);
  }

  /** The type of a member. An object whose type does not have it counts as one without it. */
  private below(type: ts.Type, path: readonly string[]): ts.Type | "none" | undefined {
    let t = type;
    for (const x of path) {
      const at = this.checker.getNonNullableType(t);
      const s = this.checker.getPropertyOfType(at, x);
      if (!s) return x.startsWith("#") || this.p.isUnknown(at) || at.isUnion() || !(at.flags & ts.TypeFlags.Object) || this.checker.getIndexInfosOfType(at).length || !this.checker.getPropertiesOfType(at).length ? undefined : "none";
      t = this.checker.getTypeOfSymbol(s);
    }
    return t;
  }

  // ### Conditions

  /** Whether this has the same value wherever it stands in its function. */
  private stable(e: ts.Node): boolean {
    if (ts.isCallExpression(e) || ts.isNewExpression(e) || ts.isAwaitExpression(e) || ts.isFunctionLike(e) || ts.isPostfixUnaryExpression(e) || (ts.isPrefixUnaryExpression(e) && e.operator !== ts.SyntaxKind.ExclamationToken)) return false;
    if (ts.isPropertyAccessExpression(e)) return this.stable(e.expression);
    if (ts.isIdentifier(e)) {
      const s = this.p.meaning(e).symbol;
      const d = s?.valueDeclaration;
      if (!s || !d) return e.text === "undefined";
      if (ts.isEnumDeclaration(d) || ts.isImportSpecifier(d)) return true;
      if (!(ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isParameter(d))) return false;
      return (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) !== 0 || this.writesOf(s, d, e.text)?.length === 0;
    }
    return !ts.forEachChild(e, (c) => !this.stable(c));
  }

  private textOf(e: ts.Node): string {
    const ids: number[] = [];
    const visit = (n: ts.Node): void => {
      if (ts.isPropertyAccessExpression(n)) return visit(n.expression);
      if (ts.isIdentifier(n)) { const d = this.p.meaning(n).symbol?.valueDeclaration; if (d) ids.push(idOf(d)); }
      ts.forEachChild(n, visit);
    };
    visit(e);
    return e.getText().replace(/\s+/g, "") + "#" + ids.join(",");
  }

  /** What it means that this condition holds: always, never, or a choice. */
  private condition(value: ts.Expression, holds: boolean): boolean | When {
    const e = bare(value);
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return this.condition(e.operand, !holds);
    const op = ts.isBinaryExpression(e) ? /^([!=])==?$/.exec(e.operatorToken.getText())?.[1] : undefined;
    const turn = op === "!" ? !holds : holds;
    const choice = (key: string, test?: Choice["test"]): When => new Map([[key, { is: turn ? "yes" : "!yes", in: functionOf(e), ...(test && { test }) }]]);
    if (op !== undefined && ts.isBinaryExpression(e)) {
      const [l, r] = [this.plain(e.left), this.plain(e.right)];
      const fixed = (v: Value | undefined): string | null | undefined => v && (v.bits ? known(v) : null);
      const [a, b] = [fixed(l), fixed(r)];
      if (a !== undefined && b !== undefined) return (a === b) === turn;
      const slot = (l && soleSlot(l)) ?? (r && soleSlot(r));
      const equals = a ?? b ?? (a === null || b === null ? null : undefined);
      if (slot && equals !== undefined) return choice(`${keyOfBit(slot)}=${equals}`, { slot, equals });
    } else {
      const v = this.plain(e);
      const is = v && truth(v);
      if (is !== undefined) return is === turn;
      const slot = v && soleSlot(v);
      if (slot) return choice(`${keyOfBit(slot)}?`, { slot, equals: undefined });
    }
    return choice(this.stable(e) ? this.textOf(ts.isBinaryExpression(e) && op !== undefined ? e.left : e) + (ts.isBinaryExpression(e) && op !== undefined ? "=" + this.textOf(e.right) : "") : String(idOf(e)));
  }

  /** The value, if it is only one. */
  private plain(e: ts.Expression): Value | undefined {
    const all = this.of(e);
    return all.length === 1 && !all[0]!.when.size ? all[0]!.all[0] : undefined;
  }

  private if(cond: ts.Expression, holds: boolean, then: () => Option[]): Option[] {
    const c = this.condition(cond, holds);
    return c === true ? then() : c === false ? [] : pairs([{ all: [], when: c }], then(), (_, y) => y);
  }

  /** When the code at this place runs, by each `if` and `switch` around it below `top`. */
  private guards(n: ts.Node, top: ts.Node): When[] {
    const all: When[] = [];
    for (let c = n, up = n.parent; up && c !== top && !ts.isSourceFile(c) && !ts.isFunctionLike(c); c = up, up = up.parent) {
      if (ts.isIfStatement(up) && c !== up.expression) {
        const x = this.condition(up.expression, c === up.thenStatement);
        if (typeof x === "object") all.push(x);
      } else if (ts.isCaseOrDefaultClause(up) && c !== (ts.isCaseClause(up) ? up.expression : undefined)) all.push(this.case(up));
    }
    return all;
  }

  /** The same for a call: also `if (!url) return;` before it, and what a function around it asks of its parameters. */
  holdsAt(n: ts.Node): When[] {
    const all: When[] = [];
    for (let c = n, near = true; !ts.isSourceFile(c); c = c.parent) {
      const found = ts.isFunctionLike(c) ? [] : this.guards(c, c.parent);
      if (ts.isBlock(c.parent) || ts.isCaseOrDefaultClause(c.parent)) {
        for (const s of c.parent.statements) {
          if (s.pos >= c.pos) break;
          if (!ts.isIfStatement(s) || s.elseStatement || !leaves(s.thenStatement)) continue;
          const x = this.condition(s.expression, false);
          if (typeof x === "object") found.push(x);
        }
      }
      if (ts.isConditionalExpression(c.parent) && c !== c.parent.condition) {
        const x = this.condition(c.parent.condition, c === c.parent.whenTrue);
        if (typeof x === "object") found.push(x);
      }
      all.push(...found.filter((w) => near || [...w.values()].every((x) => x.test)));
      if (ts.isFunctionLike(c)) near = false;
    }
    return all;
  }

  /** `case "a":` says what the value is, unless the case before it goes on into this one. */
  private case(c: ts.CaseOrDefaultClause): When {
    const { clauses, parent } = c.parent;
    const i = clauses.indexOf(c);
    const mine: When = new Map([[`switch ${idOf(c.parent)}`, { is: String(i), in: functionOf(c) }]]);
    const v = this.plain(parent.expression);
    const slot = v && soleSlot(v);
    const end = clauses[i - 1]?.statements.at(-1);
    if (!slot || (i > 0 && !(end && (ts.isBreakStatement(end) || ts.isReturnStatement(end) || ts.isThrowStatement(end))))) return mine;
    const is = (x: ts.CaseOrDefaultClause, yes: string): When => {
      const w = ts.isCaseClause(x) ? this.plain(x.expression) : undefined;
      const equals = w && known(w);
      return equals === undefined ? always : new Map([[`${keyOfBit(slot)}=${equals}`, { is: yes, in: functionOf(c), test: { slot, equals } }]]);
    };
    return (ts.isCaseClause(c) ? [is(c, "yes")] : clauses.map((x) => is(x, "!yes"))).reduce((now, w) => both(now, w) ?? now, mine);
  }

  under(guards: readonly When[], all: readonly Option[]): Option[] {
    return guards.reduce<Option[]>((now, g) => pairs([{ all: [], when: g }], now, (_, y) => y), [...all]);
  }

  /** What is left if the code with these guards did not run. */
  private unless(guards: readonly When[], all: readonly Option[]): Option[] {
    if (guards.length !== 1 || guards[0]!.size !== 1) return guards.length === 1 ? this.unlessCase(guards[0]!, all) : [...all];
    const [[k, c]] = [...guards[0]!] as [[string, Choice]];
    return this.under([new Map([[k, { ...c, is: c.is.startsWith("!") ? c.is.slice(1) : "!" + c.is }]])], all);
  }

  private unlessCase(guard: When, all: readonly Option[]): Option[] {
    const [[k, c]] = [...guard] as [[string, Choice]];
    return k.startsWith("switch ") ? this.under([new Map([[k, { ...c, is: "!" + c.is }]])], all) : [...all];
  }

  // ### Expressions

  private find(e: ts.Expression, path: readonly string[]): Option[] {
    const isText = path.length === 0;
    if (ts.isStringLiteralLike(e) || ts.isNumericLiteral(e)) return isText ? [one(text(e.text))] : this.opaque(e, path);
    if (e.kind === ts.SyntaxKind.NullKeyword || ts.isVoidExpression(e)) return [one(nothing)];
    if (e.kind === ts.SyntaxKind.TrueKeyword) return [one(isText ? text("true", true) : nothing)];
    if (e.kind === ts.SyntaxKind.FalseKeyword) return [one(isText ? text("false", false) : nothing)];
    if (ts.isTemplateExpression(e)) return e.templateSpans.reduce((now, s) => this.limit(concat(concat(now, this.of(s.expression)), [one(text(s.literal.text))])), [one(text(e.head.text))]);
    if (ts.isConditionalExpression(e)) return [...this.if(e.condition, true, () => this.of(e.whenTrue, path)), ...this.if(e.condition, false, () => this.of(e.whenFalse, path))];
    if (ts.isAwaitExpression(e)) return this.of(e.expression, path);
    if (ts.isBinaryExpression(e)) return this.binary(e, path);
    if (ts.isIdentifier(e)) {
      const s = this.p.meaning(e).symbol;
      return e.text === "undefined" && !s ? [one(nothing)] : s ? this.declared(s, e, path) : [one(unknown("any"))];
    }
    if (ts.isPropertyAccessExpression(e)) return this.member(e, e.name.text, e.name, path);
    if (ts.isElementAccessExpression(e)) {
      const key = this.plain(e.argumentExpression);
      const word = key && known(key);
      return word === undefined ? this.opaque(e, path) : this.member(e, word, e.argumentExpression, path);
    }
    if (ts.isObjectLiteralExpression(e) && !isText) return this.inObject(e.properties, path);
    if (ts.isArrayLiteralExpression(e) && !isText) {
      const i = Number(path[0]);
      const x = Number.isInteger(i) && !e.elements.slice(0, i + 1).some(ts.isSpreadElement) ? e.elements[i] : undefined;
      return x ? this.of(x, path.slice(1)) : Number.isInteger(i) && i >= e.elements.length ? [one(nothing)] : this.opaque(e, path);
    }
    if (isText && (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || isFunctionValue(e) || ts.isClassExpression(e) || ts.isRegularExpressionLiteral(e))) return [one({ ...unknown("any"), is: true })];
    if (ts.isNewExpression(e)) return this.made(e, path);
    if (ts.isCallExpression(e)) return this.call(e, path);
    return this.opaque(e, path);
  }

  private binary(e: ts.BinaryExpression, path: readonly string[]): Option[] {
    const [l, r] = [(): Option[] => this.of(e.left, path), (): Option[] => this.of(e.right, path)];
    switch (e.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        return this.checker.getTypeAtLocation(e).flags & ts.TypeFlags.NumberLike ? [one(unknown("part"))] : concat(l(), r());
      case ts.SyntaxKind.EqualsToken: case ts.SyntaxKind.CommaToken: return r();
      case ts.SyntaxKind.BarBarToken: case ts.SyntaxKind.QuestionQuestionToken: case ts.SyntaxKind.AmpersandAmpersandToken: {
        const isOr = e.operatorToken.kind === ts.SyntaxKind.BarBarToken;
        const isAnd = e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken;
        // An object is there, whatever is in it.
        const whole = path.length && !isAnd ? this.of(e.left) : l();
        return whole.flatMap((o, i) => {
          const v = o.all[0]!;
          const is = isOr || isAnd ? truth(v) : v.bits ? (v.bits.length === 1 && typeof v.bits[0] === "object" ? undefined : true) : false;
          const mine = (): Option[] => (path.length && !isAnd ? (i === 0 ? l() : []) : [o]);
          const next = (): Option[] => pairs([o], r(), (_, y) => y);
          if (is === undefined && isAnd) return [...this.if(e.left, true, next), ...this.if(e.left, false, () => [one(nothing)])];
          if (is === undefined) return this.orElse(v, isOr, mine(), next());
          return is === !isAnd ? mine() : isAnd && !is ? [o] : next();
        });
      }
      default: return this.opaque(e, path);
    }
  }

  /** The member of an object that is written in place, from its end, since the last one counts. */
  private inObject(properties: readonly (ts.ObjectLiteralElementLike | ts.JsxAttributeLike)[], path: readonly string[]): Option[] {
    const [name = "", ...rest] = path;
    for (let i = properties.length - 1; i >= 0; i--) {
      const m = properties[i]!;
      if (ts.isSpreadAssignment(m) || ts.isJsxSpreadAttribute(m)) {
        const before = (): Option[] => this.inObject(properties.slice(0, i), path);
        return this.of(m.expression, path).flatMap((o) => {
          const v = o.all[0]!;
          return !v.bits ? pairs([o], before(), (_, y) => y) : soleSlot(v) ? this.orElse(v, false, [o], pairs([o], before(), (_, y) => y)) : [o];
        });
      }
      if (ts.isJsxAttribute(m)) {
        if (m.name.getText() !== name) continue;
        const v = m.initializer;
        return !v ? [one(text("true", true))] : ts.isStringLiteral(v) ? (rest.length ? [one(nothing)] : [one(text(v.text))]) : ts.isJsxExpression(v) && v.expression ? this.of(v.expression, rest) : [one(unknown("any"))];
      }
      const own = memberName(m.name) ?? (m.name && ts.isStringLiteralLike(m.name) ? m.name.text : undefined);
      if (own === undefined || own.startsWith("[")) return [one(unknown("any"))];
      if (own !== name) continue;
      if (ts.isPropertyAssignment(m)) return this.of(m.initializer, rest);
      if (ts.isShorthandPropertyAssignment(m)) return this.of(m.name, rest);
      return ts.isGetAccessor(m) ? this.settle(this.returned(m, rest)) : [one(unknown("any"))];
    }
    return [one(nothing)];
  }

  /** `x ?? "/a"`, `x || "/a"` and `{ method: "GET", ...x }`, where a caller says what `x` is: the second counts only if it gives nothing. */
  orElse(v: Value, isOr: boolean, mine: readonly Option[], next: readonly Option[]): Option[] {
    const slot = soleSlot(v);
    if (!slot) return [...mine, ...next];
    const equals = isOr ? undefined : null;
    const choice = (is: string): Option => ({ all: [], when: new Map([[keyOfBit(slot) + (isOr ? "?" : "=null"), { is, in: slot.param.parent, test: { slot, equals } }]]) });
    return [...pairs(mine, [choice(isOr ? "yes" : "!yes")], (x) => x), ...pairs(next, [choice(isOr ? "!yes" : "yes")], (x) => x)];
  }

  private member(e: ts.PropertyAccessExpression | ts.ElementAccessExpression, name: string, at: ts.Node, path: readonly string[]): Option[] {
    const s = this.p.meaning(at).symbol;
    const d = s?.valueDeclaration;
    if (d && !this.names.isInside(d)) {
      if (!path.length && name in location && this.names.module(d.getSourceFile()) === "js" && ts.isInterfaceDeclaration(d.parent) && d.parent.name.text === "Location") return [one(text(location[name]!))];
      if (name === "href" && !path.length) return this.isAddress(e.expression) ? this.of(e.expression) : this.opaque(e);
    }
    if (d && ts.isEnumMember(d)) {
      const v = this.checker.getConstantValue(d);
      return v === undefined || path.length ? this.opaque(e, path) : [one(text(String(v)))];
    }
    if (s && d && (ts.isVariableDeclaration(d) || ts.isBindingElement(d))) return this.declared(s, e, path);
    if (s && d && ts.isPropertyDeclaration(d) && this.names.isInside(d)) return this.field(d, e, path);
    if (d && ts.isGetAccessor(d) && d.body && this.names.isInside(d) && !this.isReplaced(d)) return this.settle(this.returned(d, path), e);
    if (s && d && (ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d)) && this.isSetElsewhere(d, name)) return this.opaque(e, path);
    const all = this.of(e.expression, [name, ...path]);
    // The type of the member can know more than what it is taken from.
    return all.some((o) => o.all[0]!.bits?.some((b) => typeof b === "object" && "unknown" in b && b.unknown === "any")) && all.length === 1 ? this.opaque(e, path) : all;
  }

  /** A field of a class: what it starts with, and what its class puts into it. */
  private field(d: ts.PropertyDeclaration, e: ts.Expression, path: readonly string[]): Option[] {
    if (this.running.has(d)) return [one(unknown("any"))];
    if (this.isReplaced(d)) return this.opaque(e, path);
    this.running.add(d);
    try {
      const sets = this.findNames(memberName(d.name) ?? "").filter((n) => n !== d.name && this.p.meaning(n).symbol?.valueDeclaration === d);
      const all: Option[] = d.initializer ? this.of(d.initializer, path) : [];
      for (const n of sets) {
        const x = ts.isPropertyAccessExpression(n.parent) ? whole(n.parent) : undefined;
        if (!x) return this.opaque(e, path);
        const up = x.parent;
        if (isAssignment(up) && up.left === x) all.push(...this.of(up.right, path).map((o) => ({ ...o, when: always })));
        else if (ts.isBinaryExpression(up) && up.left === x && /^[^=!<>].*=$|^<<=|^>>/.test(up.operatorToken.getText())) return this.opaque(e, path);
        else if (path.length && ts.isPropertyAccessExpression(up) && isAssignment(up.parent) && up.parent.left === up && up.name.text === path[0]) all.push(one(unknown("any")));
      }
      return all.length ? this.settle(all) : this.opaque(e, path);
    } finally { this.running.delete(d); }
  }

  /** Whether some code puts something else into a member of a constant object. */
  private isSetElsewhere(d: ts.Declaration, name: string): boolean {
    return ts.isSourceFile(functionOf(d)) && this.findNames(name).some((n) => ts.isPropertyAccessExpression(n.parent) && n.parent.name === n && ts.isBinaryExpression(n.parent.parent) && n.parent.parent.left === n.parent &&
      /^([^=!<>]*)=$/.test(n.parent.parent.operatorToken.getText()) && this.p.meaning(n).symbol?.valueDeclaration === d);
  }

  private isAddress(e: ts.Expression): boolean {
    const t = this.checker.getTypeAtLocation(e);
    return t.symbol?.name === "URL" && !!t.symbol.declarations?.every((d) => !this.names.isInside(d));
  }

  private made(e: ts.NewExpression, path: readonly string[]): Option[] {
    const f = bare(e.expression);
    const d = ts.isIdentifier(f) ? this.p.meaning(f).symbol?.declarations?.[0] : undefined;
    const name = ts.isIdentifier(f) && (!d || !this.names.isInside(d)) ? f.text : "";
    const [a, b] = e.arguments ?? [];
    if (name === "Request") return [one({ bits: [], made: true })];
    if (name !== "URL" || !a || path.length) return this.opaque(e, path);
    // `new URL("/users", base)`: without a host of its own the first takes that of the second, and without `/` its folder.
    return pairs(this.of(a), b ? this.of(b) : [one(nothing)], ([x], [y]) => {
      const first = x!.bits?.[0];
      if (!y!.bits || (typeof first === "string" && /^([a-z][a-z\d+.-]*:)?\/\//i.test(first))) return [x!];
      if (typeof first === "string" && first.startsWith("/")) return [x!];
      const folder = known(y!);
      if (typeof first !== "string") return [glue(unknown("any"), { bits: x!.bits?.slice(1) ?? [] })];
      return [glue(folder === undefined ? { bits: [{ unknown: "any" }, "/"] } : text(folder.replace(/[?#].*$/, "").replace(/^([a-z]+:\/\/[^/]*)$/i, "$1/").replace(/[^/]*$/, "")), x!)];
    });
  }

  private call(e: ts.CallExpression, path: readonly string[]): Option[] {
    const f = bare(e.expression);
    const [a, b] = e.arguments;
    const name = ts.isPropertyAccessExpression(f) ? f.name.text : ts.isIdentifier(f) ? f.text : "";
    const d = this.checker.getResolvedSignature(e)?.declaration;
    const outside = !d || !this.names.isInside(d);
    if (outside && path.length === 0) {
      if (ts.isIdentifier(f) && a) {
        if (name === "String") return this.of(a);
        if (name === "encodeURI") return this.of(a);
        if (name === "encodeURIComponent") return this.of(a).map((o) => { const t = known(o.all[0]!); return one(t === undefined ? unknown("part") : text(encodeURIComponent(t)), o.when); });
      }
      if (ts.isPropertyAccessExpression(f)) {
        const own = (): Option[] => this.of(f.expression);
        if (name === "toString" || name === "trim" || name === "toJSON") return this.isAddress(f.expression) || this.checker.getTypeAtLocation(f.expression).flags & ts.TypeFlags.StringLike ? own() : this.opaque(e);
        if (this.isPath(f.expression)) return name === "join" && !e.arguments.some(ts.isSpreadElement) ? this.joined(e.arguments) : this.opaque(e);
        if (this.checker.getTypeAtLocation(f.expression).flags & ts.TypeFlags.StringLike) {
          if (name === "concat") return e.arguments.reduce((now, x) => concat(now, this.of(x)), own());
          if (/^replace(All)?$/.test(name) && a && b) return this.replaced(own(), a, b, name === "replaceAll") ?? this.opaque(e);
        }
        const list = bare(f.expression);
        if (name === "join" && ts.isArrayLiteralExpression(list) && !list.elements.some(ts.isSpreadElement)) {
          const by = a ? this.of(a) : [one(text(","))];
          return list.elements.reduce<Option[]>((now, x, i) => (i ? concat(concat(now, by), this.of(x)) : this.of(x)), [one(text(""))]);
        }
      }
    }
    const code = d && this.codeOf(d);
    if (!code || !this.names.isInside(code) || (f.kind !== ts.SyntaxKind.SuperKeyword && this.isReplaced(code))) return this.opaque(e, path);
    const all = this.through(this.returned(code, path), code, e);
    return all.length ? all : [one(unknown("any"))];
  }

  /** Whether a class below has another member with this name. Then this one does not say what a value has. */
  private isReplaced(d: ts.Node): boolean {
    const c = d.parent;
    const name = ts.isClassElement(d) ? memberName(d.name) : undefined;
    if (!ts.isClassLike(c) || name === undefined || !c.name || ts.getCombinedModifierFlags(d as ts.ClassElement) & (ts.ModifierFlags.Private | ts.ModifierFlags.Static)) return false;
    const own = this.checker.getSymbolAtLocation(c.name);
    const isBelow = (x: ts.ClassLikeDeclaration, depth = 10): boolean => {
      const up = x.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0]?.expression;
      const s = up && this.p.named(bare(up));
      const next = s?.declarations?.find(ts.isClassLike);
      return s !== undefined && (s === own || (depth > 0 && next !== undefined && isBelow(next, depth - 1)));
    };
    return this.findNames(name).some((n) => ts.isClassElement(n.parent) && n.parent.name === n && n.parent.parent !== c && ts.isClassLike(n.parent.parent) && isBelow(n.parent.parent));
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

  /** `path.join` puts one `/` between its parts, whatever they have. */
  private joined(parts: readonly ts.Expression[]): Option[] {
    return parts.reduce<Option[]>((now, x) => pairs(now, this.of(x), ([l], [r]) => [!r!.bits ? glue(l, r) : !l!.bits?.length ? r! : !r!.bits.length ? l! : { bits: [...l!.bits, slash, ...r!.bits] }]), [one(text(""))]);
  }

  /** `x.replace("{id}", id)`, and `/:id/g` in place of the text. */
  private replaced(own: readonly Option[], what: ts.Expression, by: ts.Expression, all: boolean): Option[] | undefined {
    const e = bare(what);
    const literal = ts.isRegularExpressionLiteral(e) ? /^\/((?:[\w:{}<>@-]|\\[/{}.:$])+)\/([gi]*)$/.exec(e.text) : undefined;
    const word = literal ? literal[1]!.replace(/\\(.)/g, "$1") : ts.isRegularExpressionLiteral(e) ? undefined : ((v) => v && known(v))(this.plain(e));
    if (!word || isFunctionValue(bare(by))) return undefined;
    const each = literal ? literal[2]!.includes("g") : all;
    const fold = (x: string): string => (literal?.[2]!.includes("i") ? x.toLowerCase() : x);
    return pairs(own, this.of(by), ([x], [y]) => {
      const bits: Bit[] = [];
      let done = false;
      for (const b of x!.bits ?? [{ unknown: "any" } as const]) {
        if (typeof b !== "string") { bits.push(b); continue; }
        let rest = b;
        for (let i; !(done && !each) && (i = fold(rest).indexOf(fold(word))) >= 0; done = true) {
          bits.push(rest.slice(0, i), ...(y!.bits ?? [{ unknown: "any" } as const]));
          rest = rest.slice(i + word.length);
        }
        bits.push(rest);
      }
      return [{ bits: bits.filter((b) => b !== "") }];
    });
  }

  // ### Functions

  /** What this function returns. Its parameters are pieces of it. */
  returned(f: ts.SignatureDeclaration, path: readonly string[]): Option[] {
    if (this.running.has(f) || !("body" in f) || !f.body || ("asteriskToken" in f && f.asteriskToken)) return [one(unknown("any"))];
    const body = f.body as ts.ConciseBody;
    this.running.add(f);
    try {
      if (!ts.isBlock(body)) return this.of(body, path);
      const out: Option[] = [];
      const before: When[][] = [];
      const visit = (n: ts.Node): void => {
        if (ts.isFunctionLike(n) || ts.isClassLike(n)) return;
        if (ts.isReturnStatement(n)) {
          const g = this.guards(n, body);
          const mine = this.under(g, n.expression ? this.of(n.expression, path) : [one(nothing)]);
          out.push(...before.reduce((now, b) => this.unless(b, now), mine));
          if (g.length === 1) before.push(g);
        }
        ts.forEachChild(n, visit);
      };
      visit(body);
      return out.length ? this.limit(out) : [one(nothing)];
    } finally { this.running.delete(f); }
  }

  /** Put what a call hands over in the place of the parameters of `f`. */
  through(options: readonly Option[], f: ts.SignatureDeclaration, call: Call): Option[] {
    const given = new Map<string, Option[]>();
    const get = (s: Slot): Option[] => {
      const k = keyOfBit(s) + (s.or ? idOf(s.or) : "");
      let all = given.get(k);
      if (!all) given.set(k, (all = this.argument(f, call, s)));
      return all;
    };
    const out: Option[] = [];
    for (const o of options) {
      const slots = new Map<string, Slot>();
      const want = (s: Slot): void => { if (s.param.parent === f) slots.set(keyOfBit(s) + (s.or ? idOf(s.or) : ""), s); };
      for (const v of o.all) for (const b of v.bits ?? []) if (isSlot(b)) want(b);
      for (const c of o.when.values()) if (c.test) want(c.test.slot);
      const order = [...slots.values()];
      // A parameter that stands in two places is the same in both.
      let picks: Option[] = [one(nothing)];
      for (const s of order) picks = pairs(picks, get(s), (x, y) => [...x, ...y]);
      for (const pick of picks.length > most * 4 ? [] : picks) {
        const at = (s: Slot): Value => pick.all[1 + order.indexOf(slots.get(keyOfBit(s) + (s.or ? idOf(s.or) : ""))!)]!;
        const when = new Map<string, Choice>();
        let fits = true;
        for (const [k, c] of o.when) {
          if (c.test?.slot.param.parent === f) {
            const { equals } = c.test;
            const v = at(c.test.slot);
            const is = decided(v, equals);
            const slot = soleSlot(v);
            // The caller has it from its own caller, so the question goes on to that one.
            const next = slot && { is: c.is, in: slot.param.parent, test: { slot, equals } };
            const key = slot && keyOfBit(slot) + (equals === undefined ? "?" : `=${equals}`);
            const now = next && (when.has(key!) ? meet(when.get(key!)!, next) : next);
            if (is !== undefined ? is !== (c.is === "yes") : slot && !now) fits = false;
            else if (is === undefined && now) when.set(key!, now);
          } else if (!within(c.in, f)) when.set(k, c);
        }
        const all = fits ? both(when, pick.when) : undefined;
        if (all) out.push({ all: o.all.map((v) => put(v, f, at)), when: all });
      }
      if (picks.length > most * 4) return [{ all: o.all.map(() => unknown("any")), when: always }];
    }
    return this.limit(out);
  }

  /** What a call gives to this parameter, or to the member below it. */
  private argument(f: ts.SignatureDeclaration, call: Call, s: Slot): Option[] {
    const i = this.p.parametersOf(f).indexOf(s.param);
    const or = (all: readonly Option[], by: ts.Expression | undefined, path: readonly string[]): Option[] =>
      (by ? all.flatMap((o) => (o.all[0]!.bits ? [o] : pairs([o], this.of(by, path), (_, y) => y))) : [...all]);
    if (i < 0 || s.param.dotDotDotToken) return [one(unknown("any"))];
    const list = ts.isCallExpression(call) && i === 0 ? this.listOf(f, call) : undefined;
    if (list) return or(this.each(list, call, s.path), s.or, []);
    if (ts.isJsxOpeningLikeElement(call)) return or(i ? [one(nothing)] : s.path.length ? this.inObject(call.attributes.properties, s.path) : [one(unknown("any"))], s.or, []);
    const args = call.arguments ?? ts.factory.createNodeArray<ts.Expression>();
    if (args.slice(0, i + 1).some(ts.isSpreadElement)) return [one(unknown("any"))];
    const a = args[i];
    // `f(undefined)` takes the default too, and so does what lacks the member.
    const isThere = a !== undefined && !(s.param.initializer && this.plain(a)?.bits === undefined && s.path.length === 0 && this.of(a).every((o) => !o.all[0]!.bits));
    return or(isThere ? this.of(a, s.path) : s.param.initializer ? this.of(s.param.initializer, s.path) : [one(nothing)], s.or, []);
  }

  /** `[a, b].map((x) => …)`: the list that is written there, if `f` gets each of it. */
  listOf(f: ts.Node, call: ts.CallExpression): ts.ArrayLiteralExpression | undefined {
    const by = bare(call.expression);
    if (!call.arguments[0] || bare(call.arguments[0]) !== f || !ts.isPropertyAccessExpression(by) || !/^(map|forEach|filter|flatMap|some|every|find)$/.test(by.name.text)) return undefined;
    let e = bare(by.expression);
    const d = ts.isIdentifier(e) ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) e = bare(d.initializer);
    return ts.isArrayLiteralExpression(e) && !e.elements.some(ts.isSpreadElement) ? e : undefined;
  }

  /** Each of a list, one at a time. */
  private each(list: ts.ArrayLiteralExpression, by: ts.Node, path: readonly string[]): Option[] {
    return list.elements.flatMap((x, i) => pairs(this.of(x, path), [{ all: [], when: new Map([[`each ${idOf(by)}`, { is: String(i), in: functionOf(by) }]]) }], (y) => y));
  }

  // ### Variables

  private declared(s: ts.Symbol, use: ts.Expression, path: readonly string[]): Option[] {
    const d = s.valueDeclaration;
    if (!d || !this.names.isInside(d)) return this.opaque(use, path);
    if (ts.isVariableDeclaration(d) && ts.isIdentifier(d.name)) {
      const loop = d.parent.parent;
      if (ts.isForOfStatement(loop)) {
        const list = bare(loop.expression);
        return ts.isArrayLiteralExpression(list) && !list.elements.some(ts.isSpreadElement) && list.elements.length ? this.each(list, loop, path) : this.opaque(use, path);
      }
      const { initializer } = d;
      if (!initializer && (ts.isForInStatement(loop) || ts.getCombinedModifierFlags(d) & ts.ModifierFlags.Ambient)) return this.opaque(use, path);
      return this.changed(s, d, d.name.text, use, path, () => (initializer ? this.of(initializer, path) : undefined));
    }
    if (ts.isParameter(d) && ts.isIdentifier(d.name)) return this.changed(s, d, d.name.text, use, path, () => (d.dotDotDotToken ? undefined : [one({ bits: [{ param: d, path }] })]));
    if (ts.isBindingElement(d) && ts.isIdentifier(d.name)) return this.changed(s, d, d.name.text, use, path, () => this.bound(d, path));
    return this.opaque(use, path);
  }

  /** `{ a: { b = "x" } }` of a parameter or of an expression. */
  private bound(d: ts.BindingElement, path: readonly string[]): Option[] | undefined {
    const way: string[] = [];
    let n: ts.Node = d;
    let nested = false;
    while (ts.isBindingElement(n)) {
      const pattern: ts.BindingPattern = n.parent;
      const key = ts.isArrayBindingPattern(pattern) ? String(pattern.elements.indexOf(n)) : memberName(n.propertyName ?? n.name);
      if (n.dotDotDotToken || key === undefined || (n !== d && n.initializer)) return undefined;
      way.unshift(key);
      n = pattern.parent;
      nested = true;
    }
    if (!nested) return undefined;
    const or = path.length ? undefined : d.initializer;
    if (ts.isParameter(n)) return n.dotDotDotToken || (path.length && d.initializer) ? undefined : [one({ bits: [{ param: n, path: [...way, ...path], ...(or && { or }) }] })];
    if (!ts.isVariableDeclaration(n) || !n.initializer) return undefined;
    const all = this.of(n.initializer, [...way, ...path]);
    if (!d.initializer) return all;
    return all.flatMap((o) => {
      const slot = soleSlot(o.all[0]!);
      if (!o.all[0]!.bits) return pairs([o], this.of(d.initializer!, path), (_, y) => y);
      return slot && or ? [{ ...o, all: [{ bits: [{ ...slot, or }] }] }] : [o];
    });
  }

  /** The places that change a variable, in their order. Nothing if one of them is not plain. */
  private writesOf(s: ts.Symbol, d: ts.Declaration, name: string): Write[] | undefined {
    if (!this.writes.has(s)) this.writes.set(s, this.findWrites(s, d, name));
    return this.writes.get(s);
  }

  private findWrites(s: ts.Symbol, d: ts.Declaration, name: string): Write[] | undefined {
    const all: Write[] = [];
    let plain = true;
    const isPlace = (p: ts.Node): p is ts.BinaryExpression => ts.isBinaryExpression(p) && p.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && p.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
    const visit = (n: ts.Node): void => {
      if (ts.isIdentifier(n) && n.text === name && n.parent !== d && this.p.meaning(n).symbol === s) {
        const x = whole(n);
        const up = x.parent;
        if (isPlace(up) && up.left === x) {
          const kind = up.operatorToken.kind;
          if (kind === ts.SyntaxKind.EqualsToken || kind === ts.SyntaxKind.PlusEqualsToken) all.push({ node: up, value: up.right, adds: kind === ts.SyntaxKind.PlusEqualsToken, member: undefined });
          else plain = false;
        } else if (ts.isPostfixUnaryExpression(up) || (ts.isPrefixUnaryExpression(up) && /^(\+\+|--)/.test(up.getText()))) plain = false;
        else if ((ts.isPropertyAccessExpression(up) || ts.isElementAccessExpression(up)) && up.expression === x && isPlace(up.parent) && up.parent.left === up) {
          const member = ts.isPropertyAccessExpression(up) ? up.name.text : ts.isStringLiteralLike(up.argumentExpression) ? up.argumentExpression.text : undefined;
          if (member === undefined || up.parent.operatorToken.kind !== ts.SyntaxKind.EqualsToken) plain = false;
          else all.push({ node: up.parent, value: up.parent.right, adds: false, member });
        } else if (ts.isCallExpression(up) && up.expression !== x && this.fills(up, up.arguments.findIndex((a) => a === x))) plain = false;
        else {
          // `({ url } = x)`, `[url] = x` and `for (url of x)`.
          let o: ts.Node = x;
          while (ts.isPropertyAssignment(o.parent) || ts.isShorthandPropertyAssignment(o.parent) || ts.isObjectLiteralExpression(o.parent) || ts.isArrayLiteralExpression(o.parent) || ts.isSpreadElement(o.parent)) o = o.parent;
          if (o !== x && isPlace(whole(o).parent) && (whole(o).parent as ts.BinaryExpression).left === whole(o)) plain = false;
          if (ts.isForOfStatement(o.parent) && o.parent.initializer === o) plain = false;
        }
      }
      ts.forEachChild(n, visit);
    };
    let scope: ts.Node = d;
    while (!ts.isSourceFile(scope) && !ts.isFunctionLike(scope)) scope = scope.parent;
    visit(scope);
    return plain ? all : undefined;
  }

  /** Whether a call puts something into the object that it gets there. Of the functions of the repository only the first one is looked at. */
  private fills(call: ts.CallExpression, i: number): boolean {
    if (/^(Object\.(assign|defineProperty|defineProperties)|Reflect\.set)$/.test(call.expression.getText())) return i === 0;
    const d = this.checker.getResolvedSignature(call)?.declaration;
    const code = d && this.codeOf(d);
    const to = code && this.names.isInside(code) ? this.p.parametersOf(code)[i] : undefined;
    if (!to || !ts.isIdentifier(to.name)) return false;
    const s = this.checker.getSymbolAtLocation(to.name);
    if (!s || this.running.has(to)) return false;
    this.running.add(to);
    try { return this.writesOf(s, to, to.name.text)?.some((w) => w.member !== undefined) ?? true; } finally { this.running.delete(to); }
  }

  /** What a variable has at this place: it goes from change to change, as the code does. */
  private changed(s: ts.Symbol, d: ts.VariableDeclaration | ts.ParameterDeclaration | ts.BindingElement, name: string, use: ts.Expression, path: readonly string[], first: () => Option[] | undefined): Option[] {
    const start = (): Option[] => first() ?? this.opaque(use, path);
    const isConst = !ts.isParameter(d) && (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) !== 0;
    if (isConst && !path.length && !this.isAddress(use)) return start();
    const writes = this.writesOf(s, d, name);
    if (!writes || (!path.length && writes.some((w) => /^(pathname|href|host|hostname)$/.test(w.member ?? "") && this.isAddress(use)))) return this.opaque(use, path);
    const mine = writes.filter((w) => (w.member === undefined || w.member === path[0]) && !within(use, w.node));
    if (!mine.length) return start();
    const home = functionOf(d);
    const rest = (w: Write): readonly string[] => (w.member === undefined ? path : path.slice(1));
    const inOrder = mine.every((w) => functionOf(w.node) === home) && (functionOf(use) === home || !mine.some((w) => w.node.pos > use.pos));
    const isEmpty = ts.isVariableDeclaration(d) && !d.initializer && !path.length;
    let now: Option[] = isEmpty ? [] : start();
    if (!inOrder) {
      if (this.running.has(d)) return [one(unknown("any"))];
      this.running.add(d);
      try {
        for (const w of mine) now.push(...(w.adds ? [one(unknown("any"))] : this.settle(this.of(w.value, rest(w)), use).map((o) => ({ ...o, when: always }))));
        return now.map((o) => ({ ...o, when: always }));
      } finally { this.running.delete(d); }
    }
    const loopOf = (n: ts.Node): ts.Node | undefined => { let l = n.parent; while (l && l !== home && !isLoop(l)) l = l.parent; return l && l !== home && isLoop(l) && !within(d, l) ? l : undefined; };
    for (const w of mine) {
      const before = w.node.pos < use.pos;
      const loop = loopOf(w.node);
      // What stands below runs before this only in a loop.
      if (!before && !(loop && within(use, loop))) continue;
      const guards = this.guards(w.node, home);
      const value = w.adds ? concat(now, loop ? concat(this.of(w.value), [one(unknown("any"))]) : this.of(w.value)) : this.of(w.value, rest(w));
      const block = statementOf(w.node)?.parent;
      const surely = before && block !== undefined && within(use, block) && !ts.isCaseOrDefaultClause(block);
      now = surely ? value : [...this.unless(guards.length === 1 && isDirect(w.node) ? guards : [], now), ...this.under(guards, value)];
      now = this.limit(now);
    }
    return now.length ? now : [one(nothing)];
  }

  // ### Files

  private readonly found = new Map<string, ts.Identifier[]>();

  /** Each place where the code of the repository writes this name. */
  findNames(name: string): ts.Identifier[] {
    let all = this.found.get(name);
    if (all) return all;
    this.found.set(name, (all = []));
    const mine = all;
    if (!name) return mine;
    for (const sf of this.p.program.getSourceFiles()) {
      if (sf.isDeclarationFile || this.names.inside(sf.fileName) === undefined || !sf.text.includes(name)) continue;
      const visit = (n: ts.Node): void => { if (ts.isIdentifier(n) && n.text === name) mine.push(n); ts.forEachChild(n, visit); };
      visit(sf);
    }
    return mine;
  }
}

/** The parameter that is all of this value. */
const soleSlot = (v: Value): Slot | undefined => (v.bits?.length === 1 && isSlot(v.bits[0]!) ? v.bits[0] : undefined);

/** Whether a value counts as true, if that is known. */
function truth(v: Value): boolean | undefined {
  if (v.is !== undefined) return v.is;
  if (!v.bits) return false;
  if (v.made || v.bits.some((b) => typeof b === "string")) return true;
  return v.bits.length ? undefined : false;
}

/** Whether a value is this text, `null` for nothing, or counts as true if no text is asked for. */
function decided(v: Value, equals: string | null | undefined): boolean | undefined {
  if (equals === undefined) return truth(v);
  if (!v.bits) return equals === null;
  const t = known(v);
  return t !== undefined ? t === equals : equals === null && v.bits.some((b) => typeof b === "string") ? false : undefined;
}

function put(v: Value, f: ts.Node, at: (s: Slot) => Value): Value {
  if (!v.bits) return v;
  // All of it is the parameter, so it can also be nothing.
  const sole = soleSlot(v);
  if (sole) return sole.param.parent === f ? at(sole) : v;
  return { ...v, bits: v.bits.flatMap((x) => (isSlot(x) && x.param.parent === f ? at(x).bits ?? [{ unknown: "any" as const }] : [x])) };
}

/** Whether nothing after this statement runs. */
const leaves = (s: ts.Statement): boolean => ts.isReturnStatement(s) || ts.isThrowStatement(s) || ts.isBreakStatement(s) || ts.isContinueStatement(s) || (ts.isBlock(s) && s.statements.length > 0 && leaves(s.statements.at(-1)!));
const statementOf = (n: ts.Node): ts.Statement | undefined => { const up = whole(n).parent; return ts.isExpressionStatement(up) ? up : undefined; };
/** Whether this runs whenever the branch of the `if` around it does. */
const isDirect = (n: ts.Node): boolean => { const s = statementOf(n); return !!s && (ts.isIfStatement(s.parent) || (ts.isBlock(s.parent) && ts.isIfStatement(s.parent.parent)) || ts.isCaseOrDefaultClause(s.parent)); };
