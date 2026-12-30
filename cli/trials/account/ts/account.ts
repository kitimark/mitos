// The accountant: a walk that is apart from the rules. It lists each place where code can be named, called, read, put or handed over,
// and says which way has to be there (`owe`). At the end each one that the links do not give is a hole. It prints no link itself.
//
// `fate` has a case for each kind of syntax that an expression can stand in. A kind without a case is an error of the compiler,
// and a hole when the reader runs with a newer TypeScript.
import ts from "typescript";
import { bare, isAssignment, isBody, isFunctionValue, memberName, whole } from "./names.js";
import type { Owner, Program } from "./program.js";

/** `mention`: a name is written. `member`: `x.f` by type. `put`: a value goes to a known place. `list`: it goes to a place without a name, and is
 * read from one. `library`: a library or the language can run a member of what it gets, or later what it kept. `any`: only with a value of type any.
 * `form`: syntax that has no case. */
export type Kind = "mention" | "type" | "member" | "put" | "list" | "library" | "later" | "any" | "form";
export interface Owed { kind: Kind; from: string[]; to: readonly string[]; at: string; what: string }

type Fate =
  | { is: "looked at" }               // nobody gets it: a condition, `x.f`, a call of it, a comparison
  | { is: "text" }                    // it is made a text, a number or a key
  | { is: "through"; of: ts.Expression } // the expression around it has the same value
  | { is: "gone through" }            // `for … of`, `...x`, `yield*`, `[a] = x`
  | { is: "awaited" }
  | { is: "kept here" }               // a variable, a result or a base class of the code that writes it, which has a link to it
  | { is: "put"; at: ts.Node | undefined }
  | { is: "in a list" }
  | { is: "member"; of: ts.ObjectLiteralElementLike }
  | { is: "given"; to: ts.CallExpression | ts.NewExpression | ts.TaggedTemplateExpression }
  | { is: "shown" }                   // JSX
  | { is: "unknown" };

const S = ts.SyntaxKind;
/** Kinds that never have an expression right under them: tokens, types, names and lists of statements. */
type Never = Exclude<ts.SyntaxKind, ExpressionHolder>;
type ExpressionHolder =
  | ts.SyntaxKind.PropertyAccessExpression | ts.SyntaxKind.ElementAccessExpression | ts.SyntaxKind.CallExpression | ts.SyntaxKind.NewExpression
  | ts.SyntaxKind.TaggedTemplateExpression | ts.SyntaxKind.TemplateSpan | ts.SyntaxKind.ConditionalExpression | ts.SyntaxKind.BinaryExpression
  | ts.SyntaxKind.PrefixUnaryExpression | ts.SyntaxKind.PostfixUnaryExpression | ts.SyntaxKind.DeleteExpression | ts.SyntaxKind.TypeOfExpression
  | ts.SyntaxKind.VoidExpression | ts.SyntaxKind.AwaitExpression | ts.SyntaxKind.YieldExpression | ts.SyntaxKind.SpreadElement
  | ts.SyntaxKind.ArrowFunction | ts.SyntaxKind.ReturnStatement | ts.SyntaxKind.ThrowStatement | ts.SyntaxKind.VariableDeclaration
  | ts.SyntaxKind.Parameter | ts.SyntaxKind.BindingElement | ts.SyntaxKind.PropertyDeclaration | ts.SyntaxKind.PropertyAssignment
  | ts.SyntaxKind.ShorthandPropertyAssignment | ts.SyntaxKind.SpreadAssignment | ts.SyntaxKind.ArrayLiteralExpression | ts.SyntaxKind.ComputedPropertyName
  | ts.SyntaxKind.ExpressionWithTypeArguments | ts.SyntaxKind.Decorator | ts.SyntaxKind.ExportAssignment | ts.SyntaxKind.EnumMember
  | ts.SyntaxKind.ExpressionStatement | ts.SyntaxKind.IfStatement | ts.SyntaxKind.DoStatement | ts.SyntaxKind.WhileStatement | ts.SyntaxKind.ForStatement
  | ts.SyntaxKind.ForInStatement | ts.SyntaxKind.ForOfStatement | ts.SyntaxKind.SwitchStatement | ts.SyntaxKind.WithStatement | ts.SyntaxKind.CaseClause
  | ts.SyntaxKind.JsxExpression | ts.SyntaxKind.JsxSpreadAttribute | ts.SyntaxKind.JsxOpeningElement | ts.SyntaxKind.JsxSelfClosingElement
  | ts.SyntaxKind.JsxClosingElement | ts.SyntaxKind.JsxElement | ts.SyntaxKind.JsxFragment | ts.SyntaxKind.JsxAttribute | ts.SyntaxKind.HeritageClause
  | ts.SyntaxKind.ParenthesizedExpression | ts.SyntaxKind.AsExpression | ts.SyntaxKind.SatisfiesExpression | ts.SyntaxKind.NonNullExpression
  | ts.SyntaxKind.TypeAssertionExpression | ts.SyntaxKind.ExternalModuleReference | ts.SyntaxKind.ImportDeclaration | ts.SyntaxKind.ExportDeclaration
  | ts.SyntaxKind.ArrayBindingPattern | ts.SyntaxKind.ModuleDeclaration;

/** What happens to the value of `e`, by what it stands in. */
export function fate(e: ts.Expression): Fate {
  const p = e.parent as ts.Node & { kind: ExpressionHolder };
  const n = p as ts.Node;
  const looked: Fate = { is: "looked at" }, unknown: Fate = { is: "unknown" }, here: Fate = { is: "kept here" };
  switch (p.kind) {
    case S.ParenthesizedExpression: case S.AsExpression: case S.SatisfiesExpression: case S.NonNullExpression: case S.TypeAssertionExpression:
      return { is: "through", of: n as ts.Expression };
    case S.PropertyAccessExpression: return looked;
    case S.ElementAccessExpression: return (n as ts.ElementAccessExpression).expression === e ? looked : { is: "text" };
    case S.CallExpression: case S.NewExpression: return (n as ts.CallExpression).expression === e ? looked : { is: "given", to: n as ts.CallExpression };
    case S.TaggedTemplateExpression: return looked;
    case S.TemplateSpan: return ts.isTaggedTemplateExpression(n.parent.parent) ? { is: "given", to: n.parent.parent } : { is: "text" };
    case S.ConditionalExpression: return (n as ts.ConditionalExpression).condition === e ? looked : { is: "through", of: n as ts.Expression };
    case S.BinaryExpression: return inBinary(e, n as ts.BinaryExpression);
    case S.PrefixUnaryExpression: return (n as ts.PrefixUnaryExpression).operator === S.ExclamationToken ? looked : { is: "text" };
    case S.PostfixUnaryExpression: return { is: "text" };
    case S.DeleteExpression: case S.TypeOfExpression: case S.VoidExpression: return looked;
    case S.AwaitExpression: return { is: "awaited" };
    case S.YieldExpression: return (n as ts.YieldExpression).asteriskToken ? { is: "gone through" } : here;
    case S.SpreadElement: case S.ForOfStatement: return { is: "gone through" };
    case S.ArrowFunction: case S.ReturnStatement: case S.ThrowStatement: return here;
    case S.VariableDeclaration: return ts.isArrayBindingPattern((n as ts.VariableDeclaration).name) ? { is: "gone through" } : here;
    case S.Parameter: case S.BindingElement: case S.PropertyDeclaration: return here;
    case S.PropertyAssignment: return isTarget(n.parent) ? looked : { is: "member", of: n as ts.PropertyAssignment };
    case S.ShorthandPropertyAssignment: return isTarget(n.parent) ? looked : (n as ts.ShorthandPropertyAssignment).name === e ? { is: "member", of: n as ts.ShorthandPropertyAssignment } : here;
    case S.SpreadAssignment: return looked; // the members keep the place where they are declared. A getter runs, see `spread`
    case S.ArrayLiteralExpression: return isTarget(n) ? looked : { is: "in a list" };
    case S.ComputedPropertyName: return { is: "text" };
    case S.ExpressionWithTypeArguments: case S.HeritageClause: case S.Decorator: case S.ExportAssignment: return here;
    case S.EnumMember: case S.ExpressionStatement: case S.IfStatement: case S.DoStatement: case S.WhileStatement: case S.ForStatement: return looked;
    case S.ForInStatement: case S.SwitchStatement: case S.WithStatement: case S.CaseClause: return looked;
    case S.JsxExpression: case S.JsxSpreadAttribute: case S.JsxOpeningElement: case S.JsxSelfClosingElement: case S.JsxClosingElement:
    case S.JsxElement: case S.JsxFragment: case S.JsxAttribute: return { is: "shown" };
    case S.ExternalModuleReference: case S.ImportDeclaration: case S.ExportDeclaration: return looked;
    case S.ArrayBindingPattern: case S.ModuleDeclaration: return looked; // `[, a]`, and the text in `declare module "x"`
    default: { const left: never = p.kind; void left; return unknown; }
  }
}

/** Each operator by itself, so that a new one is an error. */
function inBinary(e: ts.Expression, n: ts.BinaryExpression): Fate {
  const looked: Fate = { is: "looked at" }, text: Fate = { is: "text" };
  const op = n.operatorToken.kind;
  switch (op) {
    case S.EqualsToken: case S.QuestionQuestionEqualsToken: case S.BarBarEqualsToken: case S.AmpersandAmpersandEqualsToken: return n.left === e ? looked : { is: "put", at: n.left };
    case S.BarBarToken: case S.QuestionQuestionToken: return { is: "through", of: n };
    case S.AmpersandAmpersandToken: case S.CommaToken: return n.right === e ? { is: "through", of: n } : looked;
    case S.EqualsEqualsEqualsToken: case S.ExclamationEqualsEqualsToken: case S.InstanceOfKeyword: return looked;
    case S.EqualsEqualsToken: case S.ExclamationEqualsToken: case S.InKeyword: case S.LessThanToken: case S.LessThanEqualsToken: case S.GreaterThanToken: case S.GreaterThanEqualsToken:
    case S.PlusToken: case S.MinusToken: case S.AsteriskToken: case S.AsteriskAsteriskToken: case S.SlashToken: case S.PercentToken: case S.LessThanLessThanToken:
    case S.GreaterThanGreaterThanToken: case S.GreaterThanGreaterThanGreaterThanToken: case S.AmpersandToken: case S.BarToken: case S.CaretToken:
    case S.PlusEqualsToken: case S.MinusEqualsToken: case S.AsteriskEqualsToken: case S.AsteriskAsteriskEqualsToken: case S.SlashEqualsToken: case S.PercentEqualsToken:
    case S.LessThanLessThanEqualsToken: case S.GreaterThanGreaterThanEqualsToken: case S.GreaterThanGreaterThanGreaterThanEqualsToken: case S.AmpersandEqualsToken: case S.BarEqualsToken: case S.CaretEqualsToken:
      return text;
    default: { const left: never = op; void left; return { is: "unknown" }; }
  }
}

/** `[a.f, b] = x` */
function isTarget(n: ts.Node): boolean {
  const p = whole(n).parent;
  if (isAssignment(p)) return p.left === whole(n);
  if (ts.isForOfStatement(p)) return p.initializer === whole(n);
  return (ts.isPropertyAssignment(p) && isTarget(p.parent)) || (ts.isArrayLiteralExpression(p) && isTarget(p)) || ((ts.isSpreadElement(p) || ts.isSpreadAssignment(p)) && isTarget(p.parent));
}

const protocol = new Set(["toString", "toLocaleString", "valueOf", "toJSON", "then", "next", "return", "throw", "@@toPrimitive", "@@iterator", "@@asyncIterator", "@@toStringTag", "@@dispose", "@@asyncDispose", "@@hasInstance", "@@species", "constructor"]);
/** Libraries that run what they get right away or never keep it for another call. What is not here can run it later. */
const atOnce = /^(Readonly)?(Array|Map|Set|WeakMap|WeakSet)$|^(Promise|PromiseLike|PromiseConstructor|String|RegExp|Number|Math|JSON|Object|ObjectConstructor|ArrayConstructor|Iterator|Generator|Function|CallableFunction|NewableFunction|MapConstructor|SetConstructor|DateConstructor|Date|Reflect|Console)$/;

interface Member { name: string; of: ts.Type; member: ts.Node; to: () => Owner; isGetter: boolean; loose: boolean }
interface Kept { type: ts.Type; to: Owner; at: string }

export class Account {
  readonly owed: Owed[] = [];
  /** How often each kind of place was met. */
  readonly met: Record<string, number> = {};
  private readonly members = new Map<string, Member[]>();
  private readonly getters: Member[] = [];
  /** Members of classes that take the place of one of a library. */
  private readonly replacing: Member[] = [];
  private readonly fits = new Map<ts.Type, Map<string, Member[]>>();
  private readonly generators: { type: ts.Type; to: Owner }[] = [];
  private readonly listed: Kept[] = [];
  private readonly reads: { type: ts.Type; from: string[]; at: string; what: string }[] = [];
  private readonly later: { of: ts.Symbol; to: Owner }[] = [];
  private readonly runs: { of: ts.Symbol; from: string[]; at: string; what: string }[] = [];
  private readonly checker: ts.TypeChecker;

  constructor(private readonly p: Program) { this.checker = p.checker; }

  run(files: readonly ts.SourceFile[]): void {
    const skip = process.env["SKIP"] ? new RegExp(process.env["SKIP"]) : undefined;
    files = files.filter((sf) => !skip?.test(sf.fileName));
    for (const sf of this.p.program.getSourceFiles()) if (this.p.names.isInside(sf) && !skip?.test(sf.fileName)) this.collect(sf);
    for (const all of this.members.values()) for (const m of all) {
      if (m.isGetter) this.getters.push(m);
      if (ts.isClassElement(m.member) && ts.isClassLike(m.member.parent) && (m.of.getBaseTypes() ?? []).some((b) => this.checker.getPropertyOfType(b, m.name)?.declarations?.some((d) => !this.inside(d)))) this.replacing.push(m);
    }
    for (const sf of files) this.walk(sf);
    this.close();
  }

  /** The code around this node: the named thing, and each function without a name that can have got one. */
  private from(n: ts.Node): string[] {
    const all = [...this.p.names.of(n)];
    for (let up: ts.Node = n; !ts.isSourceFile(up); up = up.parent) if (isBody(up) && !this.p.names.isNamed(up)) all.push(this.p.names.value(up));
    return all;
  }
  private owe(kind: Kind, n: ts.Node, to: Owner, what: string, from = this.from(n)): void {
    if (!to.length) return;
    // What is printed already, and what was owed before, is not kept.
    let id = this.ids.get(to);
    if (id === undefined) { const key = to.join("\n"); id = this.texts.get(key); if (id === undefined) this.texts.set(key, (id = this.texts.size)); this.ids.set(to, id); }
    const left = from.filter((f) => {
      const k = `${f}\n${id}`;
      if (this.asked.has(k)) return false;
      this.asked.add(k);
      return !to.every((t) => t === f || this.p.out.hasUse(f, t));
    });
    if (left.length) this.owed.push({ kind, from: left, to, at: this.p.at(n), what });
  }
  private readonly ids = new WeakMap<readonly string[], number>();
  private readonly texts = new Map<string, number>();
  private readonly asked = new Set<string>();
  private type(e: ts.Node): ts.Type { return this.checker.getTypeAtLocation(e); }
  private inside(d: ts.Node): boolean { return this.p.names.isInside(d); }

  // ### What there is

  private collect(n: ts.Node): void {
    if ((ts.isClassElement(n) && ts.isClassLike(n.parent)) || (ts.isObjectLiteralElement(n) && ts.isObjectLiteralExpression(n.parent))) {
      const name = memberName(n.name);
      const t = name === undefined ? undefined : this.type(n);
      const isGetter = ts.isAccessor(n);
      if (name !== undefined && t && (isGetter || ts.isMethodDeclaration(n) || this.p.callable(t) || (this.p.isAny(t) && !ts.isClassElement(n)))) {
        const c = n.parent as ts.ClassLikeDeclaration | ts.ObjectLiteralExpression;
        const isStatic = ts.isClassLike(c) && (ts.getCombinedModifierFlags(n as ts.Declaration) & ts.ModifierFlags.Static) !== 0;
        const own = this.type(c);
        const of = ts.isClassLike(c) && !isStatic ? (own.getConstructSignatures()[0]?.getReturnType() ?? (c.name ? this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(c.name)!) : own)) : own;
        const to = once((): Owner => (ts.isPropertyAssignment(n) ? this.contents(n.initializer) : ts.isShorthandPropertyAssignment(n) ? this.contents(n.name) : this.p.declared(n)));
        const w = ts.isObjectLiteralExpression(c) ? fate(c) : undefined;
        const loose = w !== undefined && w.is === "given" && !this.inside(this.checker.getResolvedSignature(w.to)?.declaration ?? c);
        const list = this.members.get(name) ?? [];
        list.push({ name, of, member: n, to, isGetter, loose });
        this.members.set(name, list);
      }
    }
    if (ts.isCallExpression(n)) this.reflect(n);
    // `x.f = g`, where the type of `x` does not say that it is a place for code.
    if (isAssignment(n) && (ts.isPropertyAccessExpression(n.left) || ts.isElementAccessExpression(n.left))) {
      const name = ts.isPropertyAccessExpression(n.left) ? n.left.name.text : memberName(n.left.argumentExpression);
      const of = this.type(n.left.expression);
      if (name !== undefined && (this.p.isCallable(n.right) || this.p.isAny(this.type(n.right)))) {
        const list = this.members.get(name) ?? [];
        list.push({ name, of, member: n, to: once(() => this.contents(n.right)), isGetter: false, loose: this.p.isAny(of) });
        this.members.set(name, list);
      }
    }
    if ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && n.asteriskToken && n.body) {
      const r = this.type(n).getCallSignatures()[0]?.getReturnType();
      // It runs when somebody asks for the next value, and then its parameters run too.
      if (r) this.generators.push({ type: r, to: [...this.p.declared(n), ...n.parameters.flatMap((x) => this.p.parameter(x) ?? [])] });
    }
    ts.forEachChild(n, (c) => this.collect(c));
  }

  /** `Object.defineProperty(x, k, { get })`: each member of `x` can be what is in there. */
  private reflect(n: ts.CallExpression): void {
    const f = bare(n.expression);
    const [x, ...rest] = n.arguments;
    if (!x || !ts.isPropertyAccessExpression(f) || !/^(Object|Reflect)\.(defineProperty|defineProperties|setPrototypeOf|set|create|assign)$/.test(f.getText())) return;
    const of = this.type(bare(x));
    const to = once((): Owner => rest.flatMap((a) => (this.p.isCallable(a) ? this.p.functions(a) : [...this.within(this.type(bare(a)))].flatMap((t) => this.checker.getPropertiesOfType(t)).flatMap((s) => (s.declarations ?? []).filter((d) => this.inside(d) && this.p.callable(this.checker.getTypeOfSymbol(s))).flatMap((d) => (ts.isPropertyAssignment(d) ? this.p.functions(d.initializer) : this.p.declared(d)))))));
    for (const s of this.checker.getPropertiesOfType(of)) {
      const list = this.members.get(s.name) ?? [];
      list.push({ name: s.name, of, member: n, to, isGetter: false, loose: false });
      this.members.set(s.name, list);
    }
  }

  /** The members named `name` that a value of this type can have. */
  private fitting(t: ts.Type, name: string): Member[] {
    const all = this.members.get(name);
    if (!all) return [];
    let known = this.fits.get(t);
    if (!known) this.fits.set(t, (known = new Map()));
    let found = known.get(name);
    if (found) return found;
    const want = this.checker.getApparentType(this.checker.getNonNullableType(t));
    const s = this.checker.getPropertyOfType(want, name);
    found = all.filter((m) => {
      if (s?.declarations?.includes(m.member as ts.Declaration)) return true;
      if (this.checker.isTypeAssignableTo(m.of, want)) return true;
      // What a library gets can become a part of another object: `Object.assign(x, { f })`.
      return m.loose && s !== undefined && this.checker.isTypeAssignableTo(this.type(isAssignment(m.member) ? m.member.right : m.member), this.checker.getTypeOfSymbol(s));
    });
    known.set(name, found);
    return found;
  }

  // ### The walk

  private walk(n: ts.Node): void {
    if (ts.isTypeQueryNode(n)) return this.typeQuery(n);
    if (ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n) || (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n))) return this.inType(n);
    if (ts.isImportDeclaration(n) || ts.isExportDeclaration(n)) return;
    if (ts.isExpression(n) && !this.isName(n)) this.expression(n);
    if (ts.isObjectBindingPattern(n)) for (const e of n.elements) { const k = memberName(e.propertyName ?? e.name); if (k !== undefined && !e.dotDotDotToken) this.member(e, this.type(n), k, undefined); else this.spread(n, this.type(n)); }
    if (ts.isVariableDeclarationList(n) && (n.flags & ts.NodeFlags.BlockScoped) >= ts.NodeFlags.Using) for (const d of n.declarations) for (const k of ["@@dispose", "@@asyncDispose"]) this.member(d, this.type(d), k, undefined);
    ts.forEachChild(n, (c) => this.walk(c));
  }

  private inType(n: ts.Node): void { ts.forEachChild(n, (c) => (ts.isTypeQueryNode(c) ? this.typeQuery(c) : this.inType(c))); }

  /** An identifier that is only the name of something. */
  private isName(n: ts.Expression): boolean {
    if (!ts.isIdentifier(n) && !ts.isPrivateIdentifier(n)) return false;
    const p = n.parent;
    if (ts.isShorthandPropertyAssignment(p)) return false;
    return ("name" in p && p.name === n) || ("propertyName" in p && p.propertyName === n) || ts.isLabeledStatement(p) || ts.isBreakOrContinueStatement(p) || ts.isMetaProperty(p) || ts.isJsxAttribute(p) || ts.isJsxNamespacedName(p) || ts.isQualifiedName(p);
  }

  private expression(e: ts.Expression): void {
    if (ts.isIdentifier(e)) this.mention(e);
    if (ts.isPropertyAccessExpression(e)) this.member(e, this.type(e.expression), e.name.text, e.expression);
    if (ts.isElementAccessExpression(e)) {
      const k = this.type(e.argumentExpression);
      if (k.isStringLiteral()) this.member(e, this.type(e.expression), k.value, e.expression);
    }
    if (ts.isCallExpression(e) || ts.isNewExpression(e)) this.library(e);
    if (ts.isSpreadAssignment(e.parent) && !isTarget(e.parent.parent)) this.spread(e, this.type(e));
    if (this.isRead(e)) this.reads.push({ type: this.type(e), from: [...this.from(e), this.p.names.value(e)], at: this.p.at(e), what: text(e) });
    const f = fate(e);
    // What a generator or a callback of a library gives back goes to who asked for it.
    if (f.is === "kept here" && (ts.isYieldExpression(e.parent) || this.inCallback(e))) this.keep(e);
    if (f.is === "kept here" && inAsync(e)) this.language(e, ["then"], "awaits");
    this.met[f.is] = (this.met[f.is] ?? 0) + 1;
    switch (f.is) {
      case "looked at": case "through": case "kept here": case "shown": return;
      case "text": return this.language(e, ["toString", "valueOf", "@@toPrimitive", "@@toStringTag"], "makes a text of");
      case "awaited": return this.language(e, ["then"], "awaits");
      case "gone through": return this.gone(e);
      case "put": return this.put(e, f.at!);
      case "in a list": return this.keep(e);
      case "member": return void (this.isKeyed(f.of) && this.keep(e));
      case "given": return this.given(e, f.to);
      case "unknown": return this.owe("form", e, ["*"], `${ts.SyntaxKind[e.parent.kind]} has no case`);
    }
  }

  private mention(id: ts.Identifier): void {
    const { symbol } = this.p.meaning(id);
    for (const d of this.p.code(symbol)) if (this.inside(d) && !ts.isParameter(d)) this.owe("mention", id, this.p.names.of(d), id.text);
  }

  private typeQuery(n: ts.TypeQueryNode): void {
    const s = this.checker.getSymbolAtLocation(n.exprName);
    for (const d of this.p.code(s && this.p.behind(s))) if (this.inside(d)) this.owe("type", n, this.p.names.of(d), n.getText());
  }

  /** `x.name`, in any way that it can be written. */
  private member(n: ts.Node, t: ts.Type, name: string, of: ts.Expression | undefined): void {
    if (!this.members.has(name) || this.p.isAny(t)) return; // for an `any` the rules give a hole by the name
    const e = of && bare(of);
    if (e && (e.kind === S.SuperKeyword || (ts.isNewExpression(e) && this.p.named(bare(e.expression))?.declarations?.some(ts.isClassLike)))) return; // the value is known
    for (const m of this.fitting(t, name)) this.owe("member", n, m.to(), name);
  }

  private spread(n: ts.Node, t: ts.Type): void {
    for (const s of this.checker.getPropertiesOfType(this.checker.getNonNullableType(t))) for (const m of this.members.get(s.name) ?? []) if (m.isGetter && this.checker.isTypeAssignableTo(m.of, t)) this.owe("library", n, m.to(), "..." + s.name);
  }

  /** A value goes to a place that has a name, or to one that has none. */
  private put(e: ts.Expression, left: ts.Node): void {
    const l = bare(left as ts.Expression);
    if (ts.isObjectLiteralExpression(l)) {
      for (const m of l.properties) { const k = memberName(m.name); if (k !== undefined) this.member(m, this.type(e), k, undefined); }
      return;
    }
    if (this.saysNothing(this.type(e)) && !ts.isIdentifier(l)) return void this.listed.push({ type: this.type(e), to: this.p.names.of(e), at: this.p.at(e) });
    if (!this.hasCode(e)) return;
    const places = this.p.code(this.p.named(l)).filter((d) => this.inside(d));
    if (places.length) for (const d of places) this.owe("put", e, this.p.functions(e), text(l), [...this.p.names.of(d)]);
    else if (ts.isIdentifier(l) && !this.p.names.hasOwn(this.p.meaning(l).symbol?.declarations?.[0] ?? l)) return; // a variable of this code
    else this.keep(e);
  }

  /** A type parameter or `unknown`: it can be code, and the type does not say so. */
  private saysNothing(t: ts.Type): boolean { const x = this.checker.getNonNullableType(t); return ((t.flags | x.flags) & (ts.TypeFlags.Unknown | ts.TypeFlags.TypeParameter)) !== 0 || (t.isUnionOrIntersection() && t.types.some((y) => (y.flags & ts.TypeFlags.TypeParameter) !== 0 || (y.isIntersection() && this.saysNothing(y)))); }

  private hasCode(e: ts.Expression): boolean { return this.p.isCallable(e) || (this.p.isAny(this.type(e)) && this.contents(e).length > 0); }

  private inCallback(e: ts.Expression): boolean {
    if (!ts.isArrowFunction(e.parent) && !ts.isReturnStatement(e.parent)) return false;
    let up: ts.Node = e.parent;
    while (!ts.isSourceFile(up) && !ts.isFunctionLike(up)) up = up.parent;
    const w = isFunctionValue(up) ? fate(whole(up) as ts.Expression) : undefined;
    const d = w?.is === "given" ? this.checker.getResolvedSignature(w.to)?.declaration : undefined;
    return d !== undefined && !this.inside(d);
  }

  /** Whether this type has a type parameter in it, but for one of a callback. */
  private isGeneric(n: ts.TypeNode): boolean {
    const visit = (x: ts.Node): boolean => {
      if (ts.isFunctionTypeNode(x) || ts.isConstructorTypeNode(x)) return false;
      if (x.kind === S.AnyKeyword || x.kind === S.UnknownKeyword) return true;
      if (ts.isTypeReferenceNode(x) && (this.checker.getTypeFromTypeNode(x).flags & ts.TypeFlags.Instantiable) !== 0) return true;
      return ts.forEachChild(x, visit) ?? false;
    };
    return visit(n);
  }

  /** The functions in a value. Of an `any` only what is found. */
  private contents(e: ts.Expression): Owner { return this.p.isAny(this.type(e)) ? this.p.functions(e).filter((x) => !/\.func@\d+:\d+$/.test(x)) : this.p.functions(e); }

  private keep(e: ts.Expression): void { if (this.hasCode(e)) this.listed.push({ type: this.type(bare(e)), to: this.contents(e), at: this.p.at(e) }); }

  /** `{ a: f }` that somebody can read with a key that is computed. */
  private isKeyed(m: ts.ObjectLiteralElementLike): boolean {
    const want = this.checker.getContextualType(m.parent as ts.ObjectLiteralExpression);
    return m.name === undefined || memberName(m.name) === undefined || (want !== undefined && !this.p.isAny(want) && this.checker.getIndexInfosOfType(want).length > 0);
  }

  /** A function that comes out of a list, a map or a library. */
  private isRead(e: ts.Expression): boolean {
    if (ts.isElementAccessExpression(e)) return !(isAssignment(e.parent) && e.parent.left === e) && !(ts.isStringLiteralLike(e.argumentExpression) && this.checker.getSymbolAtLocation(e.argumentExpression)?.declarations?.length) && this.plainly(e);
    // `x as F`, where nobody knows what `x` is.
    if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e)) { const t = this.type(e.expression); return (this.p.isAny(t) || this.saysNothing(t)) && this.plainly(e); }
    if (ts.isCallExpression(e)) {
      const d = this.checker.getResolvedSignature(e)?.declaration;
      if (d === undefined || !this.plainly(e)) return false;
      return !this.inside(d) || (!ts.isJSDocSignature(d) && this.saysNothing(this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(d)!)));
    }
    if (ts.isPropertyAccessExpression(e)) { const d = this.checker.getSymbolAtLocation(e.name)?.valueDeclaration; return d !== undefined && this.inside(d) && this.plainly(e) && this.saysNothing(this.type(d)); }
    if (!ts.isIdentifier(e) || this.isName(e)) return false;
    return (this.p.meaning(e).symbol?.declarations ?? []).some((d) =>
      (ts.isVariableDeclaration(d) && ts.isForOfStatement(d.parent.parent)) || (ts.isBindingElement(d) && ts.isArrayBindingPattern(d.parent)) ||
      (ts.isParameter(d) && isFunctionValue(d.parent) && !this.p.isNamedFunction(d.parent) && ts.isCallExpression(whole(d.parent).parent))) && this.plainly(e);
  }
  private plainly(e: ts.Expression): boolean { const t = this.type(e); return !this.p.isAny(t) && this.p.callable(t); }

  // ### What a library and the language do

  private given(e: ts.Expression, call: ts.CallExpression | ts.NewExpression | ts.TaggedTemplateExpression): void {
    const sig = this.checker.getResolvedSignature(call);
    const d = sig?.declaration;
    const args = ts.isTaggedTemplateExpression(call) ? [] : call.arguments ?? [];
    if (d && this.inside(d)) {
      // A parameter is a place of the function that has it.
      if (ts.isJSDocSignature(d) || !this.hasCode(e)) return;
      const k = (args as readonly ts.Node[]).indexOf(e);
      const slot = args.slice(0, k).some(ts.isSpreadElement) ? undefined : this.p.parameter(this.p.parametersOf(d)[k]);
      this.owe("put", e, this.contents(e), "an argument of " + this.p.names.one(d), slot === undefined ? [...this.p.names.of(d)] : [slot]);
      return;
    }
    if (this.hasCode(e)) {
      // `push(…items: T[])` can give it back. A parameter that is a callback cannot.
      const k0 = (args as readonly ts.Node[]).indexOf(e);
      const slot = d && !ts.isJSDocSignature(d) ? d.parameters[Math.min(Math.max(k0, 0), d.parameters.length - 1)] : undefined;
      if (!slot?.type || this.isGeneric(slot.type)) this.keep(e);
      const of = this.receiver(call);
      if (of && !atOnce.test(of.name)) this.later.push({ of, to: this.contents(e) });
    }
    const i = (args as readonly ts.Node[]).indexOf(e);
    const param = sig && i >= 0 ? sig.parameters[Math.min(i, sig.parameters.length - 1)] : undefined;
    const want = param && this.checker.getNonNullableType(this.checker.getTypeOfSymbolAtLocation(param, call));
    this.library_gets(e, want);
  }

  /** What a library can run of a value. */
  private library_gets(e: ts.Expression, want: ts.Type | undefined): void {
    const raw = this.type(bare(e));
    const given = this.checker.getNonNullableType(raw);
    const unknown = !want || this.p.isAny(want);
    if (raw.flags & ts.TypeFlags.Unknown && !(want && plain(want))) this.anything(e, [...protocol], "a library gets a value whose type says nothing", true);
    else if (given.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.NonPrimitive) && !(want && plain(want))) this.anything(e, [...protocol], "a library gets a value whose type says nothing", true);
    if (given.flags & ts.TypeFlags.Object) for (const m of this.replacing) if (this.checker.isTypeAssignableTo(m.of, given) && this.checker.getPropertyOfType(given, m.name)) this.owe("library", e, m.to(), `a library gets ${m.name}`);
    for (const t of this.within(given)) {
      for (const s of this.checker.getPropertiesOfType(t)) for (const m of this.members.get(s.name)?.some((x) => x.isGetter) ? this.fitting(t, s.name) : []) if (m.isGetter) this.owe("library", e, m.to(), `a library gets ${m.name}`);
      for (const s of this.checker.getPropertiesOfType(t)) {
        const m = this.members.get(s.name)?.find((x) => s.declarations?.includes(x.member as ts.Declaration)) ?? (s.name.startsWith("__@") ? this.members.get(symbolName(s))?.find((x) => s.declarations?.includes(x.member as ts.Declaration)) : undefined);
        if (m && (m.isGetter || protocol.has(m.name) || (want && !this.p.isAny(want) && this.checker.getPropertyOfType(want, s.name)?.declarations?.some((x) => !this.inside(x))))) this.owe("library", e, m.to(), `a library gets ${m.name}`);
        else if (m && unknown) this.owe("any", e, m.to(), `a library without types gets ${m.name}`);
      }
    }
  }

  private receiver(call: ts.Node): ts.Symbol | undefined {
    const f = ts.isCallExpression(call) ? bare(call.expression) : undefined;
    if (!f || !ts.isPropertyAccessExpression(f)) return undefined;
    // The type that declares the method, so that two values of one library meet.
    const d = this.checker.getSymbolAtLocation(f.name)?.declarations?.[0]?.parent;
    return d && (ts.isInterfaceDeclaration(d) || ts.isClassLike(d)) && d.name ? this.checker.getSymbolAtLocation(d.name) : undefined;
  }

  private library(call: ts.CallExpression | ts.NewExpression): void {
    if (call.expression.kind === S.ImportKeyword && call.arguments?.[0]) {
      for (const d of this.checker.getSymbolAtLocation(call.arguments[0])?.declarations ?? []) if (ts.isSourceFile(d) && this.inside(d)) this.owe("mention", call, [this.p.names.one(d)], "import()");
      return;
    }
    const d = this.checker.getResolvedSignature(call)?.declaration;
    if (!d || this.inside(d)) return;
    const of = this.receiver(call);
    if (of && !atOnce.test(of.name)) this.runs.push({ of, from: this.from(call), at: this.p.at(call), what: text(call.expression) });
    // A method of a library that runs on a value of the repository can run each member that this replaces.
    const f = bare(call.expression);
    if (ts.isPropertyAccessExpression(f) && /^(join|toString|toLocaleString|sort|toSorted|indexOf|includes|valueOf|toJSON)$/.test(f.name.text)) this.library_gets(f.expression, this.type(f.expression));
    if (ts.isPropertyAccessExpression(f)) for (const t of this.within(this.type(f.expression), 1)) for (const b of t.getBaseTypes() ?? []) for (const s of this.checker.getPropertiesOfType(b)) if (s.declarations?.some((x) => !this.inside(x))) for (const m of this.members.get(s.name) ?? []) if (m.of === t || this.checker.isTypeAssignableTo(m.of, t)) this.owe("library", call, m.to(), `${f.name.text} of a library runs ${s.name}`);
  }

  /** Nobody knows what this value is, so it can be each thing of the repository with such a member. */
  private anything(e: ts.Expression, names: readonly string[], what: string, getters = false): void {
    const key = (getters ? "+" : "") + names.join();
    let to = this.each.get(key);
    if (!to) this.each.set(key, (to = [...new Set([...names.flatMap((k) => (this.members.get(k) ?? []).filter((m) => !isAssignment(m.member))), ...(getters ? this.getters : [])].flatMap((m) => m.to()))]));
    // Once for each piece of code is enough.
    const from = this.from(e).filter((f) => { const k = f + "\n" + key; const is = this.said.has(k); this.said.add(k); return !is; });
    if (from.length) this.owe("any", e, to, what, from);
  }
  private readonly each = new Map<string, Owner>();
  private readonly said = new Set<string>();

  private language(e: ts.Expression, names: readonly string[], does: string): void {
    if (!names.some((k) => this.members.has(k))) return;
    if (this.type(bare(e)).flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) return this.anything(e, names, `${does} a value whose type says nothing`);
    for (const t of this.within(this.type(bare(e)))) for (const k of names) for (const m of this.fitting(t, k)) if (m.member.parent && this.p.names.isInside(m.member)) this.owe("library", e, m.to(), `${does} it`);
  }

  private gone(e: ts.Expression): void {
    const t = this.checker.getNonNullableType(this.type(e));
    if (this.p.isAny(t)) return;
    for (const k of ["@@iterator", "@@asyncIterator", "next"]) for (const m of this.fitting(t, k)) this.owe("library", e, m.to(), "goes through it");
    if (!this.checker.isArrayType(t)) for (const g of this.generators) if (this.checker.isTypeAssignableTo(g.type, t)) this.owe("library", e, g.to, "goes through it");
  }

  /** The types of the repository in this one: parts of a union, arguments, and members of a plain object. */
  private within(t: ts.Type, depth = 3): Set<ts.Type> {
    const all = new Set<ts.Type>();
    const visit = (x: ts.Type, d: number): void => {
      if (d === 0 || all.has(x) || all.size > 50) return;
      if (x.isUnionOrIntersection()) return x.types.forEach((y) => visit(y, d));
      if (!(x.flags & ts.TypeFlags.Object)) return;
      const own = x.symbol?.declarations?.some((y) => this.inside(y));
      if (own) all.add(x);
      for (const a of this.p.typeArguments(x)) visit(a, d - 1);
      for (const i of this.checker.getIndexInfosOfType(x)) visit(i.type, d - 1);
      if (own && !(x.symbol.flags & ts.SymbolFlags.Class)) for (const s of this.checker.getPropertiesOfType(x)) visit(this.checker.getTypeOfSymbol(s), d - 1);
    };
    visit(t, depth);
    return all;
  }

  /** What went into a place without a name can come out of each one with a type that it fits. */
  private close(): void {
    const byType = new Map<ts.Type, Set<string>>();
    for (const k of this.listed) { const s = byType.get(k.type) ?? new Set(); k.to.forEach((x) => s.add(x)); byType.set(k.type, s); }
    const found = new Map<ts.Type, string[]>();
    for (const r of this.reads) {
      const want = this.checker.getNonNullableType(r.type);
      let to = found.get(want);
      if (!to) found.set(want, (to = [...new Set([...byType].flatMap(([t, names]) => (this.p.isAny(t) || this.saysNothing(t) || this.checker.isTypeAssignableTo(this.checker.getNonNullableType(t), want) ? [...names] : [])))]));
      if (to.length) this.owed.push({ kind: "list", from: r.from, to, at: r.at, what: r.what });
    }
    const kept = new Map<ts.Symbol, Set<string>>();
    for (const l of this.later) { const k = kept.get(l.of) ?? new Set(); l.to.forEach((x) => k.add(x)); kept.set(l.of, k); }
    const lists = new Map([...kept].map(([k, v]) => [k, [...v]] as const));
    for (const r of this.runs) { const to = lists.get(r.of); if (to) this.owed.push({ kind: "later", from: r.from, to, at: r.at, what: r.what }); }
  }
}

/** Work it out once, when it is asked for. */
const once = <T>(f: () => T): (() => T) => { let x: { is: T } | undefined; return () => (x ??= { is: f() }).is; };

/** Whether this is what an `async` function gives back. */
function inAsync(e: ts.Node): boolean {
  if (!(ts.isReturnStatement(e.parent) || ts.isYieldExpression(e.parent) || ts.isArrowFunction(e.parent))) return false;
  let up: ts.Node = e.parent;
  while (!ts.isSourceFile(up) && !ts.isFunctionLike(up)) up = up.parent;
  return !ts.isSourceFile(up) && (ts.getCombinedModifierFlags(up as ts.Declaration) & ts.ModifierFlags.Async) !== 0;
}

/** A text, a number and the like. */
const plain = (t: ts.Type): boolean => (t.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike)) !== 0 || (t.isUnion() && t.types.every(plain));
const symbolName = (s: ts.Symbol): string => "@@" + (/^__@(\w+?)(@\d+)?$/.exec(s.name)?.[1] ?? "");
const text = (n: ts.Node): string => n.getText().replace(/\s+/g, " ").slice(0, 40);
export type { Never };
