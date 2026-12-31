// What the code of a file names, sends and serves.
import ts from "typescript";
import { Accessors } from "./accessors.js";
import { Imports, canSend, isAsset } from "./imports.js";
import { Flow } from "./flow.js";
import { Implicit } from "./implicit.js";
import { Library } from "./library.js";
import { relations, type Argument, type Unknown } from "./lines.js";
import { bare, isAssignment, isBody, isStore, isFunctionValue, memberName, storedName, whole } from "./names.js";
import { lastPart, setOf } from "./out.js";
import { hasWhatItSays, isRequire, short, type Owner, type Program } from "./program.js";
import { handsOn, inClient, operationAt, operationsOf, register, sendsAny, sentBy } from "./rpc.js";
import { Values, isDeclared } from "./values.js";
import { Written } from "./written.js";

/** What Node gives to each file. Its types are often not there. */
const ofNode = new Set(["require", "module", "exports", "process", "Buffer", "global", "__dirname", "__filename", "setImmediate", "clearImmediate"]);

type CallLike = ts.CallExpression | ts.NewExpression | ts.TaggedTemplateExpression;

/** The function in a call, as it is written. */
const callee = (n: CallLike): ts.Expression => bare(ts.isTaggedTemplateExpression(n) ? n.tag : n.expression);

/** An expression that is followed by its name, and not by its value alone. */
const isNamed = (e: ts.Expression): e is ts.Identifier | ts.PropertyAccessExpression | ts.ElementAccessExpression =>
  ts.isIdentifier(e) || ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e);

export class Code {
  private readonly imports: Imports;
  private readonly values: Values;
  private readonly implicit: Implicit;
  private readonly flow: Flow;
  /** Getters that are put somewhere under a key that is not written there. */
  readonly accessors: Accessors;
  private readonly library: Library;
  private readonly written: Written;
  private readonly factories = new Map<ts.SourceFile, ts.Symbol[]>();
  private readonly checker: ts.TypeChecker;

  constructor(private readonly p: Program) {
    this.imports = new Imports(p);
    this.values = new Values(p, (e) => this.isLibrary(e));
    this.implicit = new Implicit(p);
    this.accessors = new Accessors(p);
    this.flow = new Flow(p, (e) => this.isLibrary(e));
    this.library = new Library(p);
    this.written = new Written(p, (e) => this.isLibrary(e), (e, name) => this.exported(e, name));
    this.checker = p.checker;
  }

  /** `file` is the path of the source from the root. */
  read(sf: ts.SourceFile, file: string): void {
    const names = new Set([this.p.names.one(sf)]);
    this.list(sf, names);
    for (const n of names) this.p.out.name(n, file);
    const [bad] = this.p.program.getSyntacticDiagnostics(sf);
    if (bad) {
      const why = `${file} does not compile: ${ts.flattenDiagnosticMessageText(bad.messageText, " ")}`;
      for (const rel of relations) this.p.hole([...names], rel, why, undefined, "broken");
    }
    this.renamed(sf);
    this.imports.read(sf, [...names]);
    this.contained(sf);
    this.walk(sf);
    this.placed();
    this.written.read(sf);
  }

  /** `export { a as b } from "./a"`, and `export { b }` after `import { a as b }`: who takes `b` of an `any` can mean `a`. */
  private renamed(sf: ts.SourceFile): void {
    for (const s of sf.statements) {
      if (!ts.isExportDeclaration(s) || !s.exportClause || !ts.isNamedExports(s.exportClause)) continue;
      for (const e of s.exportClause.elements) {
        const to = this.checker.getSymbolAtLocation(e.name);
        for (const d of to ? this.p.code(this.p.behind(to)) : []) for (const n of this.p.names.of(d)) if (lastPart(n) !== e.name.text) setOf(this.p.out.exportedAs, e.name.text).add(n);
      }
    }
  }

  /** Read the code of each value that got a name because it was put somewhere. That can find more of them. */
  placed(): void {
    for (let next = this.p.toRead.pop(); next; next = this.p.toRead.pop()) {
      this.p.reading = next.node;
      this.walk(next.node, [next.name]);
      // Who calls the value runs what an expression gives.
      if (!isBody(next.node) && ts.isExpression(next.node) && this.p.isCallable(next.node)) this.values.called(next.node, [next.name]);
    }
    this.p.reading = undefined;
  }

  /** Collect the names of the code. A type, or a field with a plain value, is not among them. Nobody says who uses it, so asking
   * for it must not find it. */
  private list(n: ts.Node, names: Set<string>): void {
    const add = (x: ts.Node): void => this.p.names.of(x).forEach((name) => names.add(name));
    const members = ts.isInterfaceDeclaration(n) ? n.members : ts.isTypeAliasDeclaration(n) ? (ts.isTypeLiteralNode(n.type) ? n.type.members : []) : undefined;
    if (members) {
      for (const m of members) if (this.p.isCode(m, m.name && this.checker.getSymbolAtLocation(m.name))) add(m);
      return;
    }
    if (isOnlyType(n)) return this.listType(n, names);
    add(n);
    if (ts.isAccessor(n)) for (const x of this.p.names.of(n)) this.p.out.getters.add(x);
    ts.forEachChild(n, (c) => this.list(c, names));
  }

  /** `{ f(): void }` in the type of a parameter or a variable: `f` has a name with its place. */
  private listType(n: ts.Node, names: Set<string>): void {
    if (ts.isTypeLiteralNode(n)) {
      for (const m of n.members) {
        const word = memberName(m.name);
        if (word === undefined || !this.p.names.hasOwn(m)) continue;
        for (const x of this.p.names.of(m)) { names.add(x); setOf(this.p.out.exportedAs, word).add(x); }
      }
    }
    ts.forEachChild(n, (c) => this.listType(c, names));
  }

  /** A constant object has the functions in it, which matters if somebody asks about the object. Who uses it names them, or gives it to a library. */
  private contained(node: ts.Node): void {
    if (ts.isObjectLiteralExpression(node)) {
      for (const m of node.properties) {
        const name = this.p.names.one(m);
        if (name === this.p.names.one(node)) continue;
        this.p.link([this.p.names.one(node)], "takes", name, m);
        this.p.out.loose.add(name);
      }
    }
    ts.forEachChild(node, (c) => this.contained(c));
  }

  /** `only` is the value that the code is read for. Without it, it is read for what it belongs to. */
  private walk(node: ts.Node, only?: Owner): void {
    if (isOnlyType(node) || ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node)) return this.typed(node, only);
    if (ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) return;
    if (ts.isHeritageClause(node) && node.token === ts.SyntaxKind.ImplementsKeyword) return;
    const from = only ?? this.p.names.of(node);
    this.stored(node, from);
    const sends = sentBy(this.p, node);
    if (sends !== undefined) this.p.link(from, "sends", sends, node);
    if (ts.isIdentifier(node) || ts.isPrivateIdentifier(node)) this.identifier(node, from);
    else if (ts.isElementAccessExpression(node)) this.element(node, from);
    else if (isFunctionValue(node)) this.values.literal(node, from);
    else if (ts.isObjectBindingPattern(node)) this.pattern(node, from);
    else if (isStore(node)) {
      this.values.assigned(node);
      if (ts.isObjectLiteralExpression(node.left)) this.taken(node.left, this.checker.getTypeAtLocation(node.right), from);
    }
    else if (ts.isJsxAttribute(node)) this.values.attribute(node);
    else if (ts.isJsxElement(node)) this.values.children(node);
    if (ts.isJsxOpeningLikeElement(node) || ts.isJsxOpeningFragment(node)) this.factory(node, from);
    else if (node.kind === ts.SyntaxKind.ThisKeyword) {
      this.p.capturedThis(node, from);
      // `new this()` in a static method makes one of its class.
      if (ts.isNewExpression(node.parent) && node.parent.expression === node) for (const d of this.checker.getTypeAtLocation(node).symbol?.declarations ?? []) if (ts.isClassLike(d)) this.p.use(from, d, node);
    }
    else if (ts.isCallExpression(node) || ts.isNewExpression(node) || ts.isTaggedTemplateExpression(node)) this.call(node, from);
    if (!only && (ts.isParameter(node) || ts.isVariableDeclaration(node) || ts.isPropertyAssignment(node) || ts.isPropertyDeclaration(node))) this.p.startsWith(node);
    if (ts.isClassLike(node) && !only) this.metadata(node, from);
    this.implicit.read(node, from);
    this.library.read(node, from);
    if (!only) this.flow.read(node, from);
    ts.forEachChild(node, (c) => this.walk(c, only));
  }

  /** `@Injectable() class App { constructor(s: Service) {} }`: with `emitDecoratorMetadata`, and for Angular, the compiler writes `Service` into the
   * JavaScript, and a container makes one. */
  private metadata(c: ts.ClassLikeDeclaration, from: Owner): void {
    const decorators = (n: ts.Node): readonly ts.Decorator[] => (ts.canHaveDecorators(n) ? ts.getDecorators(n) ?? [] : []);
    const isWritten = (n: ts.Node): boolean => decorators(n).some((d) => {
      const f = ts.isCallExpression(d.expression) ? d.expression.expression : d.expression;
      return this.p.options.emitDecoratorMetadata || this.p.named(bare(f))?.declarations?.some((x) => this.p.names.module(x.getSourceFile()) === "@angular/core");
    });
    const name = (t: ts.Node | undefined): void => {
      if (!t) return;
      if (ts.isParenthesizedTypeNode(t) || ts.isUnionTypeNode(t)) return ts.forEachChild(t, name);
      if (!ts.isTypeReferenceNode(t)) return;
      const id = ts.isQualifiedName(t.typeName) ? t.typeName.right : t.typeName;
      for (const d of this.p.code(this.p.meaning(id).symbol)) if (ts.isClassLike(d)) this.p.use(from, d, t);
    };
    const parameters = (f: ts.SignatureDeclaration): void => f.parameters.forEach((p) => name(p.type));
    for (const m of c.members) {
      if (ts.isConstructorDeclaration(m)) { if (isWritten(c) || m.parameters.some(isWritten)) parameters(m); continue; }
      if (!(isWritten(m) || (ts.isMethodDeclaration(m) && m.parameters.some(isWritten)))) continue;
      if (ts.isPropertyDeclaration(m)) name(m.type);
      else if (ts.isMethodDeclaration(m) || ts.isAccessor(m)) { parameters(m); name(m.type); }
    }
  }

  /** `<View />` calls what makes elements, such as `React.createElement` or `jsx`. That matters if it is code of the repository. */
  private factory(node: ts.Node, from: Owner): void {
    const sf = node.getSourceFile();
    let made = this.factories.get(sf);
    if (!made) this.factories.set(sf, (made = this.findFactory(sf, node)));
    for (const s of made) for (const d of this.p.code(s)) if (this.p.names.isInside(d)) this.p.use(from, d, node);
  }

  private findFactory(sf: ts.SourceFile, node: ts.Node): ts.Symbol[] {
    const { options } = this.p;
    const head = sf.text.slice(0, 2000);
    const source = /@jsxImportSource\s+(\S+)/.exec(head)?.[1] ?? options.jsxImportSource;
    if (source !== undefined) {
      const found = ["/jsx-runtime", "/jsx-dev-runtime"].map((x) => this.imports.resolve(sf, source + x)?.resolvedFileName).find((x) => x !== undefined);
      const file = found === undefined ? undefined : this.p.program.getSourceFile(found);
      const module = file && this.checker.getSymbolAtLocation(file);
      return module ? this.checker.getExportsOfModule(module).filter((s) => /^jsx(s|DEV|Attr)?$|^Fragment$/.test(s.name)).map((s) => this.p.behind(s)) : [];
    }
    const [root = "", ...rest] = (/@jsx\s+([\w$.]+)/.exec(head)?.[1] ?? options.jsxFactory ?? `${options.reactNamespace ?? "React"}.createElement`).split(".");
    let s = this.checker.resolveName(root, node, ts.SymbolFlags.Value, false);
    s = s && this.p.behind(s);
    for (const x of rest) s = s && this.checker.getPropertyOfType(this.checker.getTypeOfSymbol(s), x);
    return s ? [this.p.behind(s)] : [];
  }

  /** `f: typeof get` has to change with `get`. */
  private typed(node: ts.Node, only: Owner | undefined): void {
    const from = only ?? this.p.names.of(node);
    const of = (s: ts.Symbol | undefined): void => {
      for (const d of this.p.code(s)) if (this.p.names.isInside(d)) this.p.use(from, d, node);
      this.p.member(from, s, node);
    };
    if (ts.isTypeQueryNode(node)) {
      // `typeof users.get` names both.
      const visit = (n: ts.Node): void => {
        if (ts.isIdentifier(n)) of(this.p.meaning(n).symbol);
        if (ts.isQualifiedName(n)) { visit(n.left); visit(n.right); }
      };
      visit(node.exprName);
    }
    // `Api["get"]` is the type of that member.
    if (ts.isIndexedAccessTypeNode(node) && ts.isLiteralTypeNode(node.indexType) && ts.isStringLiteral(node.indexType.literal)) {
      of(this.checker.getPropertyOfType(this.checker.getTypeFromTypeNode(node.objectType), node.indexType.literal.text));
    }
    ts.forEachChild(node, (c) => this.typed(c, only));
  }

  /** Code that a member holds under another name than its own. `x.get()` of an `any` can mean it. */
  private stored(n: ts.Node, from: Owner): void {
    const isMember = ts.isObjectLiteralElement(n) || ts.isPropertyDeclaration(n) || ts.isMethodDeclaration(n) || (ts.isParameter(n) && ts.isParameterPropertyDeclaration(n, n.parent));
    const name = isAssignment(n) ? storedName(n) : isMember ? memberName(n.name) : undefined;
    if (name === undefined || from.every((f) => lastPart(f) === name)) return;
    const value = isAssignment(n) ? n.right : ts.isPropertyAssignment(n) ? n.initializer : n;
    const t = this.checker.getTypeAtLocation(value);
    if (!ts.isAccessor(n) && !this.p.isAny(t) && !this.p.callable(t)) return;
    for (const f of from) setOf(this.p.isAny(t) ? this.p.out.mayHold : this.p.out.exportedAs, name).add(f);
  }

  // ### Names

  /** Whether an import takes this from code. */
  private isFromCode(local: ts.Node | undefined): boolean {
    const by = local && ts.findAncestor(local, ts.isImportDeclaration)?.moduleSpecifier;
    return !by || !ts.isStringLiteral(by) || canSend(by.text);
  }

  private identifier(id: ts.Identifier | ts.PrivateIdentifier, from: Owner): void {
    const parent = id.parent;
    if (ts.isPropertyAccessExpression(parent) && parent.name === id) return this.property(parent, from);
    if (ts.isPrivateIdentifier(id) || declares(parent, id)) return;
    const { symbol, local, known } = this.p.meaning(id);
    // `const users = require("./users")` in JavaScript is the module, and `users` has a name of its own too.
    if (local && (ts.isVariableDeclaration(local) || ts.isBindingElement(local)) && this.p.names.hasOwn(local) && !symbol?.declarations?.includes(local)) this.p.use(from, local, id);
    if (symbol) return this.found(id, symbol, from);
    const missing = this.imports.of(local);
    switch (missing?.kind) {
      case "untyped": return this.p.link(from, "uses", missing.name, id);
      case "of package":
        if (!isNamespaceAccess(local, parent)) this.p.unknown(from, { kind: "of package", name: missing.package }, missing.why);
        return;
      case "lost":
        if (this.isFromCode(local)) this.p.missingFile(from, missing.why);
        if (!isNamespaceAccess(local, parent)) this.p.unknown(from, meantBy(missing.name), missing.why, "module");
        return;
      case undefined: break;
    }
    const imported = local && ts.isImportSpecifier(local) ? local : undefined;
    // An arrow has the `arguments` of the function around it.
    if (id.text === "arguments" && this.p.isAroundArrow(id)) this.p.fromAround(from, id);
    if (known && !(imported || (local && ts.isImportClause(local)))) return; // `undefined`, `arguments` and `require`
    if (ofNode.has(id.text) || this.imports.isData(local)) return;
    if (id.text === "undefined" || id.text === "arguments" || ts.isJsxClosingElement(parent)) return;
    if (ts.isJsxOpeningLikeElement(parent) && /^[a-z]/.test(id.text)) return;
    const name = imported ? memberName(imported.propertyName ?? imported.name) : local ? undefined : id.text;
    const why = `${this.p.at(id)} uses ${id.text}, which is not found`;
    this.p.unknown(from, meantBy(name), why, "written");
    // A file between here and there can take it from one that is not here.
    if (local && this.isFromCode(local)) this.p.missingFile(from, why);
  }

  /** An identifier that something declares. */
  private found(id: ts.Identifier, symbol: ts.Symbol, from: Owner): void {
    const parent = id.parent;
    if ((id.text === "exports" || id.text === "module") && /\.[cm]?jsx?$/.test(id.getSourceFile().fileName)) return; // the file itself
    if (symbol.declarations?.some(ts.isSourceFile)) return this.module(id, symbol, from);
    this.refer(symbol, id, from);
    this.p.captured(id, symbol, from);
    const calls = this.p.isCalled(id);
    // A parameter that is handed on is called by somebody too.
    if (calls || ts.isJsxOpeningLikeElement(parent) || (symbol.declarations?.some(ts.isParameter) && this.canBeCalled(id))) this.values.called(id, from);
    else this.values.taken(symbol, id);
  }

  /** A module that stands as a value. `users.get` and `(users as any).get` name one thing in it. Who gets the module under its own type names
   * what it takes, and `x.get` of an `any` is a hole there. An interface that it is put into leads to what it exports, also in a list of a library. Only a library that gets it as it is says nothing. */
  private module(id: ts.Identifier, symbol: ts.Symbol, from: Owner): void {
    const e = whole(id);
    const { parent } = e;
    if (((ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === e) || ts.isJsxOpeningLikeElement(parent)) return;
    const all = this.checker.getExportsOfModule(symbol).map((x) => [x.name, this.p.behind(x)] as const);
    const want = ts.isExpression(e) ? this.checker.getContextualType(e) : undefined;
    let linked = false;
    for (const [name, s] of want ? all : []) {
      const slot = this.checker.getPropertyOfType(this.checker.getNonNullableType(want!), name);
      for (const d of slot?.declarations ?? []) {
        if (slot === s || s.declarations?.includes(d) || !this.p.names.isInside(d) || !this.p.isCode(d, slot)) continue;
        linked = true;
        for (const to of this.p.code(s)) this.p.canBe(d, this.p.declared(to), id);
        this.values.taken(s, id);
      }
    }
    if (linked || !(ts.isCallExpression(parent) || ts.isNewExpression(parent)) || parent.expression === e) return;
    const by = this.checker.getResolvedSignature(parent)?.declaration;
    if (!by || this.p.names.isInside(by)) return;
    // `spyOn(users, "get")` says which one it is.
    const keys = (parent.arguments ?? []).flatMap((a) => (ts.isStringLiteralLike(a) ? [a.text] : []));
    const named = all.filter(([name]) => keys.includes(name));
    for (const [, s] of named) this.refer(s, id, from);
    if (named.length) return;
    for (const [, s] of all) this.values.taken(s, id);
    const names = all.flatMap(([, s]) => this.p.code(s).flatMap((d) => [...this.p.names.of(d)]));
    this.p.unknown(from, { kind: "one of", names, of: this.p.names.one(symbol.declarations![0]!) }, `${this.p.at(id)} gives the whole module ${id.text} to a library`);
  }

  /** Whether who gets this parameter can call it. A plain value of type `any` is only looked at where a library asks for a
   * function. Code of the repository that gets it says itself what it calls. */
  private canBeCalled(id: ts.Identifier): boolean {
    if (!this.p.isAny(this.checker.getTypeAtLocation(id))) return true;
    const want = this.checker.getContextualType(id);
    return want !== undefined && !this.p.isAny(want) && this.p.callable(want);
  }

  /** `x.name` */
  private property(node: ts.PropertyAccessExpression, from: Owner): void {
    const { name, expression } = node;
    const s = this.checker.getSymbolAtLocation(name) ?? this.exported(expression, name.text);
    const declared = isDeclared(s);
    const calls = this.p.isCalled(node);
    if (s && declared && !this.isImplementation(expression)) this.refer(this.p.behind(s), name, from);
    if (s && declared) this.p.member(from, s, name);
    // `f.call(x)` calls `f`.
    if (calls && /^(call|apply|bind)$/.test(name.text) && this.p.isCallable(expression)) this.values.called(expression, from);
    if (isAssignment(node.parent) && node.parent.left === node) return; // it is put there, and not taken
    if (calls) this.values.called(node, from);
    else if (s) this.values.taken(s, node);
    // `this.f`, whose type is unknown: what somebody put there has no link of its own.
    if (s && declared && this.p.reading && this.p.isUnknown(this.checker.getTypeAtLocation(node))) this.p.fromAround(from, node);
    if (declared || this.isLibrary(expression)) return;
    const isAny = this.p.isAny(this.checker.getTypeAtLocation(node));
    if (!s && !isAny && !this.p.isAny(this.checker.getTypeAtLocation(expression))) return; // see `written.ts`
    this.p.unknown(from, { kind: "named", words: [name.text], how: calls ? "runs" : this.isHandedOn(node) ? "hands on" : "takes" },
      `${this.p.at(name)} ${calls ? "calls" : "takes"} ${name.text} of a value whose type is any`);
  }

  /** `get` of `(users as any).get`, where `users` is a whole module. */
  private exported(e: ts.Expression, name: string): ts.Symbol | undefined {
    const made = this.p.isAny(this.checker.getTypeAtLocation(e)) ? this.madeModule(e) : undefined;
    if (made) return this.checker.getExportsOfModule(made).find((x) => x.name === name);
    const symbol = bare(e) === e ? undefined : this.p.named(bare(e));
    return symbol?.declarations?.some(ts.isSourceFile) ? this.checker.getExportsOfModule(symbol).find((x) => x.name === name) : undefined;
  }

  /** Whether this value goes to somebody who can call it. Where a plain value is asked for, nobody can. */
  private isHandedOn(node: ts.Expression): boolean {
    const n = whole(node);
    const p = n.parent;
    const goes = ts.isCallExpression(p) || ts.isNewExpression(p) || ts.isReturnStatement(p) || ts.isArrowFunction(p) || ts.isPropertyAssignment(p) ||
      ts.isArrayLiteralExpression(p) || ts.isJsxExpression(p) || (ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.EqualsToken && p.right === n);
    if (!goes) return false;
    const want = this.checker.getContextualType(node);
    return want === undefined || (want.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) !== 0 || this.p.callable(want);
  }

  /** `x[key]` */
  private element(node: ts.ElementAccessExpression, from: Owner): void {
    if (isAssignment(node.parent) && node.parent.left === node) return; // it is put there, and not taken
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(node.expression));
    const calls = this.p.isCalled(node);
    if (this.p.isAny(t) && this.isLibrary(node.expression)) return;
    if (calls && !this.p.isAny(t)) this.values.called(node, from);
    this.computed(node, node.argumentExpression, t, this.checker.getTypeAtLocation(node), calls, from);
  }

  /** Each member of `t` that the type of the key allows, or a hole. */
  private computed(node: ts.Node, key: ts.Expression, t: ts.Type, result: ts.Type, calls: boolean, from: Owner): void {
    const k = this.checker.getTypeAtLocation(key);
    const keys = k.isUnion() ? k.types : [k];
    const texts = keys.flatMap((x) => (x.isStringLiteral() ? [x.value] : []));
    const plain = texts.length === keys.length;
    const any = this.p.isAny(t);
    const text = short(ts.isElementAccessExpression(node) ? key : node);
    const isCast = bare(key) !== key;
    // A value can have more than its type says. Nobody but a question about direct uses asks for that.
    if (!any && (isCast || !keys.every((x) => x.flags & ts.TypeFlags.NumberLike))) {
      const base = ts.isElementAccessExpression(node) ? node.expression : undefined;
      if (plain && !isCast) {
        for (const x of texts) if (!this.checker.getPropertyOfType(t, x)?.declarations?.length) this.p.unknown(from, { kind: "named", words: [x], how: "takes" }, `${this.p.at(node)} takes ${x}, and its type does not say of what`, "written", true);
      } else if (!base || isCast || !hasWhatItSays(base, t)) {
        const isPlainValue = !isCast && !calls && !this.p.isUnknown(result) && !this.p.callable(result) && !(result.flags & ts.TypeFlags.Instantiable);
        this.p.unknown(from, { kind: isPlainValue ? "getter" : "anything" }, `${this.p.at(node)} takes a member by a name that the code makes, and the value can have more than its type says: ${text}`, "made", true);
      }
      // `call<T>(o: T, k: keyof T) { o[k]() }` runs any member of what it gets.
      const p = whole(node).parent;
      const runs = calls || (ts.isPropertyAccessExpression(p) && /^(call|apply)$/.test(p.name.text) && this.p.isCalled(p));
      if (runs && ts.isElementAccessExpression(node) && k.flags & (ts.TypeFlags.Index | ts.TypeFlags.TypeParameter) && this.checker.getTypeAtLocation(node.expression).flags & ts.TypeFlags.Instantiable) {
        this.p.unknown(from, { kind: "anything" }, `${this.p.at(node)} calls a member of what it gets, by a name that it gets: ${text}`, "made");
      }
    }
    if (keys.every((x) => x.flags & (ts.TypeFlags.NumberLike | ts.TypeFlags.Never))) {
      if (!any || !calls) return;
    } else if (!any && plain) {
      const found = texts.map((x) => this.checker.getPropertyOfType(t, x));
      for (const s of found) if (s) { this.refer(s, node, from); this.p.member(from, s, node); }
      if (found.every((s) => s !== undefined)) return;
    }
    // `x[key]`, where `key` is a symbol of its own.
    const own = this.checker.getSymbolAtLocation(key);
    const symbols = own && keys.every((x) => x.flags & ts.TypeFlags.UniqueESSymbol) ? this.checker.getPropertiesOfType(t).filter((s) => s.declarations?.some((d) => {
      const n = ts.getNameOfDeclaration(d);
      return n !== undefined && ts.isComputedPropertyName(n) && this.checker.getSymbolAtLocation(n.expression) === own;
    })) : [];
    for (const s of symbols) this.refer(s, node, from);
    if (symbols.length) return;
    if (own && keys.every((x) => x.flags & ts.TypeFlags.UniqueESSymbol)) {
      // `x[Symbol.toStringTag]` of an `object`: its type does not have it, and the value can.
      const word = ts.isPropertyAccessExpression(key) && key.expression.getText() === "Symbol" ? "@@" + key.name.text : ts.isIdentifier(key) ? `[${key.text}]` : undefined;
      if (word !== undefined) return this.p.unknown(from, { kind: "named", words: [word, ...(ts.isIdentifier(key) ? [key.text] : [])], how: calls ? "runs" : "takes" }, `${this.p.at(node)} takes ${key.getText()} of a value whose type does not have it`);
    }
    if (!any && !this.p.isAny(result) && this.checker.getIndexInfosOfType(t).length) return; // a value that somebody stored
    if (plain) return this.p.unknown(from, { kind: "named", words: texts, how: calls ? "runs" : "takes" }, `${this.p.at(node)} takes ${text} of a value whose type is any`);
    const why = `${this.p.at(node)} takes a member whose name is computed: ${text}`;
    const all = any ? [] : this.checker.getPropertiesOfType(t);
    // What an empty object got under a key is a function that somebody used as a value.
    if (!all.length) return this.p.unknown(from, any ? { kind: "anything" } : { kind: "value" }, why, "made");
    const members = all.filter((s) => this.p.callable(this.checker.getTypeOfSymbol(s)));
    for (const s of members) for (const to of operationsOf(this.p, s)) this.p.hole(from, "sends", why, { to });
    // `(x as Orders)[key]()` runs something, also if the type has no function.
    if (!members.length && calls) return this.p.unknown(from, { kind: "value" }, why, "made");
    if (members.length) this.p.unknown(from, { kind: "code named", words: members.map((s) => memberName(s.declarations?.[0] && ts.getNameOfDeclaration(s.declarations[0])) ?? s.name) }, why, "made");
  }

  /** `const { get, ...rest } = x` names the members of `x`. */
  private pattern(node: ts.ObjectBindingPattern, from: Owner): void {
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(node));
    const value = ts.isVariableDeclaration(node.parent) ? node.parent.initializer : undefined;
    if (value && this.p.isAny(t) && this.isLibrary(value)) return;
    for (const e of node.elements) {
      if (e.dotDotDotToken) { this.p.allMembers(from, t, e); if (value) this.p.takesAll(from, value, e); continue; }
      const key = e.propertyName ?? e.name;
      if (ts.isComputedPropertyName(key)) {
        this.computed(key, key.expression, t, this.checker.getTypeAtLocation(e), true, from);
      } else if (ts.isIdentifier(key) || ts.isStringLiteral(key)) {
        const s = this.p.isAny(t) ? undefined : this.checker.getPropertyOfType(t, key.text);
        if (s) { this.refer(this.p.behind(s), key, from); this.p.member(from, s, key); }
        else if (value && this.exported(value, key.text)) this.refer(this.p.behind(this.exported(value, key.text)!), key, from);
        else if (this.p.isAny(t)) this.p.unknown(from, { kind: "named", words: [key.text], how: "takes" }, `${this.p.at(key)} takes ${key.text} of a value whose type is any`);
      }
    }
  }

  /** `({ get, a: { b } } = x)` names the members of `x`. */
  private taken(to: ts.ObjectLiteralExpression, type: ts.Type, from: Owner): void {
    const t = this.checker.getNonNullableType(type);
    for (const m of to.properties) {
      const name = memberName(m.name);
      const s = name === undefined || this.p.isAny(t) ? undefined : this.checker.getPropertyOfType(t, name);
      if (s) this.refer(this.p.behind(s), m, from);
      else if (name !== undefined && this.p.isAny(t)) this.p.unknown(from, { kind: "named", words: [name], how: "takes" }, `${this.p.at(m)} takes ${name} of a value whose type is any`);
      const next = ts.isPropertyAssignment(m) ? bare(m.initializer) : undefined;
      if (s && next && ts.isObjectLiteralExpression(next)) this.taken(next, this.checker.getTypeOfSymbol(s), from);
    }
  }

  /** The code names what this symbol stands for. */
  private refer(symbol: ts.Symbol, node: ts.Node, from: Owner): void {
    const operations = operationsOf(this.p, symbol).filter(() => !isPut(node) || symbol.declarations?.some(operationAt));
    if (operations.length) {
      const calls = this.p.callable(this.checker.getTypeOfSymbolAtLocation(symbol, node));
      for (const op of operations) {
        if (calls) this.p.link(from, "sends", op, node);
        else if (!isRegistered(node)) this.p.hole(from, "sends", `${this.p.at(node)} hands on the description of ${op}, and that can send it`, { to: op });
      }
      // A generated client of protobuf-ts has code of its own.
      if (symbol.declarations?.some(operationAt)) return;
    }
    for (const d of symbol.declarations ?? []) this.described(d, node, from);
    for (const d of this.p.code(symbol)) {
      const sf = d.getSourceFile();
      // What every program has, such as `map` of an array, is left out.
      if (this.p.names.module(sf) === "js" && !ts.isFunctionDeclaration(d) && !ts.isVariableDeclaration(d)) continue;
      if ((ts.isClassElement(d) || ts.isTypeElement(d)) && !this.p.names.isInside(d)) this.p.dynamic.add(d);
      this.p.use(from, d, node);
      if (sf.isDeclarationFile) for (const to of this.p.names.of(d)) this.p.noteBuilt(to, d, symbol.name);
    }
  }

  /** What protobuf-ts can send an operation with, outside of the clients that it generates. */
  private described(d: ts.Declaration, node: ts.Node, from: Owner): void {
    if (inClient(node)) {
      // A method that does not show its operation is a hole.
      let up = node;
      while (!ts.isMethodDeclaration(up) && !ts.isSourceFile(up)) up = up.parent;
      if (sendsAny(this.p, d) && !sentBy(this.p, up)) this.p.hole(from, "sends", `${this.p.at(node)} sends an operation whose name is not found`);
      return;
    }
    if (sendsAny(this.p, d)) this.p.hole(from, "sends", `${this.p.at(node)} sends with ${node.getText()} of protobuf-ts, and it is not known for which operation`);
    const has = handsOn(this.p, d);
    const p = whole(ts.isPropertyAccessExpression(node.parent) && node.parent.name === node ? node.parent : node).parent;
    if (!has || (ts.isPropertyAccessExpression(p) && /^(typeName|options)$/.test(p.name.text))) return;
    const why = `${this.p.at(node)} hands on the description of ${has.service}, and that can send or serve its operations`;
    for (const rel of ["sends", "serves"] as const) {
      for (const to of has.operations) this.p.hole(from, rel, why, { to });
      if (!has.operations.length) this.p.hole(from, rel, why);
    }
  }

  // ### Calls

  private call(node: CallLike, from: Owner): void {
    const f = callee(node);
    this.special(node, f, from);
    if (!ts.isTaggedTemplateExpression(node)) this.byKey(node, from);
    this.values.passed(node);
    this.values.defined(node);
    if (!isNamed(f)) this.values.called(f, from);
    if (ts.isCallExpression(node)) {
      register(this.p, node);
      const t = this.checker.getTypeAtLocation(node);
      if (t.aliasSymbol?.name === "Client" && t.aliasTypeArguments?.length === 1) this.p.clients.add(t);
    }
    // `library.ts` leads to who listens, where it sees that. A listener can also be added in a way that it does not see, such as `e[name](k, f)` or by an `any`.
    if (ts.isPropertyAccessExpression(f) && /^(emit|dispatchEvent)$/.test(f.name.text) && this.checker.getSymbolAtLocation(f.name)?.declarations?.every((d) => !this.p.names.isInside(d))) {
      this.p.unknown(from, { kind: "value" }, `${this.p.at(node)} raises an event, and a library kept who listens to it`);
    }
    this.looksUp(node, from);
    if (this.p.out.asked) this.asked(node, f, from);
  }

  /** What the library of JavaScript takes out of an object by a name that it gets, or without one. */
  private looksUp(node: CallLike, from: Owner): void {
    const by = ts.isCallExpression(node) ? this.ofJavaScript(node) : undefined;
    const [x, key] = by !== undefined && ts.isCallExpression(node) ? node.arguments : [];
    if (!x) return;
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(x));
    if (key && /^(get|getOwnPropertyDescriptor)$/.test(by!)) this.computed(node, key, t, this.checker.getAnyType(), true, from);
    else if (/^(values|entries|getOwnPropertyDescriptors)$/.test(by!) && !hasWhatItSays(x, t)) {
      // `Object.values(x).forEach((f) => f())`, and nobody put each of them under a name that the code makes.
      const runs = by !== "getOwnPropertyDescriptors" && !this.p.isAny(t) && !this.checker.getIndexInfosOfType(t).length && this.checker.getPropertiesOfType(t).some((s) => this.p.callable(this.checker.getTypeOfSymbol(s)));
      this.p.unknown(from, { kind: "anything" }, `${this.p.at(node)} takes all that ${short(x)} has`, "made", !runs);
    } else if (by === "assign" && ts.isCallExpression(node)) for (const a of node.arguments.slice(1)) this.p.takesAll(from, a, node);
  }

  /** `get` for `Reflect.get(x, k)`, also after `const { get } = Reflect`. */
  private ofJavaScript(node: ts.CallExpression): string | undefined {
    const d = this.checker.getResolvedSignature(node)?.declaration;
    if (!d || ts.isJSDocSignature(d) || this.p.names.module(d.getSourceFile()) !== "js") return undefined;
    const holder = ts.isModuleBlock(d.parent) ? d.parent.parent.name.getText() : ts.isInterfaceDeclaration(d.parent) ? d.parent.name.text : "";
    return /^(Reflect|ObjectConstructor)$/.test(holder) ? memberName(d.name) : undefined;
  }

  /** The module that `require("./users")` gives in TypeScript, or `createRequire(import.meta.url)("./users")`, also in a constant. The checker does not say it. */
  private madeModule(value: ts.Expression, depth = 4): ts.Symbol | undefined {
    const e = bare(value);
    if (ts.isIdentifier(e)) {
      const d = this.p.meaning(e).symbol?.valueDeclaration;
      const from = depth > 0 && d && ts.isVariableDeclaration(d) ? this.constant(e) : undefined;
      return from && this.madeModule(from, depth - 1);
    }
    const [spec] = ts.isCallExpression(e) ? e.arguments : [];
    if (!ts.isCallExpression(e) || !spec || !ts.isStringLiteralLike(spec)) return undefined;
    const f = bare(e.expression);
    const made = bare(this.constant(f) ?? f);
    if (!isRequire(e) && !(ts.isCallExpression(made) && /(^|\.)createRequire$/.test(made.expression.getText()))) return undefined;
    const file = this.imports.resolve(e.getSourceFile(), spec.text)?.resolvedFileName;
    const sf = file === undefined ? undefined : this.p.program.getSourceFile(file);
    return sf && this.checker.getSymbolAtLocation(sf);
  }

  /** `get(api, "update")` with `get<K extends keyof Api>(a: Api, key: K): Api[K]` takes `update` of an `Api`. */
  private byKey(node: ts.CallExpression | ts.NewExpression, from: Owner): void {
    const { checker } = this;
    const d = checker.getResolvedSignature(node)?.declaration;
    if (!d || ts.isJSDocSignature(d) || !d.typeParameters?.length || !node.arguments?.some((a) => checker.getTypeAtLocation(a).flags & (ts.TypeFlags.StringLiteral | ts.TypeFlags.Union))) return;
    const own = checker.getSignatureFromDeclaration(d);
    if (!own) return;
    const parameters = this.p.parametersOf(d);
    /** What a type parameter is in this call, by the argument that has it as its type. */
    const here = (t: ts.Type): ts.Type => {
      if (!(t.flags & ts.TypeFlags.TypeParameter)) return t;
      const i = parameters.findIndex((p) => checker.getTypeAtLocation(p) === t);
      const a = i < 0 ? undefined : node.arguments?.[i];
      return a && !ts.isSpreadElement(a) ? checker.getTypeAtLocation(a) : checker.getBaseConstraintOfType(t) ?? t;
    };
    const visit = (t: ts.Type, depth: number): void => {
      if (depth === 0) return;
      if (t.isUnionOrIntersection()) return t.types.forEach((x) => visit(x, depth));
      if (t.flags & ts.TypeFlags.IndexedAccess) {
        const { objectType, indexType } = t as ts.IndexedAccessType;
        const keys = here(indexType);
        for (const k of keys.isUnion() ? keys.types : [keys]) {
          const s = k.isStringLiteral() ? checker.getPropertyOfType(checker.getNonNullableType(here(objectType)), k.value) : undefined;
          if (s) this.refer(this.p.behind(s), node, from);
        }
      }
      for (const x of this.p.typeArguments(t)) visit(x, depth - 1);
    };
    visit(checker.getReturnTypeOfSignature(own), 3);
  }

  /** Calls that can run what their text does not say. */
  private special(node: CallLike, f: ts.Expression, from: Owner): void {
    const anything = (why: string): void => this.p.unknown(from, { kind: "anything" }, why);
    const imports = f.kind === ts.SyntaxKind.ImportKeyword;
    if (isRequire(node) && node.arguments[0] && ts.isStringLiteralLike(node.arguments[0])) {
      this.imports.require(node, node.arguments[0], from);
    } else if (imports || (ts.isIdentifier(f) && f.text === "require")) {
      const module = ts.isTaggedTemplateExpression(node) ? undefined : node.arguments?.[0];
      if (!module || !ts.isStringLiteralLike(module)) {
        this.p.unknown(from, { kind: "anything" }, `${this.p.at(node)} loads a module whose name is computed`, "module");
        // `./${x}/index.ts` can be many files, and all have the name that the text has.
        if (!module || !ts.isTemplateExpression(module) || !module.templateSpans.at(-1)!.literal.text.includes("/")) this.p.out.computed.add(this.p.names.one(node.getSourceFile()));
      }
      else {
        const to = this.checker.getSymbolAtLocation(module);
        // To load a file runs the code at its top.
        for (const d of to?.declarations ?? []) if (ts.isSourceFile(d) && this.p.names.isInside(d)) this.p.link(from, "uses", this.p.names.one(d), node);
        // `import()` waits for the module, so it calls a function with the name `then` that this exports.
        if (imports && to) this.exportedThen(to, node, from);
        if (!to && !isAsset(module.text)) {
          this.p.unknown(from, { kind: "anything" }, this.imports.notFound(node, module.text), "module");
          if (this.imports.isOwn(module.text)) this.p.missingFile(from, this.imports.notFound(node, module.text));
        }
      }
    } else if (ts.isIdentifier(f) && (f.text === "eval" || f.text === "Function")) {
      const d = this.p.meaning(f).symbol?.declarations?.[0];
      if (this.p.names.module((d ?? node).getSourceFile()) === "js") anything(`${this.p.at(node)} runs code from a text`);
    } else if (!isNamed(f) && f.kind !== ts.SyntaxKind.SuperKeyword && this.p.isAny(this.checker.getTypeAtLocation(f)) && !this.isLibrary(f)) {
      this.p.unknown(from, { kind: "anything" }, `${this.p.at(node)} calls a value whose type is any`, "stored");
    }
  }

  private exportedThen(module: ts.Symbol, node: ts.Node, from: Owner): void {
    const then = this.checker.getExportsOfModule(module).find((s) => s.name === "then");
    for (const d of this.p.code(then && this.p.behind(then))) if (this.p.names.isInside(d)) this.p.use(from, d, node);
  }

  private isLibrary(e: ts.Expression): boolean { return this.p.fromLibrary(e, this.imports.isLibrary) && !this.isMadeRequire(e); }

  /** `createRequire(import.meta.url)("./b").get`: `createRequire` is of Node, and what it loads is of the repository. */
  private isMadeRequire(value: ts.Expression, depth = 8): boolean {
    const e = bare(value);
    if (depth === 0) return false;
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e) || ts.isAwaitExpression(e) || ts.isNewExpression(e)) return this.isMadeRequire(e.expression, depth - 1);
    if (ts.isCallExpression(e)) {
      const [spec] = e.arguments;
      const made = bare(e.expression);
      const by = ts.isIdentifier(made) ? this.constant(made) : made;
      if (by && ts.isCallExpression(bare(by)) && /(^|\.)createRequire$/.test((bare(by) as ts.CallExpression).expression.getText())) return !spec || !ts.isStringLiteralLike(spec) || /^[.\/]/.test(spec.text);
      return this.isMadeRequire(e.expression, depth - 1);
    }
    const from = this.constant(e);
    return from !== undefined && this.isMadeRequire(from, depth - 1);
  }

  /** What a constant is made with. */
  private constant(x: ts.Expression): ts.Expression | undefined {
    const d = ts.isIdentifier(x) ? this.p.meaning(x).symbol?.valueDeclaration : undefined;
    const root = d && ts.isBindingElement(d) && ts.isObjectBindingPattern(d.parent) && ts.isVariableDeclaration(d.parent.parent) ? d.parent.parent : d;
    return root && ts.isVariableDeclaration(root) && ts.getCombinedNodeFlags(root) & ts.NodeFlags.Const ? root.initializer : undefined;
  }

  /** The type that Connect gives to the implementation of a service. To call its member sends nothing. */
  private isImplementation(e: ts.Expression): boolean { return this.checker.getTypeAtLocation(e).aliasSymbol?.name === "ServiceImpl"; }

  /** Print the call if an extension asked for it. */
  private asked(node: CallLike, f: ts.Expression, from: Owner): void {
    for (const d of this.p.named(f)?.declarations ?? []) {
      for (const to of this.p.names.of(d)) {
        if (!this.p.out.isWanted(to)) continue;
        const at = this.p.at(node);
        const colon = at.lastIndexOf(":");
        const args = (ts.isTaggedTemplateExpression(node) ? [] : node.arguments ?? []).map((a) => this.argument(a, from));
        for (const x of from) this.p.out.call({ from: x, to, path: at.slice(0, colon), line: Number(at.slice(colon + 1)), ...(args.length > 0 && { args }) });
      }
    }
  }

  private argument(a: ts.Expression, from: Owner): Argument {
    const e = bare(a);
    const t = this.checker.getTypeAtLocation(e);
    if (t.isStringLiteral()) return { text: t.value };
    const name = isFunctionValue(e) ? from[0] : this.p.code(this.p.named(e)).map((d) => this.p.names.one(d))[0];
    return name === undefined ? {} : { name };
  }
}

/** `x.get = f` puts something there, and calls nothing. */
function isPut(node: ts.Node): boolean {
  const n = whole(ts.isPropertyAccessExpression(node.parent) ? node.parent : node);
  return isAssignment(n.parent) && n.parent.left === n;
}

/** A type does nothing when the code runs, but for the class in `extends A<B>`. */
const isOnlyType = (n: ts.Node): boolean => ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n);

/** Without a name, everything can be meant. */
const meantBy = (name: string | undefined): Unknown => (name === undefined ? { kind: "anything" } : { kind: "named", words: [name], how: "runs" });

/** `users.get`, where `users` is a whole module. The member says what is meant. */
const isNamespaceAccess = (local: ts.Node | undefined, parent: ts.Node): boolean => local !== undefined && ts.isNamespaceImport(local) && ts.isPropertyAccessExpression(parent);

/** The name of a declaration, of a label or of what is stored. These use nothing. */
function declares(parent: ts.Node, id: ts.Identifier): boolean {
  if (ts.isShorthandPropertyAssignment(parent)) return false;
  if (ts.isBindingElement(parent) && parent.propertyName === id) return true;
  return ("name" in parent && parent.name === id) || ts.isJsxAttribute(parent) || ts.isJsxNamespacedName(parent) ||
    ts.isLabeledStatement(parent) || ts.isBreakOrContinueStatement(parent) || ts.isMetaProperty(parent);
}

/** `router.rpc(Orders.method.get, f)` describes the operation that it serves. */
function isRegistered(node: ts.Node): boolean {
  let n = whole(node);
  while (ts.isPropertyAccessExpression(n.parent)) n = whole(n.parent);
  const call = n.parent;
  return ts.isCallExpression(call) && call.arguments[0] === n && ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "rpc";
}
