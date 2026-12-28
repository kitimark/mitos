// What the code of a function names, sends and serves, by the type checker.
import path from "node:path";
import ts from "typescript";
import { bare, isFunction, memberName } from "./names.mjs";
import { operationOf, servedBy } from "./rpc.mjs";

const asset = /\.(css|scss|sass|less|svg|png|jpe?g|gif|webp|avif|ico|woff2?|ttf|json|html|md|txt|wasm|graphql|sql)(\?.*)?$/;

/** Clients of gRPC that are not read. A file that imports one can send and serve operations that nobody shows. */
const otherClients = /^(nice-grpc|nice-grpc-web|nice-grpc-common|@grpc\/grpc-js|grpc|grpc-web|@improbable-eng\/grpc-web|@protobuf-ts\/(runtime-rpc|\w+-transport)|twirp-ts|@connectrpc\/connect-query(-core)?)(\/|$)/;

export class Program {
  /** `out` takes the lines, `names` gives the names, `tracked` has the files that Git does not
   * ignore, and `packages` the names of the packages of the repository. */
  constructor(out, names, program, tracked, packages) {
    Object.assign(this, { out, names, program, tracked, packages, checker: program.getTypeChecker() });
    this.dynamic = new Set(); // members outside of the repository that the code uses
    this.clients = new Map(); // each type of a client of Connect
    this.missing = new Map(); // for each name that an import brings in, what was not found
    this.cache = ts.createModuleResolutionCache(program.getCurrentDirectory(), (x) => x, program.getCompilerOptions());
    this.built = new Map(); // names of built files, whose source is another file
  }

  at(node) {
    const sf = node.getSourceFile();
    const file = this.names.inside(sf.fileName) ?? sf.fileName.replace(/^.*\/node_modules\//, "");
    return `${file}:${sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1}`;
  }

  read(sf) {
    const file = this.names.inside(sf.fileName);
    const own = this.names.of(sf);
    this.out.name(own[0], file);
    const units = new Set(own);
    // A type, or a field with a plain value, has no name here. Nobody says who uses it, so asking for it must not find it.
    const list = (n) => {
      const members = ts.isInterfaceDeclaration(n) ? n.members : ts.isTypeAliasDeclaration(n) ? n.type.members ?? [] : undefined;
      for (const m of members ?? [n]) for (const u of !members || this.isCode(m, m.symbol) ? this.names.of(m) : []) if (!units.has(u)) { units.add(u); this.out.name(u, file); }
      if (!members) ts.forEachChild(n, (c) => (ts.isTypeNode(c) && !ts.isExpressionWithTypeArguments(c) ? undefined : list(c)));
    };
    list(sf);
    const bad = this.program.getSyntacticDiagnostics(sf);
    if (bad.length) {
      const why = `${file} does not compile: ${ts.flattenDiagnosticMessageText(bad[0].messageText, " ")}`;
      for (const u of units) for (const rel of ["uses", "can-be", "sends", "serves"]) this.out.hole(rel, u, why);
    }
    this.imports(sf, units);
    this.contained(sf);
    this.walk(sf, own);
  }

  /** What the imports of a file do not find. It matters where the code uses it. */
  imports(sf, units) {
    for (const s of sf.statements) {
      const spec = (ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier;
      if (!spec || !ts.isStringLiteral(spec)) continue;
      const found = ts.resolveModuleName(spec.text, sf.fileName, this.program.getCompilerOptions(), ts.sys, this.cache).resolvedModule;
      if (otherClients.test(spec.text) || (/^@connectrpc\/connect($|\/)/.test(spec.text) && found && /^[01]\./.test(this.names.version(found.resolvedFileName)))) {
        for (const u of units) for (const rel of ["sends", "serves"]) this.out.hole(rel, u, `${this.at(s)} uses ${spec.text}, and this client of gRPC is not read`);
      }
      const module = this.checker.getSymbolAtLocation(spec);
      // To import a file runs the code at its top.
      const c = s.importClause;
      const names = c ? c.namedBindings?.elements : s.exportClause?.elements;
      const types = s.isTypeOnly || c?.isTypeOnly || (names?.length && !c?.name && names.every((e) => e.isTypeOnly));
      const to = module?.declarations?.find(ts.isSourceFile);
      if (to && !types && this.names.inside(to.fileName) !== undefined) this.out.link("uses", this.names.of(sf)[0], this.names.of(to)[0], this.at(s));
      if (ts.isImportDeclaration(s) && !c) {
        if (!module && !found && !asset.test(spec.text)) this.out.hole("uses", this.names.of(sf)[0], this.notFound(s, spec.text));
        continue;
      }
      if (module || (asset.test(spec.text) && !found)) continue;
      // Code from outside that has no types is known by its name. Of all else nothing is known.
      const pkg = found && this.names.inside(found.resolvedFileName) === undefined ? spec.text : undefined;
      const miss = (local, name) => local && this.missing.set(local, { pkg, name, outside: this.outside(spec.text), why: this.notFound(s, spec.text) });
      if (!c) continue;
      miss(c.name, undefined);
      if (c.namedBindings && ts.isNamespaceImport(c.namedBindings)) miss(c.namedBindings.name, undefined);
      if (c.namedBindings && ts.isNamedImports(c.namedBindings)) for (const e of c.namedBindings.elements) miss(e.name, memberName(e.propertyName ?? e.name));
    }
  }

  /** The package that an import names, unless the repository has one of that name or a path of its own for it. */
  outside(spec) {
    if (/^[./#~]/.test(spec)) return undefined;
    const o = this.program.getCompilerOptions();
    const own = Object.keys(o.paths ?? {}).some((p) => (p.includes("*") ? spec.startsWith(p.split("*")[0]) : spec === p));
    const name = spec.split("/").slice(0, spec.startsWith("@") ? 2 : 1).join("/");
    return own || o.baseUrl || this.packages.has(name) ? undefined : name;
  }

  notFound(node, spec) {
    const why = `${this.at(node)} imports ${spec}, which is not found`;
    if (/^[./]/.test(spec)) return why;
    for (let d = path.dirname(node.getSourceFile().fileName); ; d = path.dirname(d)) {
      if (ts.sys.directoryExists(d + "/node_modules")) return why;
      if (d === path.dirname(d)) return why + ". There is no node_modules, so install the packages first";
    }
  }

  /** A constant object leads to the functions in it, because whoever has the object can call them. */
  contained(node) {
    if (ts.isObjectLiteralExpression(node)) {
      const o = this.names.of(node)[0];
      for (const p of node.properties) {
        const m = this.names.of(p)[0];
        if (m === o) continue;
        this.out.link("uses", o, m, this.at(p));
        this.out.loose.add(m);
      }
    }
    ts.forEachChild(node, (c) => this.contained(c));
  }

  walk(node, from) {
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node)) return;
    if (ts.isImportDeclaration(node) || ts.isExportDeclaration(node) || ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node)) return;
    from = this.names.of(node);
    if (ts.isHeritageClause(node) && node.token === ts.SyntaxKind.ImplementsKeyword) return;
    if (ts.isIdentifier(node) || ts.isPrivateIdentifier(node)) this.identifier(node, from);
    else if (ts.isElementAccessExpression(node)) this.element(node, from);
    else if (isFunction(node) && node === bare(node)) this.literal(node, from);
    else if (ts.isObjectBindingPattern(node)) this.pattern(node, from);
    else if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) this.assigned(node, from);
    else if (ts.isJsxAttribute(node)) this.attribute(node, from);
    else if (ts.isCallExpression(node) || ts.isNewExpression(node) || ts.isTaggedTemplateExpression(node)) this.call(node, from);
    ts.forEachChild(node, (c) => this.walk(c, from));
  }

  isAny(t) { return !!(t.flags & ts.TypeFlags.Any); }

  callable(t) {
    // The parts are not asked for their own type without null: for a type parameter that is an intersection with itself.
    const calls = (x) => x.isUnionOrIntersection() ? x.types.some(calls) : x.getCallSignatures().length + x.getConstructSignatures().length > 0;
    return calls(this.checker.getNonNullableType(t)) || calls(this.checker.getApparentType(t));
  }

  /** The expression that is called, if this is one. */
  called(node) {
    let n = node;
    while (n.parent && bare(n.parent) !== n.parent) n = n.parent;
    const p = n.parent;
    return ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression === n) || (ts.isTaggedTemplateExpression(p) && p.tag === n);
  }

  /** The symbol that a name in an expression stands for, behind each import. */
  symbol(id) {
    let s = ts.isShorthandPropertyAssignment(id.parent) ? this.checker.getShorthandAssignmentValueSymbol(id.parent) : this.checker.getSymbolAtLocation(id);
    const local = s?.declarations?.[0];
    if (s && s.flags & ts.SymbolFlags.Alias) s = this.checker.getAliasedSymbol(s);
    return { symbol: s?.declarations?.length ? s : undefined, local, known: !!s };
  }

  identifier(id, from) {
    const p = id.parent;
    // The name of a declaration, and of what is stored: these use nothing.
    if ((p.name === id && !ts.isPropertyAccessExpression(p) && !ts.isShorthandPropertyAssignment(p)) || ts.isJsxAttribute(p)) return;
    if (ts.isBindingElement(p) && p.propertyName === id) return;
    if (ts.isLabeledStatement(p) || ts.isBreakOrContinueStatement(p) || ts.isMetaProperty(p) || ts.isJsxNamespacedName(p)) return;
    if (ts.isPropertyAccessExpression(p) && p.name === id) return this.property(p, from);
    const { symbol, local, known } = this.symbol(id);
    if (symbol) {
      const whole = symbol.declarations.find(ts.isSourceFile);
      if (whole) {
        // `users.get` names one thing. The module itself, handed on, can give all that it exports.
        if (!(ts.isPropertyAccessExpression(p) || ts.isElementAccessExpression(p) || ts.isJsxOpeningLikeElement(p))) {
          for (const e of this.checker.getExportsOfModule(symbol)) this.refer(from, e.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(e) : e, id);
        }
        return;
      }
      this.refer(from, symbol, id);
      // A parameter that is handed on is called by somebody too.
      if (this.called(id) || ts.isJsxOpeningLikeElement(p) || symbol.declarations.some(ts.isParameter)) this.through(id, from);
      else this.taken(symbol, id);
      if (this.called(id) && !local?.getSourceFile().isDeclarationFile && this.isAny(this.checker.getTypeAtLocation(id))) {
        this.unknown(from, [id.text], `${this.at(id)} calls ${id.text}, whose type is any`, true);
      }
      return;
    }
    const miss = local && this.missing.get(local.name ?? local);
    if (miss?.pkg) return this.link(from, "uses", miss.pkg + "." + (miss.name ?? "default"), id);
    if (miss) {
      if (ts.isNamespaceImport(local) && ts.isPropertyAccessExpression(p)) return;
      // A package that is not here is still not the code of this repository.
      if (miss.outside) return from.forEach((f) => this.out.unknown(f, undefined, miss.why, true, true, miss.outside));
      return this.unknown(from, miss.name && [miss.name], miss.why, true);
    }
    if (known && local && !ts.isImportSpecifier(local) && !ts.isImportClause(local)) return; // `undefined` and `arguments`
    if (id.text === "undefined" || id.text === "arguments" || ts.isJsxClosingElement(p) || (ts.isJsxOpeningLikeElement(p) && /^[a-z]/.test(id.text))) return;
    const name = local && ts.isImportSpecifier(local) ? memberName(local.propertyName ?? local.name) : local ? undefined : id.text;
    this.unknown(from, name && [name], `${this.at(id)} uses ${id.text}, which is not found`, true);
  }

  property(node, from) {
    const s = this.checker.getSymbolAtLocation(node.name);
    if (s?.declarations?.length && !this.isImpl(node.expression)) this.refer(from, s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s, node.name);
    const calls = this.called(node);
    // `f.call(x)` calls `f`.
    if (calls && /^(call|apply|bind)$/.test(node.name.text) && this.callable(this.checker.getTypeAtLocation(node.expression))) this.through(node.expression, from);
    if (calls) this.through(node, from);
    else if (s) this.taken(s, node);
    if (s?.declarations?.length && !(calls && this.isAny(this.checker.getTypeAtLocation(node)))) return;
    const t = this.checker.getTypeAtLocation(node.expression);
    if (!s && !this.isAny(t) && !calls && this.checker.getStringIndexType?.(t)) return; // a value that somebody stored
    if (!s && !this.isAny(t) && s === undefined && !this.isAny(this.checker.getTypeAtLocation(node))) return;
    this.unknown(from, [node.name.text], `${this.at(node.name)} ${calls ? "calls" : "takes"} ${node.name.text} of a value whose type is any`, calls);
  }

  /** `x[key]`: each member that the type of the key allows, or a hole. */
  element(node, from) {
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(node.expression));
    const k = this.checker.getTypeAtLocation(node.argumentExpression);
    this.computed(node, from, t, k, () => this.checker.getTypeAtLocation(node), this.called(node));
  }

  computed(node, from, t, k, result, calls) {
    if (calls && ts.isElementAccessExpression(node) && !this.isAny(t)) this.through(node, from);
    const keys = k.isUnion() ? k.types : [k];
    if (keys.every((x) => x.flags & (ts.TypeFlags.NumberLike | ts.TypeFlags.Never))) {
      if (!this.isAny(t) || !calls) return;
    } else if (!this.isAny(t) && keys.every((x) => x.isStringLiteral())) {
      const found = keys.map((x) => this.checker.getPropertyOfType(t, x.value));
      for (const s of found) if (s) this.refer(from, s, node);
      if (found.every(Boolean)) return;
    }
    if (!this.isAny(t) && !this.isAny(result()) && this.checker.getIndexInfosOfType(t).length) return; // a value that somebody stored
    const text = (node.argumentExpression ?? node).getText().replace(/\s+/g, " ").slice(0, 40);
    if (keys.every((x) => x.isStringLiteral())) return this.unknown(from, keys.map((x) => x.value), `${this.at(node)} takes ${text} of a value whose type is any`, calls);
    const props = this.isAny(t) ? [] : this.checker.getPropertiesOfType(t);
    const members = props.filter((s) => this.callable(this.checker.getTypeOfSymbol(s)));
    if (props.length && !members.length) return;
    const why = `${this.at(node)} takes a member whose name is computed: ${text}`;
    for (const s of members) for (const op of operationOf(s)) this.hole(from, "sends", why, { to: op });
    this.unknown(from, props.length ? members.map((s) => s.name) : undefined, why, true, props.length > 0);
  }

  /** `const { get, ...rest } = x` names the members of `x`. */
  pattern(node, from) {
    if (node.elements.every((e) => !e.propertyName && e.dotDotDotToken)) return;
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(node));
    for (const e of node.elements) {
      if (e.dotDotDotToken) continue;
      const key = e.propertyName ?? e.name;
      if (ts.isComputedPropertyName(key)) {
        this.computed(key, from, t, this.checker.getTypeAtLocation(key.expression), () => this.checker.getTypeAtLocation(e), true);
        continue;
      }
      if (!ts.isIdentifier(key) && !ts.isStringLiteral(key)) continue;
      const s = this.isAny(t) ? undefined : this.checker.getPropertyOfType(t, key.text);
      if (s) this.refer(from, s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s, key);
      else if (this.isAny(t)) this.unknown(from, [key.text], `${this.at(key)} takes ${key.text} of a value whose type is any`, false);
    }
  }

  call(node, from) {
    const f = bare(node.tag ?? node.expression);
    if (f.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(f) && f.text === "require")) {
      const a = node.arguments[0];
      const known = a && ts.isStringLiteralLike(a);
      if (!known) this.unknown(from, undefined, `${this.at(node)} loads a module whose name is computed`, true);
      else if (f.kind === ts.SyntaxKind.ImportKeyword && !this.checker.getSymbolAtLocation(a) && !asset.test(a.text)) this.unknown(from, undefined, this.notFound(node, a.text), true);
    } else if (ts.isIdentifier(f) && (f.text === "eval" || f.text === "Function") && this.names.module(this.symbol(f).symbol?.declarations[0].getSourceFile() ?? node.getSourceFile()) === "js") {
      this.unknown(from, undefined, `${this.at(node)} runs code from a text`, true);
    } else if (!ts.isIdentifier(f) && !ts.isPropertyAccessExpression(f) && !ts.isElementAccessExpression(f) && this.isAny(this.checker.getTypeAtLocation(f)) && f.kind !== ts.SyntaxKind.SuperKeyword) {
      this.unknown(from, undefined, `${this.at(node)} calls a value whose type is any`, true);
    }
    if (ts.isCallExpression(node) || ts.isNewExpression(node)) this.passed(node, from);
    if (!ts.isIdentifier(f) && !ts.isPropertyAccessExpression(f) && !ts.isElementAccessExpression(f)) this.through(f, from);
    if (ts.isCallExpression(node)) {
      servedBy(this, node, f, from);
      const t = this.checker.getTypeAtLocation(node);
      if (t.aliasSymbol?.name === "Client" && t.aliasTypeArguments?.length === 1) this.clients.set(t, node);
      if (this.isAny(this.checker.getTypeAtLocation(f)) && ts.isPropertyAccessExpression(f) && (f.name.text === "service" || f.name.text === "rpc")) {
        this.hole(from, "serves", `${this.at(node)} calls ${f.name.text} of a value whose type is any, and that can register a service`, { any: true });
      }
    }
    if (this.out.wants.length) this.wanted(node, f, from);
  }

  isImpl(e) { return this.checker.getTypeAtLocation(e).aliasSymbol?.name === "ServiceImpl"; }

  /** Whether running this declaration runs code: a function, a class, a variable of a module, or a member that holds a function. */
  isCode(d, s) {
    if (ts.isFunctionDeclaration(d) || ts.isClassLike(d) || ts.isMethodDeclaration(d) || ts.isMethodSignature(d) || ts.isAccessor(d) || ts.isEnumDeclaration(d) || ts.isExportAssignment(d)) return true;
    if (ts.isParameter(d)) return ts.isParameterPropertyDeclaration(d, d.parent) && this.callable(this.checker.getTypeOfSymbol(s));
    if (ts.isVariableDeclaration(d) || ts.isBindingElement(d)) return this.names.of(d) !== this.names.of(d.parent);
    if (ts.isPropertyDeclaration(d) || ts.isPropertySignature(d) || ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d)) return this.callable(this.checker.getTypeOfSymbol(s));
    return false;
  }

  refer(from, symbol, node) {
    const ops = operationOf(symbol);
    if (ops.length) {
      const calls = this.callable(this.checker.getTypeOfSymbolAtLocation(symbol, node));
      for (const op of ops) {
        if (calls) this.link(from, "sends", op, node);
        else if (!this.handed(node)) this.hole(from, "sends", `${this.at(node)} hands on the description of ${op}, and that can send it`, { to: op });
      }
      return;
    }
    for (const d of symbol.declarations ?? []) {
      const sf = d.getSourceFile();
      if (!this.isCode(d, symbol)) continue;
      const m = this.names.module(sf);
      if (m === "js" && !(ts.isFunctionDeclaration(d) || ts.isVariableDeclaration(d))) continue; // what every program has
      const member = ts.isClassElement(d) || ts.isTypeElement(d);
      if (member && this.names.inside(sf.fileName) === undefined) this.dynamic.add(d);
      for (const to of this.names.of(d)) {
        this.link(from, "uses", to, node);
        if (sf.isDeclarationFile) this.madeFrom(to, d, symbol);
      }
    }
  }

  // A function that is a value. It is followed to where it is called by the place that it is put in: a field, a property of a
  // type, or a parameter. Such a place has the name of the thing that it is in, and leads to each function that is put there.

  /** The functions that an expression can be. If that is not plain, all that is named around it can be meant. */
  functions(e, from) {
    e = bare(e);
    if (isFunction(e)) return this.names.of(e);
    if (ts.isIdentifier(e) || ts.isPropertyAccessExpression(e)) {
      const { symbol } = this.symbol(ts.isIdentifier(e) ? e : e.name);
      const at = (symbol?.declarations ?? []).filter((d) => this.isCode(d, symbol));
      if (at.length) return at.flatMap((d) => this.names.of(d));
    }
    return from;
  }

  /** A function without a name can be called wherever values are. One that goes right into a library stays there. */
  literal(node, from) {
    if (this.isOwn(node)) return;
    const c = node.parent;
    if (ts.isCallExpression(c) && c.expression !== node) {
      const d = this.checker.getResolvedSignature(c)?.declaration;
      if (d && this.names.inside(d.getSourceFile().fileName) === undefined) return;
    }
    for (const f of from) this.out.loose.add(f);
  }

  put(place, value, from) {
    if (this.names.inside(place.getSourceFile().fileName) === undefined) return;
    for (const a of this.names.of(place)) for (const b of this.functions(value, from)) if (a !== b) this.out.link("can-be", a, b, this.at(value));
  }

  /** `f(g)`: what `f` does with its parameter, it can do with `g`. */
  passed(node, from) {
    const d = this.checker.getResolvedSignature(node)?.declaration;
    if (!d || ts.isJSDocSignature(d)) return;
    for (const a of node.arguments ?? []) {
      if (ts.isSpreadElement(a) || this.callable(this.checker.getTypeAtLocation(a))) this.put(d, a, from);
    }
  }

  assigned(node, from) {
    const l = bare(node.left);
    if (!ts.isIdentifier(l) && !ts.isPropertyAccessExpression(l)) return;
    if (!this.callable(this.checker.getTypeAtLocation(node.right))) return;
    const { symbol } = this.symbol(ts.isIdentifier(l) ? l : l.name);
    for (const d of symbol?.declarations ?? []) if (this.isCode(d, symbol)) this.put(d, node.right, from);
  }

  attribute(node, from) {
    const value = node.initializer && ts.isJsxExpression(node.initializer) && node.initializer.expression;
    if (!value || !this.callable(this.checker.getTypeAtLocation(value))) return;
    const want = this.checker.getContextualType(node.parent);
    const s = want && this.checker.getPropertyOfType(this.checker.getNonNullableType(want), node.name.getText());
    for (const d of s?.declarations ?? []) this.put(d, value, from);
  }

  /** A function that is taken and not called here. Somebody else gives it its parameters. */
  taken(symbol, node) {
    if (ts.isJsxClosingElement(node.parent) || ts.isExportAssignment(node.parent)) return;
    for (const op of operationOf(symbol)) this.out.taken.add(op);
    for (const d of symbol.declarations ?? []) if (this.isCode(d, symbol)) for (const n of this.names.of(d)) this.out.taken.add(n);
  }

  /** A call through a value. It is followed, or it is a hole. */
  through(e, from) {
    const why = this.unfollowed(e, from, 8);
    if (why) this.unknownValue(from, `${this.at(e)} calls ${bare(e).getText().replace(/\s+/g, " ").slice(0, 40)}, ${why}`);
  }

  unknownValue(from, why) { for (const f of from) this.out.value(f, why); }

  /** Why nothing here says which function this is. */
  unfollowed(e, from, depth) {
    e = bare(e);
    if (!e || !depth) return "and it is not followed so far";
    if (isFunction(e) || ts.isClassExpression(e) || e.kind === ts.SyntaxKind.SuperKeyword || e.kind === ts.SyntaxKind.ImportKeyword || e.kind === ts.SyntaxKind.ThisKeyword) return undefined;
    const t = this.checker.getTypeAtLocation(e);
    if (this.isAny(t) || !this.callable(t)) return undefined; // the holes for `any` say it, or it is not called
    const next = (x) => this.unfollowed(x, from, depth - 1);
    if (ts.isConditionalExpression(e)) return next(e.whenTrue) ?? next(e.whenFalse);
    if (ts.isBinaryExpression(e)) return next(e.left) ?? next(e.right);
    if (ts.isAwaitExpression(e)) return next(e.expression);
    if (ts.isCallExpression(e)) {
      // The function that is called names what it returns.
      const d = this.checker.getResolvedSignature(e)?.declaration;
      if (d && this.names.inside(d.getSourceFile().fileName) !== undefined) return next(e.expression);
      return this.foreign(t, from) ? undefined : "which a library returned";
    }
    if (ts.isPropertyAccessExpression(e)) {
      const s = this.checker.getSymbolAtLocation(e.name);
      return s?.declarations?.length || this.foreign(t, from) ? undefined : "and nothing declares it";
    }
    if (ts.isElementAccessExpression(e)) {
      const s = this.checker.getSymbolAtLocation(e.argumentExpression);
      return s?.declarations?.length || this.foreign(t, from) ? undefined : "which was stored under a key";
    }
    if (!ts.isIdentifier(e)) return this.foreign(t, from) ? undefined : "whose value is not followed";
    const { symbol } = this.symbol(e);
    for (const d of symbol?.declarations ?? []) {
      const why = this.declared(d, symbol, t, from, next);
      if (why) return why;
    }
    return undefined;
  }

  declared(d, symbol, t, from, next) {
    if (ts.isParameter(d)) {
      // Each call of a named function gives its parameters, if nobody else can call it.
      const f = d.parent;
      if (this.isOwn(f) && this.names.inside(f.getSourceFile().fileName) !== undefined) {
        this.out.given.push({ unit: this.out.unit, names: this.names.of(f), why: `${this.at(d)} has the parameter ${symbol.name}, and its function is handed on, so nobody knows what it gets` });
        return undefined;
      }
      return this.foreign(t, from) ? undefined : "a parameter of a function without a name";
    }
    if (ts.isBindingElement(d)) {
      // `{ get }` names a property, and that is followed by itself.
      if (ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken) return undefined;
      return this.foreign(t, from) ? undefined : "which was taken out of a list";
    }
    if (!ts.isVariableDeclaration(d)) return undefined;
    if (d.initializer) return next(d.initializer);
    // What is put into a variable of a function is named in that function, unless a loop gives it.
    return (ts.isForOfStatement(d.parent.parent) || ts.isForInStatement(d.parent.parent)) && !this.foreign(t, from) ? "which was taken out of a list" : undefined;
  }

  /** The function that a name stands for, and not one inside of it. */
  isOwn(f) {
    if (ts.isConstructorDeclaration(f)) return this.names.of(f.parent) !== this.names.of(f.parent.parent);
    if (ts.isMethodDeclaration(f) || ts.isAccessor(f) || ts.isFunctionDeclaration(f)) return this.names.of(f) !== this.names.of(f.parent);
    let p = f.parent;
    while (bare(p) !== p) p = p.parent;
    return isFunction(f) && (ts.isVariableDeclaration(p) || ts.isPropertyDeclaration(p) || ts.isPropertyAssignment(p) || ts.isExportAssignment(p)) && this.names.of(p) !== this.names.of(p.parent);
  }

  /** The type itself says what is called: a function that a library made, or the very function of which this is the type. */
  foreign(t, from) {
    t = this.checker.getNonNullableType(t);
    const parts = t.isUnionOrIntersection() ? t.types : [t];
    return parts.every((x) => [...x.getCallSignatures(), ...x.getConstructSignatures()].every((s) => {
      const d = s.declaration;
      if (!d) return false;
      if (this.names.inside(d.getSourceFile().fileName) === undefined) return true;
      if (!d.body) return false;
      for (const to of this.names.of(d)) this.link(from, "uses", to, d);
      return true;
    }));
  }

  /** `router.rpc(Service.method.get, f)` serves the operation that is described. */
  handed(node) {
    let n = node;
    while (n.parent && (ts.isPropertyAccessExpression(n.parent) || bare(n.parent) !== n.parent)) n = n.parent;
    return ts.isCallExpression(n.parent) && ts.isPropertyAccessExpression(n.parent.expression) && n.parent.expression.name.text === "rpc" && n.parent.arguments[0] === n;
  }

  /** A file of the repository that Git ignores was built. Its code is in another file, unless a generator made it. */
  madeFrom(name, d, symbol) {
    const sf = d.getSourceFile();
    const file = this.names.inside(sf.fileName);
    if (file === undefined || this.tracked.has(file) || this.built.has(name) || /^\s*\/\/ @generated/.test(sf.text)) return;
    let dir = path.dirname(sf.fileName);
    while (dir.length > this.names.root.length && !ts.sys.fileExists(dir + "/package.json")) dir = path.dirname(dir);
    this.built.set(name, { last: symbol.name, dir: this.names.inside(dir + "/") ?? "", at: this.at(d) });
  }

  link(from, rel, to, node) {
    for (const f of from) if (f !== to) this.out.link(rel, f, to, this.at(node));
  }

  hole(from, rel, why, end = {}) {
    for (const f of end.any ? [undefined] : from) this.out.hole(rel, f, why, end);
  }

  /** The code names something with one of these last names, or with any. It is not known what. */
  unknown(from, words, why, always, known = false) {
    for (const f of from) this.out.unknown(f, words, why, always, known);
  }

  /** Each call that an extension asked for, with its arguments. */
  wanted(node, f, from) {
    const id = ts.isPropertyAccessExpression(f) ? f.name : f;
    if (!ts.isIdentifier(id)) return;
    const { symbol } = this.symbol(id);
    for (const d of symbol?.declarations ?? []) {
      for (const to of this.names.of(d)) {
        if (!this.out.wants.some((w) => to === w || to.endsWith("." + w) || to.endsWith("/" + w))) continue;
        const [path, line] = this.at(node).split(/:(?=\d+$)/);
        const args = (node.arguments ?? []).map((a) => this.arg(a, from));
        for (const x of from) this.out.call({ from: x, to, path, line: Number(line), ...(args.length ? { args } : {}) });
      }
    }
  }

  arg(a, from) {
    const e = bare(a);
    const t = this.checker.getTypeAtLocation(e);
    if (t.isStringLiteral()) return { text: t.value };
    if (isFunction(e)) return { name: from[0] };
    const s = ts.isIdentifier(e) ? this.symbol(e).symbol : ts.isPropertyAccessExpression(e) ? this.checker.getSymbolAtLocation(e.name) : undefined;
    const d = s?.declarations?.find((d) => this.isCode(d, s));
    return d ? { name: this.names.of(d)[0] } : {};
  }

  /** From each member that a caller sees to the members of classes and objects that can stand behind it. */
  implementations() {
    const seen = new Map(); // by name: members of interfaces and classes, with the type that has them
    const having = new Map(); // by name: members with code
    const push = (m, k, v) => (m.get(k) ?? m.set(k, []).get(k)).push(v);
    const declared = (n) => this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(n.name) ?? n.symbol);
    const visit = (n) => {
      if (ts.isInterfaceDeclaration(n) || (ts.isTypeAliasDeclaration(n) && ts.isTypeLiteralNode(n.type)) || (ts.isClassDeclaration(n) && n.name)) {
        const box = { node: n, type: declared(n), generic: !!n.typeParameters?.length };
        for (const m of (n.type ?? n).members) {
          const name = memberName(m.name);
          if (!name || ts.isConstructorDeclaration(m)) continue;
          const code = ts.isMethodDeclaration(m) || ts.isMethodSignature(m) || ts.isAccessor(m) || (m.symbol && this.callable(this.checker.getTypeOfSymbol(m.symbol)));
          if (!code || ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Static) continue;
          push(seen, name, { m, box });
          if (ts.isClassDeclaration(n)) push(having, name, { m, box, to: this.names.of(m) });
        }
        for (const c of ts.isClassDeclaration(n) ? n.members.filter(ts.isConstructorDeclaration) : []) {
          for (const m of c.parameters) {
            if (ts.isParameterPropertyDeclaration(m, c) && ts.isIdentifier(m.name) && this.isCode(m, this.checker.getSymbolAtLocation(m.name))) push(having, m.name.text, { m, box, to: this.names.of(m) });
          }
        }
      } else if (ts.isObjectLiteralExpression(n)) {
        const box = { node: n, literal: true };
        for (const m of n.properties) {
          const name = memberName(m.name);
          if (!name) continue;
          if (ts.isMethodDeclaration(m) || ts.isAccessor(m)) push(having, name, { m, box, to: this.names.of(m) });
          else if (this.callable(this.checker.getTypeOfSymbol(m.symbol))) push(having, name, { m, box, to: this.functions(m.initializer ?? m.name, this.names.of(m)) });
        }
      }
      ts.forEachChild(n, visit);
    };
    for (const sf of this.program.getSourceFiles()) if (this.names.inside(sf.fileName) !== undefined) visit(sf);
    for (const m of this.dynamic) {
      const n = ts.isTypeLiteralNode(m.parent) ? m.parent.parent : m.parent;
      if (memberName(m.name) && n.name && n.symbol) push(seen, memberName(m.name), { m, box: { node: n, type: declared(n), generic: !!n.typeParameters?.length } });
    }
    for (const [name, to] of having) {
      for (const s of seen.get(name) ?? []) {
        for (const c of to) {
          if (c.box.node === s.box.node || !this.fits(c, s, name)) continue;
          for (const a of this.names.of(s.m)) for (const b of c.to) {
            if (a === b) continue;
            this.out.link("can-be", a, b, this.at(c.m));
            this.out.taken.add(b);
          }
        }
      }
    }
    // A client of Connect can stand behind an interface too, and it has no code of its own.
    for (const t of this.clients.keys()) {
      for (const p of this.checker.getPropertiesOfType(t)) {
        for (const s of seen.get(p.name) ?? []) {
          if (s.box.generic || !this.checker.isTypeAssignableTo(t, s.box.type)) continue;
          for (const op of operationOf(p)) this.link(this.names.of(s.m), "sends", op, s.m);
        }
      }
    }
  }

  fits(c, s, name) {
    c.box.type ??= this.checker.getTypeAtLocation(c.box.node);
    if (c.box.literal) {
      const want = this.checker.getContextualType(c.box.node);
      if (want && this.checker.getPropertyOfType(this.checker.getNonNullableType(want), name)?.declarations?.includes(s.m)) return true;
    }
    if (!s.box.generic && !c.box.generic) {
      if (this.checker.isTypeAssignableTo(c.box.type, s.box.type)) return true;
      if (!c.box.literal) return false;
    }
    // Before it is known what the parameters are, the names of the members have to do. Lean on them too for a literal,
    // because it can have more members than the interface.
    return this.checker.getPropertiesOfType(s.box.type).every((p) => {
      if (p.flags & ts.SymbolFlags.Optional) return true;
      const q = this.checker.getPropertyOfType(c.box.type, p.name);
      return q && (s.box.generic || c.box.generic || this.checker.isTypeAssignableTo(this.checker.getTypeOfSymbol(q), this.checker.getTypeOfSymbol(p)));
    });
  }
}
