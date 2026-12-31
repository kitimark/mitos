// Which HTTP operation a function sends. It begins at each call of a client (`clients.ts`), works out the address (`texts.ts`, `route.ts`), and where a parameter is in it, it goes
// on to each caller. The operation stands at the function that makes it known. The links `uses` lead there from the client, through each function between them.
import ts from "typescript";
import { Clients, type Request } from "./clients.js";
import { isBody, isFunctionValue, memberName, whole } from "./names.js";
import type { Program } from "./program.js";
import { based, route, type Piece } from "./route.js";
import { Texts, functionOf, idOf, isSlot, keyOf, known, type Call, type Option, type Slot } from "./texts.js";

/** How many callers there can be one behind the other, and how many in all for one call of a client. */
const deepest = 8;
const most = 3000;

/** A request that is followed: where it is now, and the functions that it came through, with their parameters. */
interface State { at: ts.Node; option: Option; way: readonly Slot[]; depth: number; home?: { at: ts.Node; operations: readonly string[]; way: readonly Slot[] } }

type Answer = { operation: string } | { hole: string; method: string | undefined } | undefined;

/** Holes of functions that nobody calls in one project. Another project can have the callers. */
export class Waiting {
  readonly holes = new Map<string, () => void>();
  readonly called = new Set<string>();
  print(): void { for (const [k, act] of this.holes) if (!this.called.has(k)) act(); }
}

export class Http {
  private readonly texts: Texts;
  private readonly clients: Clients;
  private readonly callers = new Map<ts.Node, { calls: Call[]; unseen: string | undefined }>();

  constructor(private readonly p: Program, private readonly waiting: Waiting) {
    this.clients = new Clients(p);
    this.texts = new Texts(p, this.clients.special);
  }

  read(): void {
    for (const sf of this.p.program.getSourceFiles()) {
      if (sf.isDeclarationFile || this.p.names.inside(sf.fileName) === undefined || !Clients.words.test(sf.text) && !this.importsClient(sf)) continue;
      const visit = (n: ts.Node): void => {
        if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return;
        if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
          const sent = this.clients.read(n, this.texts);
          if (sent) this.follow(n, sent);
          else {
            const name = this.clients.unread(n);
            if (name !== undefined) this.hole(n, `${this.p.at(n)} sends an HTTP request with ${name}, and this client is not read`, undefined, []);
          }
        } else if (ts.isIdentifier(n) && this.clients.mayBeFunction(n)) this.handed(n);
        ts.forEachChild(n, visit);
      };
      visit(sf);
    }
  }

  /** An object of a client can come from another file, as in `import { api } from "./api"`. */
  private importsClient(sf: ts.SourceFile): boolean {
    return this.withClient() && /\.\s*(get|post|put|patch|delete|del|head|options|request|postForm|putForm|patchForm)\b/.test(sf.text);
  }
  private some: boolean | undefined;
  private withClient(): boolean {
    return this.some ??= this.p.program.getSourceFiles().some((f) => !f.isDeclarationFile && this.p.names.inside(f.fileName) !== undefined && /["'](axios|superagent)["']/.test(f.text));
  }

  // ### From the client to who knows the address

  private follow(call: ts.CallExpression | ts.NewExpression, sent: readonly Option[]): void {
    const todo: State[] = this.texts.under(this.texts.holdsAt(call), sent).map((option) => ({ at: call, option: this.texts.settle([option], call), way: [], depth: 0 })).flatMap(({ option, ...s }) => option.map((o) => ({ ...s, option: o })));
    for (const s of todo) this.settled(s);
    const seen = new Set<string>();
    while (todo.length) {
      const s = todo.pop()!;
      const key = `${idOf(s.at)} ${keyOf(s.option)}`;
      if (seen.has(key)) continue;
      seen.add(key);
      const f = this.nextFunction(s);
      if (!f) { this.print(s); continue; }
      if (s.depth >= deepest || seen.size > most) { this.print(s, "it goes through more functions than are followed"); continue; }
      const { calls, unseen } = this.callersOf(f);
      const slots = this.slotsOf(s.option).filter((x) => x.param.parent === f);
      const way = [...s.way, ...slots.filter((x, i) => slots.findIndex((y) => y.param === x.param) === i)];
      const waits = `${this.p.at(call)} ${this.p.at(f)}`;
      if (calls.length) this.waiting.called.add(waits);
      if (unseen !== undefined) this.print({ ...s, way }, unseen);
      else if (!calls.length) {
        if (s.home) this.print(s);
        else {
          const { unit } = this.p.out;
          this.waiting.holes.set(waits, () => { const now = this.p.out.unit; this.p.out.unit = unit; this.print({ ...s, way }, "nobody here calls the function that takes it"); this.flush(); this.p.out.unit = now; });
        }
      }
      for (const c of calls) {
        for (const o of this.texts.through([s.option], f, c)) {
          for (const option of this.texts.settle([o], c)) {
            const next: State = { at: c, option, way, depth: s.depth + 1, ...(s.home && !this.adds(s.option, option) && { home: s.home }) };
            this.settled(next);
            todo.push(next);
          }
        }
      }
    }
    this.flush();
  }

  /** The operation is known here already, whatever the callers hand over. A caller that gives a text makes it known better. */
  private settled(s: State): void {
    if (s.home || !this.slotsOf(s.option).length) return;
    const all = this.texts.settle([s.option]).map((o) => this.answer(o));
    if (all.every((a) => a && "operation" in a)) s.home = { at: s.at, operations: all.flatMap((a) => (a && "operation" in a ? [a.operation] : [])), way: s.way };
  }

  private adds(before: Option, after: Option): boolean {
    const texts = (o: Option): string => o.all.map((v) => v.bits?.filter((b) => typeof b === "string").join("\n") ?? "-").join("|");
    return texts(before) !== texts(after);
  }

  private slotsOf(o: Option): Slot[] {
    return [...o.all.flatMap((v) => v.bits?.filter(isSlot) ?? []), ...[...o.when.values()].flatMap((c) => (c.test ? [c.test.slot] : []))];
  }

  /** The innermost function whose parameter is in the request. */
  private nextFunction(s: State): ts.SignatureDeclaration | undefined {
    const of = new Set<ts.Node>(s.option.all.flatMap((v) => v.bits?.filter(isSlot).map((b) => b.param.parent) ?? []));
    if (!of.size) return undefined;
    for (let f = functionOf(s.at); !ts.isSourceFile(f); f = functionOf(f)) if (of.has(f)) return f as ts.SignatureDeclaration;
    return undefined;
  }

  // ### Who calls a function

  private callersOf(f: ts.SignatureDeclaration): { calls: Call[]; unseen: string | undefined } {
    let c = this.callers.get(f);
    if (!c) {
      this.callers.set(f, { calls: [], unseen: undefined });
      this.callers.set(f, (c = this.findCallers(f)));
    }
    return c;
  }

  private findCallers(f: ts.SignatureDeclaration): { calls: Call[]; unseen: string | undefined } {
    const calls = new Set<Call>();
    let unseen: string | undefined;
    const lost = (n: ts.Node, why: string): void => { unseen ??= `${this.p.at(n)} ${why}`; };
    const holder = this.holderOf(f);
    if (!holder) {
      const call = isFunctionValue(f) ? whole(f).parent : undefined;
      if (call && ts.isCallExpression(call) && (call.expression === whole(f) || this.texts.listOf(f, call))) return { calls: [call], unseen: undefined };
      return { calls: [], unseen: `${this.p.at(f)} is a function that somebody else calls` };
    }
    const owner = ts.isConstructorDeclaration(f) ? undefined : this.ownerOf(holder);
    const seen = new Set<ts.Node>();
    const look = (declared: ts.Node, name: string): void => {
      if (seen.has(declared)) return;
      seen.add(declared);
      const words = new Set([name, ...this.otherNames(declared, name)]);
      for (const word of words) for (const id of this.texts.findNames(word)) {
        if (id === (declared as ts.NamedDeclaration).name || !this.isUse(id)) continue;
        const s = this.p.meaning(id).symbol;
        const isMine = !!s?.declarations?.includes(declared as ts.Declaration);
        const n = whole(ts.isPropertyAccessExpression(id.parent) && id.parent.name === id ? id.parent : id);
        const up = n.parent;
        const isCall = (ts.isCallExpression(up) || ts.isNewExpression(up)) && up.expression === n;
        if (!isMine) {
          // A call of the member of an interface can run this one.
          if (isCall && owner && ts.isPropertyAccessExpression(id.parent) && s && this.canStand(owner, id.parent.expression)) calls.add(up);
          continue;
        }
        if (isCall) calls.add(up);
        else if (ts.isJsxOpeningLikeElement(up) && up.tagName === n) calls.add(up);
        else if (ts.isJsxClosingElement(up) || (ts.isPropertyAccessExpression(up) && !/^(call|apply|bind)$/.test(up.name.text)) || this.onlyLooks(up) || ts.isTypeOfExpression(up) || (ts.isBinaryExpression(up) && /^[!=]==?$|^&&$/.test(up.operatorToken.getText()) && up.left === n)) continue;
        else if (ts.isBinaryExpression(up) && up.operatorToken.kind === ts.SyntaxKind.EqualsToken && up.left === n) continue;
        else if (ts.isExportAssignment(up)) look(up, "default");
        else if (ts.isVariableDeclaration(up) && ts.isIdentifier(up.name)) look(up, up.name.text);
        else if (ts.isShorthandPropertyAssignment(up)) look(up, up.name.text);
        else if (ts.isPropertyAssignment(up) && memberName(up.name) !== undefined) look(up, memberName(up.name)!);
        else lost(id, `gives ${id.text} to somebody who can call it`);
      }
    };
    look(holder, ts.isClassLike(holder) ? holder.name?.text ?? "default" : memberName((holder as ts.NamedDeclaration).name) ?? "default");
    return { calls: [...calls], unseen };
  }

  /** What has the name of this function: itself, its class, or the variable or the member that it is put into. */
  private holderOf(f: ts.SignatureDeclaration): ts.Declaration | undefined {
    if (ts.isConstructorDeclaration(f)) return f.parent;
    if (ts.isFunctionDeclaration(f) || ts.isMethodDeclaration(f)) return f;
    if (!isFunctionValue(f)) return undefined;
    let up = whole(f).parent;
    // `useCallback(f, [])` gives back what it got.
    if (ts.isCallExpression(up) && /^(React\.)?useCallback$/.test(up.expression.getText()) && up.arguments[0] === whole(f)) up = whole(up).parent;
    return (ts.isVariableDeclaration(up) && ts.isIdentifier(up.name)) || ts.isPropertyDeclaration(up) || ts.isPropertyAssignment(up) || ts.isExportAssignment(up) ? up : undefined;
  }

  /** The type of the object or the class that has this member. */
  private ownerOf(d: ts.Node): ts.Type | undefined {
    if (ts.isClassLike(d.parent)) {
      const s = d.parent.name && this.p.checker.getSymbolAtLocation(d.parent.name);
      return s && !(ts.getCombinedModifierFlags(d as ts.Declaration) & (ts.ModifierFlags.Static | ts.ModifierFlags.Private)) ? this.p.checker.getDeclaredTypeOfSymbol(s) : undefined;
    }
    return ts.isObjectLiteralExpression(d.parent) ? this.p.checker.getTypeAtLocation(d.parent) : undefined;
  }

  private canStand(owner: ts.Type, e: ts.Expression): boolean {
    const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(e));
    const isOurs = t.symbol?.declarations?.some((d) => this.p.names.isInside(d)) ?? false;
    return isOurs && !this.p.isUnknown(t) && this.p.checker.isTypeAssignableTo(owner, t);
  }

  /** Other names of what is exported: `b` for `import { a as b }`, and each name of a default import. */
  private otherNames(d: ts.Node, name: string): string[] {
    const all: string[] = [];
    for (const [word, ids] of this.imported()) if (word !== name && ids.some((id) => this.p.meaning(id).symbol?.declarations?.includes(d as ts.Declaration))) all.push(word);
    return all;
  }

  private names: Map<string, ts.Identifier[]> | undefined;
  /** What an import or an export gives another name than it has. */
  private imported(): Map<string, ts.Identifier[]> {
    if (this.names) return this.names;
    const all = this.names = new Map<string, ts.Identifier[]>();
    const add = (id: ts.Node | undefined): void => { if (id && ts.isIdentifier(id)) all.set(id.text, [...(all.get(id.text) ?? []), id]); };
    for (const sf of this.p.program.getSourceFiles()) {
      if (sf.isDeclarationFile || this.p.names.inside(sf.fileName) === undefined) continue;
      for (const s of sf.statements) {
        const named = ts.isImportDeclaration(s) ? s.importClause?.namedBindings : ts.isExportDeclaration(s) ? s.exportClause : undefined;
        if (ts.isImportDeclaration(s)) add(s.importClause?.name);
        if (named && (ts.isNamedImports(named) || ts.isNamedExports(named))) for (const e of named.elements) if (e.propertyName) add(e.name);
      }
    }
    return all;
  }

  /** Whether an identifier does something with what it names. */
  private isUse(id: ts.Identifier): boolean {
    const up = id.parent;
    if (ts.isImportSpecifier(up) || ts.isExportSpecifier(up) || ts.isImportClause(up) || ts.isNamespaceImport(up)) return false;
    if (("name" in up && up.name === id && !ts.isPropertyAccessExpression(up) && !ts.isShorthandPropertyAssignment(up)) || ts.isBindingElement(up)) return ts.isBindingElement(up) && up.initializer === id;
    let n: ts.Node = up;
    while (ts.isQualifiedName(n)) n = n.parent;
    return !ts.isTypeNode(n) || ts.isExpressionWithTypeArguments(n);
  }

  // ### What is printed

  private answer(o: Option): Answer {
    const [method, url, base] = o.all as Request;
    if (url.made) return undefined;
    const pieces = (x: readonly (Piece | Slot)[]): Piece[] => x.map((b) => (typeof b === "object" && "param" in b ? { unknown: "any" } : b));
    const verb = method.bits ? known(method)?.toUpperCase() : "GET";
    if (!url.bits) return { hole: "nothing is there for its address", method: verb };
    const r = route(based(pieces(base.bits ?? []), pieces(url.bits)));
    if (!r) return undefined;
    if (verb === undefined || !/^[A-Z]+$/.test(verb)) return { hole: "path" in r ? `its path is ${r.path}, and its method is not known` : `its method is not known, and ${r.hole}`, method: undefined };
    return "path" in r ? { operation: `${verb} ${r.path}` } : { hole: r.hole, method: verb };
  }

  private print(s: State, why?: string): void {
    if (s.home) {
      for (const op of s.home.operations) this.operations.push({ at: s.home.at, op, way: s.home.way });
      return;
    }
    for (const o of this.texts.settle([s.option])) {
      const a = this.answer(o);
      if (!a) continue;
      if ("operation" in a) this.operations.push({ at: s.at, op: a.operation, way: s.way });
      else this.holes.push({ at: s.at, method: a.method, way: s.way, why: `${this.p.at(s.at)} sends an HTTP request whose operation is not known: ${a.hole}${why === undefined ? "" : `, and ${why}`}` });
    }
  }

  private readonly printed = new Set<string>();
  /** The operations of the call that is followed. */
  private operations: { at: ts.Node; op: string; way: readonly Slot[] }[] = [];
  private holes: { at: ts.Node; why: string; method: string | undefined; way: readonly Slot[] }[] = [];

  private flush(): void {
    const all = this.operations;
    this.operations = [];
    const wide = new Set(all.map((x) => `${idOf(x.at)} ${x.op}`));
    for (const x of all) {
      const [verb = "", path = ""] = x.op.split(" ");
      if (!wide.has(`${idOf(x.at)} ${verb} /{prefix}${path}`)) this.sends(x.at, x.op, x.way);
    }
    // One reason is enough for one place.
    const holes = this.holes;
    this.holes = [];
    const whys = new Map<string, string>();
    for (const h of holes) {
      const key = `${idOf(h.at)} ${h.method}`;
      if (!whys.has(key)) whys.set(key, h.why);
      this.hole(h.at, whys.get(key)!, h.method, h.way);
    }
  }

  private sends(at: ts.Node, op: string, way: readonly Slot[]): void {
    this.each(at, (from) => this.p.link(from, "sends", op, at, true));
    for (const [place] of this.places(way)) this.p.link([place], "sends", op, at, true);
  }

  private hole(at: ts.Node, why: string, method: string | undefined, way: readonly Slot[]): void {
    this.each(at, (from) => { for (const f of from) this.p.out.httpHole(f, why, method); });
    for (const [place] of this.places(way)) this.p.out.httpHole(place, why, method);
  }

  /** The names that this code belongs to, and those of the functions without a name that are put somewhere. */
  private each(at: ts.Node, act: (from: readonly string[]) => void): void {
    act(this.p.names.of(at));
    for (let up: ts.Node = at; !ts.isSourceFile(up); up = up.parent) {
      if (!isBody(up) || this.p.names.isNamed(up)) continue;
      const name = this.p.names.value(up);
      this.p.out.whenMade(name, () => act([name]));
    }
  }

  /** What a function sends for its callers is at its parameter, `get(url)`. A question about `get` leads there by `takes`, and one about a caller does not. */
  private places(way: readonly Slot[]): Map<string, ts.Node> {
    const all = new Map<string, ts.Node>();
    for (const { param, path } of way) {
      if (!this.p.isNamedFunction(param.parent) && !this.p.names.hasOwn(param.parent)) continue;
      const own = this.p.names.one(param.parent);
      const name = `${own}(${ts.isIdentifier(param.name) ? param.name.text : path.join(".")})`;
      const file = this.p.names.inside(param.getSourceFile().fileName);
      if (file === undefined) continue;
      all.set(name, param);
      if (!this.printed.has(name)) {
        this.printed.add(name);
        this.p.out.name(name, file);
        this.p.link([own], "takes", name, param);
      }
    }
    return all;
  }

  // ### A client as a value

  /** Whoever gets `fetch` can send with it. Code of the repository that asks for a `typeof fetch` is read where it calls it. */
  private handed(id: ts.Identifier): void {
    if (!this.isUse(id)) return;
    const access = ts.isPropertyAccessExpression(id.parent) && id.parent.name === id ? id.parent : id;
    const n = whole(access);
    const up = n.parent;
    if (ts.isPropertyAccessExpression(up) || ts.isElementAccessExpression(up) || ts.isTypeOfExpression(up) || ts.isExpressionStatement(up) || ts.isIfStatement(up)) return;
    if ((ts.isCallExpression(up) && up.expression === n) || (ts.isBinaryExpression(up) && up.left === n)) return;
    if (!this.clients.isFunction(id)) return;
    let e: ts.Node = n;
    while (ts.isPropertyAssignment(e.parent) || ts.isObjectLiteralExpression(e.parent) || ts.isShorthandPropertyAssignment(e.parent)) e = e.parent;
    const call = e.parent;
    if (ts.isCallExpression(call) || ts.isNewExpression(call)) {
      const d = this.p.checker.getResolvedSignature(call)?.declaration;
      if (d && !this.p.names.isInside(d)) {
        if (!this.onlyLooks(call)) this.lost(id);
        return;
      }
    }
    const want = ts.isExpression(n) ? this.p.checker.getContextualType(n) : undefined;
    if (!want) return;
    const by = this.p.checker.getNonNullableType(want).getCallSignatures()[0]?.declaration;
    const own = this.p.checker.getTypeAtLocation(n).getCallSignatures()[0]?.declaration;
    if (by !== own) this.lost(id);
  }

  /** `expect(get)` and `vi.mocked(get)` in a test do not call what they get. */
  private onlyLooks(call: ts.Node): boolean {
    if (!ts.isCallExpression(call)) return false;
    const d = this.p.checker.getResolvedSignature(call)?.declaration;
    // The types of the runner are often only in the settings for tests.
    if (!d) return /^(expect|(vi|jest)\.mocked)$/.test(call.expression.getText());
    return !this.p.names.isInside(d) && /^(vitest|@vitest\/\w+|jest|@jest\/\w+|chai|sinon|expect|bun-types)$/.test(this.p.names.module(d.getSourceFile()));
  }

  private lost(id: ts.Identifier): void {
    this.hole(id, `${this.p.at(id)} hands on ${id.text}, and who gets it can send any HTTP request`, undefined, []);
  }
}
