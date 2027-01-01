// Which HTTP operation a function sends. It begins at each call of a client (`clients.ts`), works out the address (`texts.ts`, `route.ts`), and where a parameter is in it, it goes
// on to each caller. The operation stands at the function that makes it known. The links `uses` lead there from the client, through each function between them.
import ts from "typescript";
import { Clients, type Request } from "./clients.js";
import { Names, bare, isBody, isFunctionValue, memberName, whole } from "./names.js";
import type { Program } from "./program.js";
import { setOf } from "./out.js";
import { based, route, type Piece } from "./route.js";
import { Texts, functionOf, idOf, isSlot, ifLoose, ifOnly, keyOf, known, replaces, unsure, type Call, type Option, type Slot } from "./texts.js";

/** How many callers there can be one behind the other, and how many in all for one call of a client. */
const deepest = 8;
const most = 3000;

/** A request that is followed: where it is now, and the functions that it came through, with their parameters. */
interface State { at: ts.Node; option: Option; way: readonly Slot[]; depth: number; home?: { at: ts.Node; answers: readonly Known[]; way: readonly Slot[] } }

/** An operation that is sent, or one that is only sent if a text is empty or missing, with the reason. `isOne` says that the hole surely is this operation and no other one with its
 * method. */
type Known = { operation: string } | { hole: string; method: string | undefined; op: string; isOne: boolean };
type Answer = Known | { hole: string; method: string | undefined; op?: never } | undefined;

/** Who calls a function: surely, and perhaps, with the reason. `unseen` is the first place from where somebody can call it that nobody sees. */
interface Callers { calls: Call[]; perhaps: { at: ts.Node; why: string }[]; unseen: string | undefined }

/** Holes of functions that nobody calls in one project. Another project can have the callers. */
export class Waiting {
  readonly holes = new Map<string, () => void>();
  readonly called = new Set<string>();
  /** The words by which code that is not read can call a function that sends for its callers. */
  readonly words = new Map<string, Set<string>>();
  print(): void { for (const [k, act] of this.holes) if (!this.called.has(k)) act(); }
}

export class Http {
  private readonly texts: Texts;
  private readonly clients: Clients;
  private readonly callers = new Map<ts.Node, Callers>();

  constructor(private readonly p: Program, private readonly waiting: Waiting) {
    this.clients = new Clients(p);
    this.texts = new Texts(p, this.clients.special, this.clients.keyFor, this.clients.isSender);
  }

  read(): void {
    const files = this.p.program.getSourceFiles().filter((sf) => !sf.isDeclarationFile && this.p.names.inside(sf.fileName) !== undefined);
    for (const sf of files) {
      const visit = (n: ts.Node): void => {
        if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return;
        if ((ts.isCallExpression(n) || ts.isNewExpression(n)) && this.clients.canSend(n)) {
          const sent = this.clients.read(n, this.texts);
          if (typeof sent === "string") this.hole(n, this.unknown(n, sent), undefined, []);
          else if (sent) this.follow(n, sent);
          else {
            const name = this.clients.unread(n);
            if (name !== undefined) this.hole(n, `${this.p.at(n)} sends an HTTP request with ${name}, and this client is not read`, undefined, []);
            else {
              const by = this.clients.foreign(n.expression, this.texts);
              if (by !== undefined && n.arguments?.some((a) => !ts.isSpreadElement(a) && this.isAddress(n, this.texts.of(a)))) this.hole(n, `${this.p.at(n)} gives an address to ${by}, which is not installed or has no types, so nobody knows what it sends`, undefined, []);
            }
          }
        }
        // A client can have any name, so each value is asked for its type.
        const x = ts.isIdentifier(n) ? this.texts.reference(n) : ts.isCallExpression(n) || ts.isNewExpression(n) || ts.isElementAccessExpression(n) || ts.isAwaitExpression(n) ? n : undefined;
        if (x && this.clients.isObject(x)) this.given(x);
        else if (x) { this.handed(n, x); if (this.clients.holds(this.p.checker.getTypeAtLocation(x))) this.hidden(x); }
        ts.forEachChild(n, visit);
      };
      visit(sf);
    }
  }

  /** For a function and a text that has a parameter of it: how far it was looked for an address, and whether one came. */
  private readonly begins = new Map<string, { depth: number; is: boolean }>();
  /** Whether a text begins as an address does, `/` or `http`, also if a caller gives it. */
  private isAddress(at: ts.Node, all: readonly Option[], depth = deepest): boolean {
    return all.some((o) => {
      const first = o.all[0]!.bits?.[0];
      if (typeof first === "string") return /^(\/|http)/i.test(first);
      const f = first && isSlot(first) ? this.nextFunction({ at, option: o, way: [], depth: 0 }) : undefined;
      if (!f || depth === 0) return false;
      // Many places lead to one function, and its callers say the same for each of them. What was found with fewer steps is there with more, and what was not found with more is not there with fewer.
      const key = `${idOf(f)} ${keyOf(o)} ${[...o.when.values()].map((c) => `${idOf(c.in)}${c.instead ? "?" : ""}`).join()}`;
      const known = this.begins.get(key);
      if (known && (known.is ? known.depth <= depth : known.depth >= depth)) return known.is;
      const is = this.callersOf(f).calls.some((c) => this.isAddress(c, this.texts.through([o], f, c), depth - 1));
      this.begins.set(key, { depth, is });
      return is;
    });
  }

  // ### From the client to who knows the address

  private follow(call: ts.CallExpression | ts.NewExpression, sent: readonly Option[]): void {
    const todo: State[] = this.texts.guarded(call, sent).map((option) => ({ at: call, option: this.texts.settle([option], call), way: [], depth: 0 })).flatMap(({ option, ...s }) => option.map((o) => ({ ...s, option: o })));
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
      const { calls, perhaps, unseen } = this.callersOf(f);
      const slots = this.slotsOf(s.option).filter((x) => x.param.parent === f);
      const way = [...s.way, ...slots.filter((x, i) => slots.findIndex((y) => y.param === x.param) === i)];
      const waits = `${this.p.at(call)} ${this.p.at(f)}`;
      if (calls.length || perhaps.length) this.waiting.called.add(waits);
      if (unseen !== undefined) this.print({ ...s, way }, unseen);
      else if (perhaps.length && s.home) this.print(s);
      for (const x of s.home ? [] : perhaps) this.holes.push({ at: x.at, why: this.unknown(x.at, x.why), method: this.methodOf(s.option), way });
      if (unseen === undefined && !calls.length && !perhaps.length) {
        if (s.home) this.print(s);
        else {
          const { unit } = this.p.out;
          this.waiting.holes.set(waits, () => { const now = this.p.out.unit; this.p.out.unit = unit; this.print({ ...s, way }, "nobody here calls the function that takes it"); this.flush(); this.p.out.unit = now; });
        }
      }
      for (const c of calls) {
        if (c.pos >= f.pos && c.end <= f.end && c.getSourceFile() === f.getSourceFile() && !isFunctionValue(f)) {
          this.holes.push({ at: c, why: this.unknown(c, "a function calls itself with another address"), method: this.methodOf(s.option), way });
          continue;
        }
        for (const o of this.texts.through(this.texts.guarded(c, [s.option]), f, c)) {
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
    const known = all.flatMap((a) => (a && ("operation" in a || a.op !== undefined) ? [a as Known] : []));
    if (known.length === all.length) s.home = { at: s.at, answers: known, way: s.way };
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

  private callersOf(f: ts.SignatureDeclaration): Callers {
    let c = this.callers.get(f);
    if (!c) this.callers.set(f, (c = this.findCallers(f)));
    return c;
  }

  /** Each place that names a function either calls it, or it can be called from there in a way that nobody follows. */
  private findCallers(f: ts.SignatureDeclaration): Callers {
    const holder = this.holderOf(f);
    if (!holder) {
      const call = isFunctionValue(f) ? whole(f).parent : undefined;
      const isRun = call && ts.isCallExpression(call) && (call.expression === whole(f) || this.texts.isEach(f, call) || this.clients.keyFor(call, f));
      return isRun ? { calls: [call], perhaps: [], unseen: undefined } : { calls: [], perhaps: [], unseen: `${this.p.at(f)} is a function that somebody else calls` };
    }
    const calls = new Set<Call>();
    const perhaps = new Map<ts.Node, string>();
    let unseen: string | undefined;
    const lost = (n: ts.Node, why: string): void => { unseen ??= `${this.p.at(n)} ${why}`; };
    const seen = new Set<ts.Node>();
    const { texts } = this;

    const look = (declared: ts.Declaration, name: string): void => {
      if (seen.has(declared)) return;
      seen.add(declared);
      setOf(this.waiting.words, name === "default" ? stemOf(declared) : name).add(this.p.names.one(f));
      const member = isMember(declared) ? declared : undefined;
      const owner = member && this.ownerOf(member);
      const object = member && ts.isObjectLiteralExpression(member.parent) ? member.parent : undefined;
      const isSet = member !== undefined && texts.isSet(member, name);
      const isOpen = member !== undefined && !ts.isConstructorDeclaration(f) && texts.isReplaced(member);
      const names = (t: ts.Type, word: string): boolean => this.p.checker.getPropertyOfType(this.p.checker.getNonNullableType(t), word)?.declarations?.includes(declared) ?? false;

      for (const word of new Set([name, ...texts.otherNames(declared, name)])) for (const n of texts.mentions(word)) {
        const up = n.parent;
        // `const { get } = api`
        if (ts.isBindingElement(up) && (up.propertyName ?? up.name) === n && ts.isObjectBindingPattern(up.parent)) {
          const t = this.p.checker.getTypeAtLocation(up.parent);
          if (up === (declared as ts.Node)) continue;
          if (names(t, word)) { if (object && !(ts.isVariableDeclaration(up.parent.parent) && up.parent.parent.initializer && this.comesFrom(up.parent.parent.initializer, object))) lost(n, `takes ${word} of an object that can be another one`); else if (ts.isIdentifier(up.name)) look(up, up.name.text); else lost(n, `takes ${word} apart`); }
          else if (member && this.p.isUnknown(t)) lost(n, `takes ${word} of a value whose type is any`);
          continue;
        }
        if (ts.isImportSpecifier(up) && (up.propertyName ?? up.name) === n) {
          if (!this.p.meaning(up.name).symbol) lost(n, `imports ${word} from a file that is not found`);
          continue;
        }
        const x = texts.reference(n);
        if (!x) {
          // `spyOn(api, "get")` and `call(api, "get")`
          const call = ts.isStringLiteralLike(n) && ts.isCallExpression(up) && !this.onlyLooks(up) ? up : undefined;
          if (member && call?.arguments.some((a) => a !== n && names(this.p.checker.getTypeAtLocation(a), word))) lost(n, `gives the name ${word} to somebody who can call it`);
          continue;
        }
        if ((declared as ts.NamedDeclaration).name === n) continue;
        const s = texts.symbolAt(n);
        const e = whole(x);
        const at = e.parent;
        const isCall = (ts.isCallExpression(at) || ts.isNewExpression(at)) && at.expression === e;
        if (!s) {
          if (texts.isUnknownAccess(n) ? member !== undefined || isExported(declared) : !this.p.meaning(n).known) lost(n, `can be ${word}, and nothing says what it is`);
          continue;
        }
        if (!s.declarations?.includes(declared)) {
          if (isCall && owner && ts.isPropertyAccessExpression(x) && this.canStand(owner, x.expression, s)) {
            if (this.implementers(word, x.expression, s) === 1) calls.add(at);
            else perhaps.set(at, `${word} can be one of several functions`);
          }
          continue;
        }
        const receiver = ts.isPropertyAccessExpression(x) ? bare(x.expression) : undefined;
        const isExact = receiver && (ts.isNewExpression(receiver) || receiver.kind === ts.SyntaxKind.SuperKeyword);
        if (isCall && (isSet || (object && !(receiver && this.comesFrom(receiver, object))) || (isOpen && !isExact) || (s.declarations.length > 1 && !s.declarations.every((d) => texts.codeOf(d) === f)))) perhaps.set(at, `${word} can be one of several functions`);
        else if (isCall || (ts.isJsxOpeningLikeElement(at) && at.tagName === e)) calls.add(at as Call);
        else if (this.clients.keyFor(at, bare(e as ts.Expression))) calls.add(at as Call);
        else if (ts.isJsxClosingElement(at) || ts.isTypeOfExpression(at) || ts.isExpressionStatement(at) || this.onlyLooks(at)) continue;
        else if (ts.isPropertyAccessExpression(at) && (ts.isClassLike(declared) || !/^(call|apply|bind)$/.test(at.name.text))) continue;
        else if (ts.isBinaryExpression(at) && (/^[!=]==?$/.test(at.operatorToken.getText()) || (at.left === e && /^(&&|=)$/.test(at.operatorToken.getText())))) continue;
        else if (ts.isExportAssignment(at)) look(at, "default");
        else if (ts.isVariableDeclaration(at) && ts.isIdentifier(at.name) && !at.type && ts.getCombinedNodeFlags(at) & ts.NodeFlags.Const) look(at, at.name.text);
        else if (ts.isShorthandPropertyAssignment(at)) look(at, at.name.text);
        else if (ts.isPropertyAssignment(at) && memberName(at.name) === "fetcher" && this.clients.given(texts)?.f === f) continue;
        else if (ts.isPropertyAssignment(at) && memberName(at.name) !== undefined) look(at, memberName(at.name)!);
        else lost(n, `gives ${word} to somebody who can call it`);
      }
      if (!member) return;
      for (const [node, object] of this.byKey()) if (names(this.p.checker.getTypeAtLocation(object), name)) lost(node, `takes a member by a key that is computed, and it can be ${name}`);
    };
    look(holder, ts.isClassLike(holder) ? holder.name?.text ?? "default" : memberName((holder as ts.NamedDeclaration).name) ?? "default");
    const given = this.clients.given(this.texts);
    if (given?.f === f) for (const c of given.calls) calls.add(c);
    return { calls: [...calls], perhaps: [...perhaps].map(([at, why]) => ({ at, why })), unseen };
  }

  /** Whether this surely is the object that is written there, and no other one of the same type. */
  private comesFrom(value: ts.Expression, object: ts.ObjectLiteralExpression, depth = 8): boolean {
    const e = bare(value);
    const next = (x: ts.Expression | undefined): boolean => x !== undefined && depth > 0 && this.comesFrom(x, object, depth - 1);
    const by = (d: ts.Declaration | undefined): boolean => {
      if (!d) return false;
      if (ts.isVariableDeclaration(d)) return (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) !== 0 && next(d.initializer);
      if (ts.isExportAssignment(d)) return next(d.expression);
      const name = "name" in d ? memberName((d as ts.NamedDeclaration).name) : undefined;
      if (!isMember(d) || ts.isMethodDeclaration(d) || name === undefined || this.texts.isSet(d, name)) return false;
      return ts.isShorthandPropertyAssignment(d) ? by(this.p.checker.getShorthandAssignmentValueSymbol(d)?.valueDeclaration) : next(d.initializer);
    };
    if (e === object) return true;
    if (e.kind === ts.SyntaxKind.ThisKeyword) return e.pos >= object.pos && e.end <= object.end && e.getSourceFile() === object.getSourceFile();
    if (ts.isIdentifier(e)) return by(this.p.meaning(e).symbol?.declarations?.[0]);
    if (ts.isPropertyAccessExpression(e)) return by(this.p.meaning(e.name).symbol?.declarations?.[0]);
    if (ts.isAwaitExpression(e)) return next(e.expression);
    if (!ts.isCallExpression(e)) return false;
    if (e.expression.getText() === "Object.freeze") return next(e.arguments[0]);
    // `useApi()`, where the object is what this function gives back.
    const f = this.texts.oneFunction(e.expression);
    if (!f || !("body" in f) || !f.body) return false;
    if (!ts.isBlock(f.body)) return next(f.body as ts.Expression);
    let is = false, isOther = false;
    const visit = (n: ts.Node): void => {
      if (ts.isFunctionLike(n)) return;
      if (ts.isReturnStatement(n)) { if (next(n.expression)) is = true; else isOther = true; }
      ts.forEachChild(n, visit);
    };
    visit(f.body);
    return is && !isOther;
  }

  private keys: [ts.Node, ts.Expression][] | undefined;
  /** Each `x[key]` and `Object.values(x)`. */
  private byKey(): [ts.Node, ts.Expression][] {
    if (this.keys) return this.keys;
    const all: [ts.Node, ts.Expression][] = this.keys = [];
    this.texts.mentions("");
    for (const n of this.texts.byKey) {
      if (ts.isElementAccessExpression(n)) { if (!ts.isNumericLiteral(n.argumentExpression)) all.push([n, n.expression]); }
      else if (/^Object\.(values|entries)$/.test(n.expression.getText()) && n.arguments[0]) all.push([n, n.arguments[0]]);
    }
    return all;
  }

  /** What has the name of this function: itself, its class, or the variable or the member that it is put into. */
  private holderOf(f: ts.SignatureDeclaration): ts.Declaration | undefined {
    if (ts.isConstructorDeclaration(f)) return f.parent;
    if (ts.isFunctionDeclaration(f) || ts.isMethodDeclaration(f)) return f;
    if (!isFunctionValue(f)) return undefined;
    let up = whole(f).parent;
    // `useCallback(f, [])` gives back what it got.
    if (ts.isCallExpression(up) && /^(React\.)?useCallback$/.test(up.expression.getText()) && up.arguments[0] === whole(f)) up = whole(up).parent;
    const isConst = ts.isVariableDeclaration(up) && ts.isIdentifier(up.name) && (ts.getCombinedNodeFlags(up) & ts.NodeFlags.Const) !== 0;
    return isConst || ts.isPropertyDeclaration(up) || ts.isPropertyAssignment(up) || ts.isExportAssignment(up) ? up as ts.Declaration : undefined;
  }

  private readonly owners = new Map<ts.Node, ts.Type | undefined>();
  /** The type of the object or the class that has this member. */
  private ownerOf(d: ts.Node): ts.Type | undefined {
    if (!this.owners.has(d)) this.owners.set(d, this.findOwner(d));
    return this.owners.get(d);
  }

  private findOwner(d: ts.Node): ts.Type | undefined {
    if (ts.isClassLike(d.parent)) {
      const s = d.parent.name && this.p.checker.getSymbolAtLocation(d.parent.name);
      return s && !(ts.getCombinedModifierFlags(d as ts.Declaration) & (ts.ModifierFlags.Static | ts.ModifierFlags.Private)) ? this.p.checker.getDeclaredTypeOfSymbol(s) : undefined;
    }
    return ts.isObjectLiteralExpression(d.parent) ? this.p.checker.getTypeAtLocation(d.parent) : undefined;
  }

  /** Whether `e.get`, which is declared without code or in a class above, can be the member of this owner. */
  private canStand(owner: ts.Type, e: ts.Expression, s: ts.Symbol): boolean {
    const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(e));
    if (!(s.declarations?.some((d) => this.p.names.isInside(d)) ?? false) || this.p.isUnknown(t) || !this.p.checker.isTypeAssignableTo(owner, t)) return false;
    return s.declarations!.every((d) => !this.texts.codeOf(d)) || (owner.isClass() && this.isBelow(owner, t));
  }

  private isBelow(owner: ts.Type, t: ts.Type): boolean { return (owner.getBaseTypes() ?? []).some((b) => b.symbol === t.symbol || this.isBelow(b, t)); }

  private readonly counts = new Map<ts.Symbol, Map<ts.Type, number>>();
  /** How many functions of the repository can stand there. It depends only on the member and on the type of `e`. */
  private implementers(word: string, e: ts.Expression, s: ts.Symbol): number {
    const t = this.p.checker.getTypeAtLocation(e);
    let by = this.counts.get(s);
    if (!by) this.counts.set(s, (by = new Map()));
    let n = by.get(t);
    if (n === undefined) by.set(t, (n = this.countImplementers(word, e, s)));
    return n;
  }

  private countImplementers(word: string, e: ts.Expression, s: ts.Symbol): number {
    const all = new Set<ts.Node>(s.declarations?.filter((d) => this.texts.codeOf(d)));
    for (const n of this.texts.mentions(word)) {
      const d = n.parent;
      if (!isMember(d) || (d as ts.NamedDeclaration).name !== n) continue;
      const owner = this.ownerOf(d);
      if (owner && this.canStand(owner, e, s)) all.add(d);
    }
    return all.size;
  }

  // ### What is printed

  private answer(o: Option): Answer {
    if (o.when.has(unsure)) return { hole: "it depends twice on something that can change in between", method: undefined };
    const [method, url, base] = o.all as Request;
    const pieces = (x: readonly (Piece | Slot)[]): Piece[] => x.map((b) => (typeof b === "object" && "param" in b ? { unknown: "any" } : b));
    const verb = method.nil === "null" ? undefined : method.nil ? "GET" : known(method)?.toUpperCase();
    if (method.bits && known(method) === "") return { hole: "its method is empty", method: undefined };
    if (!url.bits) return { hole: "nothing is there for its address", method: verb };
    const words = o.when.get(replaces);
    const changed = words && (JSON.parse(words.is) as string[][]).find(([, ...of]) => of.some((w) => url.bits.some((b) => typeof b === "string" && b.includes(w))));
    if (changed) return { hole: changed[0]!, method: verb };
    const all = based(pieces(base.bits ?? []), pieces(url.bits));
    const named = route(all);
    if (!named) return undefined;
    // `…user` helps who looks for the server.
    const shape = pieces(url.bits).map((x) => (typeof x === "string" ? x : "…")).join("").replace(/\s+/g, " ").slice(0, 80);
    const r = "hole" in named && /\w/.test(shape) && shape.includes("…") ? { hole: `${named.hole}: ${shape}` } : named;
    if (verb === undefined || !/^[A-Z]+$/.test(verb)) return { hole: "path" in r ? `its path is ${r.path}, and its method is not known` : `its method is not known, and ${r.hole}`, method: undefined };
    if (!("path" in r)) return { hole: r.hole, method: verb };
    const texts = [...o.when].filter(([k]) => k.startsWith(ifOnly));
    if (!texts.length) return { operation: `${verb} ${r.path}` };
    const why = `only if ${[...new Set(texts.map(([, c]) => c.is))].join(" and ")}`;
    // That text can be one of the parts that are not known.
    const op = `${verb} ${r.path}`;
    return { hole: `sends ${op} ${why}`, method: verb, op, isOne: !(texts.some(([k]) => k.startsWith(ifLoose)) && r.path.includes("{}")) };
  }

  private unknown(at: ts.Node, why: string): string { return `${this.p.at(at)} sends an HTTP request whose operation is not known: ${why}`; }

  private methodOf(o: Option): string | undefined {
    const m = o.all[0]!;
    const verb = m.nil ? "GET" : known(m)?.toUpperCase();
    return verb !== undefined && /^[A-Z]+$/.test(verb) ? verb : undefined;
  }

  private print(s: State, why?: string): void {
    if (s.home) {
      const { at, way } = s.home;
      for (const a of s.home.answers) this.push(at, a, way);
      return;
    }
    for (const o of this.texts.settle([s.option])) {
      const a = this.answer(o);
      if (!a) continue;
      this.push(s.at, a, s.way, why);
    }
  }

  private push(at: ts.Node, a: NonNullable<Answer>, way: readonly Slot[], more?: string): void {
    if ("operation" in a) this.operations.push({ at, op: a.operation, way });
    else if (a.op !== undefined) this.holes.push({ at, way, method: a.method, op: a.op, ...(a.isOne && { to: a.op }), why: `${this.p.at(at)} ${a.hole}` });
    else this.holes.push({ at, way, method: a.method, why: this.unknown(at, a.hole + (more === undefined ? "" : `, and ${more}`)) });
  }

  private readonly printed = new Set<string>();
  /** The operations of the call that is followed. */
  private operations: { at: ts.Node; op: string; way: readonly Slot[] }[] = [];
  private holes: { at: ts.Node; why: string; method: string | undefined; way: readonly Slot[]; to?: string; op?: string }[] = [];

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
    const sent = new Set(wide);
    for (const h of holes) if (h.to !== undefined) wide.add(`${idOf(h.at)} ${h.to}`);
    this.holes = [];
    const whys = new Map<string, string>();
    for (const h of holes) {
      // `/a?x=${x}` and `/a` are one operation, so it is sent in any case. `/{prefix}/a` has `/a` in it.
      if (h.op !== undefined && (sent.has(`${idOf(h.at)} ${h.op}`) || wide.has(`${idOf(h.at)} ${h.op.replace(" ", " /{prefix}")}`))) continue;
      const key = `${idOf(h.at)} ${h.to ?? h.method}`;
      if (!whys.has(key)) whys.set(key, h.why);
      this.hole(h.at, whys.get(key)!, h.method, h.way, h.to);
    }
  }

  private sends(at: ts.Node, op: string, way: readonly Slot[]): void {
    this.each(at, (from) => this.p.link(from, "sends", op, at, true));
    for (const [place] of this.places(way)) this.p.link([place], "sends", op, at, true);
  }

  private hole(at: ts.Node, why: string, method: string | undefined, way: readonly Slot[], to?: string): void {
    const say = (from: string): void => (to === undefined ? this.p.out.httpHole(from, why, method) : this.p.out.oneHole(from, why, to));
    this.each(at, (from) => from.forEach(say));
    for (const [place] of this.places(way)) say(place);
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

  /** Each place that names `fetch` or `axios.get` calls it, or gives it to code of the repository that has it under the type of `fetch`. Anybody else can send with it. */
  private handed(id: ts.Node, x: ts.Expression): void {
    const own = this.clients.typed(x)[0];
    // `(given ?? fetch)(url)` still has the type of `fetch`. TypeScript drops one of two types that fit each other.
    const e = own ? oneOf(x, (y) => this.clients.typed(y).includes(own)) : whole(x) as ts.Expression;
    const up = e.parent;
    if ((ts.isCallExpression(up) || ts.isNewExpression(up)) && up.expression === e) {
      if (id.getText() === "Request" && ts.isNewExpression(up) && this.texts.isGlobal(x, "Request")) this.made(up);
      return;
    }
    if (ts.isPropertyAccessExpression(up) || ts.isTypeOfExpression(up) || ts.isExpressionStatement(up) || ts.isIfStatement(up) || ts.isPrefixUnaryExpression(up) || this.onlyLooks(up) || this.texts.isWritten(x)) return;
    if (ts.isBinaryExpression(up) && (/^[!=]==?$/.test(up.operatorToken.getText()) || (up.left === e && up.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken))) return;
    if (!this.clients.isFunction(x)) return;
    // `window.fetch = new Proxy(window.fetch, …)` that only passes the request on.
    const set = ts.isNewExpression(up) ? whole(up).parent : undefined;
    if (set && ts.isBinaryExpression(set) && set.right === whole(up) && this.clients.isSameFetch(set.left)) return;
    const key = this.clients.keyFor(up, bare(e));
    if (key) {
      const sent = this.clients.readKeyed(x, this.texts.key(key), this.texts);
      return typeof sent === "string" ? this.hole(up, this.unknown(up, sent), undefined, []) : this.follow(up as ts.CallExpression, sent);
    }
    // `const send = fetch`: a call of it has the type of `fetch`.
    if (ts.isVariableDeclaration(up) && !up.type && !this.p.isAny(this.p.checker.getTypeAtLocation(x)) && ts.getCombinedNodeFlags(up) & ts.NodeFlags.Const) return;
    const want = this.p.checker.getContextualType(e);
    const to = ts.isCallExpression(up) || ts.isNewExpression(up) ? this.p.checker.getResolvedSignature(up)?.declaration : undefined;
    const by = want && this.p.checker.getNonNullableType(want).getCallSignatures()[0]?.declaration;
    if (own !== undefined && by === own && (to === undefined || this.p.names.isInside(to))) return;
    this.lost(id);
  }

  /** An object of a client goes to a place whose type says something else, so the calls there do not show that they send. */
  private given(x: ts.Expression): void {
    const e = oneOf(x, () => true);
    const up = e.parent;
    const want = ts.isExpression(e) && !ts.isPropertyAccessExpression(up) ? this.p.checker.getContextualType(e) : undefined;
    const to = ts.isCallExpression(up) || ts.isNewExpression(up) ? up.expression === e ? undefined : this.p.checker.getResolvedSignature(up)?.declaration : up;
    // A library that gets it is a limit, and a place without a type of its own takes the one of the client.
    if (!to || !this.p.names.isInside(to)) return;
    // `[client, other]` and two `return` have one type for both.
    const f = ts.isReturnStatement(up) ? functionOf(up) : undefined;
    const both = want ? undefined : ts.isArrayLiteralExpression(up) ? this.p.checker.getTypeAtLocation(up).getNumberIndexType() : f && ts.isFunctionLike(f) ? this.p.checker.getSignatureFromDeclaration(f as ts.SignatureDeclaration)?.getReturnType() : undefined;
    if (both && !this.clients.isObjectType(this.p.checker.getAwaitedType(both) ?? both)) return this.lost(x);
    if ((want && !this.clients.isObjectType(want)) || (e !== x && !this.clients.isObjectType(this.p.checker.getTypeAtLocation(e)))) this.lost(x);
  }

  /** An object that has a client in it is seen as `any` from here on. */
  private hidden(x: ts.Expression): void {
    const e = whole(x) as ts.Expression;
    const up = e.parent;
    const to = ts.isCallExpression(up) || ts.isNewExpression(up) ? up.expression === e ? undefined : this.p.checker.getResolvedSignature(up)?.declaration : up;
    const want = ts.isPropertyAccessExpression(up) ? undefined : this.p.checker.getContextualType(e);
    if (to && this.p.names.isInside(to) && ((want && this.p.isUnknown(want)) || this.p.isUnknown(this.p.checker.getTypeAtLocation(e)))) this.lost(x);
  }

  /** `new Request("/users")` sends nothing. Who gets it does, and that is known only if it is `fetch`. */
  private made(n: ts.NewExpression): void {
    const e = whole(n);
    const up = e.parent;
    if (ts.isCallExpression(up) && this.clients.isSender(up)) return;
    if (ts.isNewExpression(up) && this.texts.isGlobal(up.expression, "Request")) return;
    if (ts.isVariableDeclaration(up) || ts.isReturnStatement(up) || ts.isArrowFunction(up)) return;
    const to = ts.isCallExpression(up) ? this.p.checker.getResolvedSignature(up)?.declaration : undefined;
    if (to && this.p.names.isInside(to)) return;
    this.hole(n, this.unknown(n, "it is a Request that goes to somebody who can send it"), undefined, []);
  }

  /** `expect(get)` and `vi.mocked(get)` in a test do not call what they get. */
  private onlyLooks(call: ts.Node): boolean {
    if (!ts.isCallExpression(call)) return false;
    const d = this.p.checker.getResolvedSignature(call)?.declaration;
    // The types of the runner are often only in the settings for tests.
    if (!d) return /^(expect|(vi|jest)\.(mocked|spyOn))$/.test(call.expression.getText());
    return !this.p.names.isInside(d) && /^(vitest|@vitest\/\w+|jest|@jest\/\w+|chai|sinon|expect|bun-types)$/.test(this.p.names.module(d.getSourceFile()));
  }

  private lost(id: ts.Node): void {
    this.hole(id, `${this.p.at(id)} hands on ${id.getText().slice(0, 40)}, and who gets it can send any HTTP request`, undefined, []);
  }
}

/** The choice that this is a part of, as in `on ? x : y` and `x ?? y`, as long as it fits. */
function oneOf(x: ts.Expression, fits: (e: ts.Expression) => boolean): ts.Expression {
  const e = whole(x) as ts.Expression;
  const up = e.parent;
  const is = (ts.isConditionalExpression(up) && up.condition !== e) || (ts.isBinaryExpression(up) && /^(\?\?|\|\|)$/.test(up.operatorToken.getText()));
  return is && fits(up) ? oneOf(up, fits) : e;
}

const isMember = (d: ts.Node): d is ts.MethodDeclaration | ts.PropertyDeclaration | ts.PropertyAssignment | ts.ShorthandPropertyAssignment =>
  ts.isMethodDeclaration(d) || ts.isPropertyDeclaration(d) || ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d);

/** Whether another file can have it. */
function isExported(d: ts.Declaration): boolean {
  return ts.isExportAssignment(d) || (ts.getCombinedModifierFlags(d) & ts.ModifierFlags.Export) !== 0 || d.getSourceFile().statements.some((s) => ts.isExportDeclaration(s) && !s.moduleSpecifier) || /\.[cm]?jsx?$/.test(d.getSourceFile().fileName);
}

/** The word that an import of a default export has most often: the name of its file. */
const stemOf = (d: ts.Node): string => Names.stem(d.getSourceFile().fileName).split("/").filter((x) => x !== "index").at(-1) ?? "";
