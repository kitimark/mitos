// Prints where each declaration of some files of TypeScript or JavaScript is, for `mitos show`. It only parses, so the code need not compile.
//
//     node js/main.js <root of the repository> [<word>] < the files, with a zero byte between them
//
// It is built alone with `names.ts`, as a `main.ts`. With a word it leaves out each name that does not end with it. `../README.md` says what the lines are.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { Names, bare, isAssignment, memberName } from "./names.js";

type Kind = "named" | "part" | "unnamed";

const root = process.argv[2] ?? ".";
const word = process.argv[3] ?? "";
const files = fs.readFileSync(0, "utf8").split("\0");
const index = new Map(files.map((f, i) => [f, i]));
const out: string[] = [];
/** The functions and classes inside of a function. They stand behind all others, since what joins signatures looks at neighbours. */
const inside: string[] = [];

/** Paths without the ending that several files have, such as `a.ts` beside `a.tsx`. */
function clashes(): Set<string> {
  const twice = new Set<string>();
  const seen = new Set<string>();
  for (const dir of new Set(files.map((f) => path.posix.dirname(f)))) {
    let all: string[] = [];
    try { all = fs.readdirSync(path.join(root, dir)); } catch { /* its files are named as not read below */ }
    for (const f of all.filter((x) => /\.[cm]?[jt]sx?$/.test(x))) {
      const stem = Names.stem(path.posix.join(dir, f));
      (seen.has(stem) ? twice : seen).add(stem);
    }
  }
  return twice;
}

const names = new Names(root, clashes());
names.holds = () => true; // each field has a name here, whatever it holds

const isCode = (m: ts.Node): boolean => ts.isMethodDeclaration(m) || ts.isAccessor(m) || ts.isConstructorDeclaration(m) ||
  ((ts.isPropertyDeclaration(m) || ts.isPropertyAssignment(m)) && m.initializer !== undefined && holdsCode(bare(m.initializer)));
const holdsCode = (e: ts.Expression): boolean => ts.isArrowFunction(e) || ts.isFunctionExpression(e) || ts.isClassExpression(e);

/** The rows of functions without code: name, file and first line. */
const bodyless = new Set<string>();

/** A file, or a part of one that is parsed alone. */
class Source {
  private readonly sf: ts.SourceFile;
  readonly errors: readonly number[];

  /** `shift` lines of the file are before this text. `broken` is the line of the first error of the file, if this can be wrong because of it. */
  constructor(private readonly file: string, private readonly text: string, private readonly shift = 0, private readonly broken = 0) {
    this.sf = ts.createSourceFile(path.posix.join(root, file), text, { languageVersion: ts.ScriptTarget.Latest, jsDocParsingMode: ts.JSDocParsingMode.ParseNone }, true);
    const found = (this.sf as unknown as { parseDiagnostics?: readonly ts.Diagnostic[] }).parseDiagnostics ?? [];
    this.errors = found.map((d) => this.line(d.start ?? 0));
  }

  // Only a line end counts, as for all that shows a file. TypeScript also counts two other signs.
  private starts: number[] | undefined;
  private line(pos: number): number {
    if (!this.starts) {
      this.starts = [0];
      for (let i = this.text.indexOf("\n"); i >= 0; i = this.text.indexOf("\n", i + 1)) this.starts.push(i + 1);
    }
    let [low, high] = [0, this.starts.length];
    while (high - low > 1) {
      const mid = (low + high) >> 1;
      if ((this.starts[mid] ?? 0) <= pos) low = mid; else high = mid;
    }
    return low + 1;
  }

  /** The first line of a node with the comments right above it. */
  private from(n: ts.Node): number {
    let first = this.line(n.getStart(this.sf));
    const before = ts.getLeadingCommentRanges(this.text, n.getFullStart()) ?? [];
    for (const c of before.reverse()) {
      const [a, b] = [this.line(c.pos), this.line(c.end)];
      // A comment that ends the line of what is before belongs to that.
      const margin = this.text.slice(this.text.lastIndexOf("\n", c.pos - 1) + 1, c.pos).trim() === "";
      if (b + 1 < first || !margin || this.text.startsWith("#!", c.pos)) break;
      first = a;
    }
    return first;
  }

  private put(kind: Kind, name: string, first: number, last: number): void {
    out.push([kind, name.replace(/\s+/g, " "), index.get(this.file), first + this.shift, last + this.shift, this.broken || ""].join("\t"));
  }

  /** A signature without code. What has it can stand behind it, in another part. */
  private leavesOpen(all: readonly string[], n: ts.Node): void {
    for (const name of all) bodyless.add([name.replace(/\s+/g, " "), index.get(this.file), this.from(n) + this.shift].join("\t"));
  }

  private node(kind: Kind, all: readonly string[], n: ts.Node, last: ts.Node = n): void {
    for (const name of all) this.put(kind, name, this.from(n), this.line(last.getEnd()));
  }

  read(): void { this.statements(this.sf.statements); this.inner(); }

  /** The functions, classes and methods inside of a function, with the names that the reader gives them: `a.make.check@3:3`. One that a variable holds has the name of that. */
  private inner(): void {
    const todo: [ts.Node, string | undefined][] = [[this.sf, undefined]];
    for (let next = todo.pop(); next; next = todo.pop()) {
      const [n, owner] = next;
      const held = (ts.isVariableDeclaration(n) || ts.isPropertyAssignment(n) || ts.isPropertyDeclaration(n)) && n.initializer && holdsCode(bare(n.initializer)) ? bare(n.initializer) : undefined;
      const code = held ?? ((ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || ts.isAccessor(n)) && n.body || ts.isClassDeclaration(n) ? n : undefined);
      const name = code && !names.hasOwn(n) ? memberName((n as ts.NamedDeclaration).name as ts.Node | undefined) : undefined;
      let around = owner;
      if (code && name !== undefined) {
        const ofClass = owner !== undefined && ts.isClassLike(n.parent);
        const at = code.getStart(this.sf);
        const full = `${owner ?? names.of(n)[0] ?? ""}.${name}` + (ofClass ? "" : `@${this.line(at) + this.shift}:${at - this.text.lastIndexOf("\n", at - 1)}`);
        const lines = ts.isVariableDeclaration(n) && ts.isVariableDeclarationList(n.parent) && ts.isVariableStatement(n.parent.parent) && n.parent.declarations.length === 1 ? n.parent.parent : n;
        inside.push(["inner", full, index.get(this.file), this.from(lines) + this.shift, this.line(lines.getEnd()) + this.shift, this.broken || ""].join("\t"));
        if (ofClass || ts.isClassLike(code)) around = full;
      }
      // What a class of the file has is named there, and what is in it starts again.
      ts.forEachChild(n, (c) => { todo.push([c, around]); });
    }
  }

  get tree(): ts.SourceFile { return this.sf; }

  /** Whether each statement starts in this line, or before it with a decorator. */
  startsIn(line: number): boolean { return this.sf.statements.length > 0 && this.sf.statements.every((s) => this.line(s.getStart(this.sf)) <= line); }

  private get own(): ts.NodeArray<ts.ClassElement> | undefined {
    const [c, more] = this.sf.statements;
    return c && !more && ts.isClassDeclaration(c) ? c.members : undefined;
  }

  isOneMember(): boolean { return !this.errors.length && this.own?.length === 1; }

  readMembers(): void { for (const c of this.sf.statements) if (ts.isClassDeclaration(c)) this.members(c); this.inner(); }

  private statements(all: readonly ts.Statement[]): void {
    for (let i = 0; i < all.length; i++) {
      const s = all[i];
      if (!s) continue;
      if (ts.isFunctionDeclaration(s)) {
        // The signatures of a function that has several stand before its code, and are one with it.
        let last = s;
        for (let next = all[i + 1]; !last.body && next && ts.isFunctionDeclaration(next) && next.name?.text === s.name?.text; next = all[++i + 1]) last = next;
        this.node("named", names.of(s), s, last);
        if (!last.body) this.leavesOpen(names.of(s), s);
      } else this.statement(s);
    }
  }

  private statement(s: ts.Statement): void {
    if (ts.isClassDeclaration(s)) {
      this.node("named", names.of(s), s);
      this.members(s);
    } else if (ts.isInterfaceDeclaration(s)) {
      this.node("named", names.of(s), s);
      this.fields(s.members);
    } else if (ts.isTypeAliasDeclaration(s)) {
      this.node("named", names.of(s), s);
      if (ts.isTypeLiteralNode(s.type)) this.fields(s.type.members);
    } else if (ts.isEnumDeclaration(s)) {
      this.node("named", names.of(s), s);
      for (const m of s.members) if (!ts.isComputedPropertyName(m.name)) this.node("part", names.of(s).map((n) => `${n}.${m.name.getText(this.sf).replace(/^["']|["']$/g, "")}`), m);
    } else if (ts.isModuleDeclaration(s)) {
      if (names.hasOwn(s)) this.node("named", names.of(s), s);
      else this.put("unnamed", `module ${s.name.text}`, this.from(s), this.line(s.getEnd()));
      let body = s.body;
      while (body && ts.isModuleDeclaration(body)) body = body.body as typeof body;
      if (body && ts.isModuleBlock(body)) this.statements(body.statements);
    } else if (ts.isExportAssignment(s)) {
      this.node("named", names.of(s), s);
      this.value(s.expression);
    } else if (ts.isVariableStatement(s)) {
      const all = s.declarationList.declarations;
      for (const d of all) {
        this.node("named", names.of(d), all.length === 1 ? s : d);
        if (d.initializer) this.value(d.initializer);
      }
    } else if (ts.isExpressionStatement(s)) this.expression(s, s.expression);
    else if (!ts.isImportDeclaration(s) && !ts.isExportDeclaration(s) && !ts.isEmptyStatement(s)) this.unnamed(s);
  }

  private expression(s: ts.ExpressionStatement, e: ts.Expression): void {
    if (isAssignment(e) && names.hasOwn(e)) {
      this.node("named", names.of(e), s);
      for (let v: ts.Expression = e; ; v = v.right) if (!isAssignment(v)) { this.value(v); break; }
      return;
    }
    this.unnamed(s);
    // A test is a call with a function, such as `it("works", () => {})`, and can have others in it.
    for (let c: ts.Expression = e; ts.isCallExpression(c); c = c.expression) for (const a of c.arguments) {
      if ((ts.isArrowFunction(a) || ts.isFunctionExpression(a)) && ts.isBlock(a.body)) for (const t of a.body.statements) {
        if (ts.isExpressionStatement(t) && ts.isCallExpression(t.expression) && t.expression.arguments.some(holdsCode)) this.expression(t, t.expression);
      }
    }
  }

  private unnamed(s: ts.Node): void {
    const first = s.getText(this.sf).split("\n")[0] ?? "";
    this.put("unnamed", first.length > 80 ? first.slice(0, 80) + "…" : first, this.from(s), this.line(s.getEnd()));
  }

  private value(e: ts.Expression): void {
    const v = bare(e);
    if (ts.isClassExpression(v)) this.members(v);
    if (ts.isObjectLiteralExpression(v)) for (const p of v.properties) if (names.hasOwn(p)) this.node(isCode(p) ? "named" : "part", names.of(p), p);
  }

  private members(c: ts.ClassLikeDeclaration): void {
    for (let i = 0; i < c.members.length; i++) {
      const m = c.members[i];
      if (!m) continue;
      const [all, first] = [ts.isConstructorDeclaration(m) ? names.of(c).map((n) => n + ".constructor") : names.hasOwn(m) ? names.of(m) : [], m];
      let last = m;
      const open = (x: ts.ClassElement): boolean => (ts.isMethodDeclaration(x) || ts.isConstructorDeclaration(x)) && !x.body;
      for (let next = c.members[i + 1]; open(last) && next && next.kind === m.kind && next.name?.getText(this.sf) === m.name?.getText(this.sf); next = c.members[++i + 1]) last = next;
      this.node(isCode(m) ? "named" : "part", all, first, last);
      if (open(last)) this.leavesOpen(all, first);
    }
  }

  private fields(all: readonly ts.TypeElement[]): void {
    for (const m of all) if (names.hasOwn(m)) this.node("part", names.of(m), m);
  }
}

/** A word, a text or a comment, with its lines. The first line is 0. */
interface Sign {
  first: number;
  last: number;
  column: number;
  comment: boolean;
  text: string;
  kind: ts.SyntaxKind;
}

/** Cuts a text as TypeScript does, whatever the syntax is. `lost` is the line of a comment or a template without an end. The scanner alone does not know if
 * a `/` divides, so the sign before it says that. */
function signs(text: string): { all: Sign[]; lost: number | undefined } {
  const all: Sign[] = [];
  let lost: number | undefined;
  let line = 0;
  let from = 0;
  let start = 0; // of the line
  const advance = (to: number): void => {
    for (let i = text.indexOf("\n", from); i >= 0 && i < to; i = text.indexOf("\n", i + 1)) { line++; start = i + 1; }
    from = Math.max(from, to);
  };
  const scanner = ts.createScanner(ts.ScriptTarget.Latest, false, ts.LanguageVariant.Standard, text);
  const open: number[] = []; // the brackets that are open in each `${ }`
  const K = ts.SyntaxKind;
  const ends = new Set([K.Identifier, K.PrivateIdentifier, K.NumericLiteral, K.BigIntLiteral, K.StringLiteral, K.NoSubstitutionTemplateLiteral, K.TemplateTail, K.CloseParenToken,
    K.CloseBracketToken, K.CloseBraceToken, K.RegularExpressionLiteral, K.ThisKeyword, K.SuperKeyword, K.PlusPlusToken, K.MinusMinusToken]);
  let before: ts.SyntaxKind = K.Unknown;
  for (let kind = scanner.scan(); kind !== K.EndOfFileToken; kind = scanner.scan()) {
    if (kind === K.SlashToken || kind === K.SlashEqualsToken) if (!ends.has(before)) kind = scanner.reScanSlashToken();
    if (kind === K.TemplateHead) open.push(0);
    else if (open.length && kind === K.OpenBraceToken) open.push((open.pop() ?? 0) + 1);
    else if (open.length && kind === K.CloseBraceToken) {
      const n = open.pop() ?? 0;
      if (n > 0) open.push(n - 1);
      else {
        kind = scanner.reScanTemplateToken(false);
        if (kind === K.TemplateMiddle) open.push(0);
      }
    }
    if (kind === K.WhitespaceTrivia || kind === K.NewLineTrivia) continue;
    const at = scanner.getTokenStart();
    advance(at);
    const [first, column] = [line, at - start];
    advance(scanner.getTokenEnd());
    const comment = kind === K.SingleLineCommentTrivia || kind === K.MultiLineCommentTrivia || kind === K.ShebangTrivia;
    if (scanner.isUnterminated() && kind !== K.StringLiteral && kind !== K.RegularExpressionLiteral) lost ??= first;
    all.push({ first, last: line, column, comment, text: comment ? "" : scanner.getTokenText(), kind });
    if (!comment) before = kind;
  }
  return { all, lost };
}

/** Lines from a `lost` one on, each by its look. */
const byLook = (lines: readonly string[], from: number): Sign[] => lines.flatMap((l, i): Sign[] => {
  const word = /^(\s*)([\w$@#"'[*]+|\S)/.exec(l);
  return i < from || !word ? [] : [{ first: i, last: i, column: word[1]?.length ?? 0, comment: /^\s*(\/\/|\/\*|\*)/.test(l), text: word[2] ?? "", kind: ts.SyntaxKind.Unknown }];
});

interface Part { first: number; word: number; last: number; sure: boolean; text: string }

/** Cuts the signs from `from` to `to` at each place where something starts: at the first sign of a line, `column` signs from the margin. A decorator belongs to
 * what comes after it. A part is sure if `clean` says so, no part with an error touches it, the comment above it has no such start in it, which can be one
 * that lost its end, and nothing before it stands left of it. */
function partsOf(all: readonly Sign[], lines: readonly string[], [from, to]: [number, number], column: number, clean: (p: Part) => boolean): Part[] {
  const looks = (l: string): boolean => l.slice(0, column).trim() === "" && /^[\w$@#"'[*]/.test(l.slice(column)) && !/^(?:else|catch|finally|from|extends|implements)\b/.test(l.slice(column));
  const starts = (k: number): boolean => {
    const s = all[k];
    return s !== undefined && !s.comment && s.column === column && looks(lines[s.first] ?? "") && (k === from || (all[k - 1]?.last ?? -1) < s.first);
  };
  const hidden = (s: Sign): boolean => s.last > s.first && lines.slice(s.first + 1, s.last + 1).some(looks);
  const parts: Part[] = [];
  let touched = -2;
  let left = false;
  let outside = false;
  for (let k = from; k < to;) {
    const s = all[k];
    if (!s) break;
    if (!starts(k)) {
      if (!s.comment) touched = s.last;
      k++;
      continue;
    }
    let [first, unsure] = [s.first, false];
    for (let j = k - 1; j >= from; j--) {
      const c = all[j];
      if (!c?.comment || c.last !== first - 1) break;
      const alone = j === 0 || (all[j - 1]?.last ?? -1) < c.first;
      // One that goes over a start can have lost its own end, and one behind something else its own line.
      unsure ||= c.last > c.first && (!alone || hidden(c));
      if (!alone) break;
      first = c.first;
    }
    let [n, last, decorates, word] = [k, s.last, s.text.startsWith("@"), s.first];
    for (; n < to; n++) {
      const x = all[n];
      if (!x) break;
      if (n > k && starts(n)) {
        if (!decorates) break;
        decorates = x.text.startsWith("@");
        word = x.first;
      }
      if (!x.comment) last = x.last;
      // A text that ends where something starts can have lost its own end.
      if (!x.comment && x.last > x.first && /^\s*[A-Za-z_@]/.test(lines[x.last] ?? "") && looks(lines[x.last] ?? "")) unsure = true;
      // Such as the end of the class, and what comes after it is of something else.
      if (n > k && !x.comment && x.column < column && (all[n - 1]?.last ?? -1) < x.first) left = true;
    }
    const p = { first, word, last, sure: false, text: lines.slice(first, last + 1).join("\n") };
    const good = clean(p);
    p.sure = good && !unsure && !outside && touched < first - 1;
    parts.push(p);
    touched = good ? -2 : last;
    outside ||= left;
    k = n;
  }
  return parts;
}

/** The last sign of these that is no comment. */
const lastOf = (all: readonly Sign[], to: number): number => { let k = to - 1; while (all[k]?.comment) k--; return k; };

/** Reads a file with an error: each statement alone, from its first word at the margin up to the next one. So the error stays in the statement that has it.
 * The parser cannot say that for a whole file: without a `}` it takes all that follows for code of one function. */
function byForm(file: string, text: string, broken: number): void {
  const lines = text.split("\n");
  const before = out.length;
  let { all, lost } = signs(text);
  if (lost !== undefined) { const from = lost; all = [...all.filter((s) => s.last < from), ...byLook(lines, from)]; }
  const module = names.module(ts.createSourceFile(path.posix.join(root, file), "", ts.ScriptTarget.Latest));
  const word = /^(?:(?:export|default|declare|abstract|async)\s+)*(?:function\s*\*?|class|const|let|var|type|interface|enum|namespace|module)\s+([\w$]+)/;
  // Two statements in one part start in one line, or the start of the second one is damaged.
  const clean = (p: Part): boolean => { const s = new Source(file, p.text, p.first); return !s.errors.length && s.startsIn(p.word - p.first + 1); };
  const limit = lost ?? Infinity;
  for (const p of partsOf(all, lines, [0, all.length], 0, clean)) {
    const mark = p.sure && p.last < limit ? 0 : broken;
    const part = new Source(file, p.text, p.first, mark);
    if (!part.errors.length) { part.read(); continue; }
    const line = lines[p.word] ?? "";
    const name = word.exec(line)?.[1];
    out.push([name ? "named" : "unnamed", name ? `${module}.${name}` : line.trim().slice(0, 80), index.get(file), p.first + 1, p.last + 1, broken].join("\t"));
    if (/^(?:export\s+|default\s+|declare\s+|abstract\s+)*class\b/.test(line)) methods(file, name, all, lines, p, limit, broken);
  }
  joinSignatures(lines, all, before);
}

/** The same for the members of a class with an error. They all begin as far from the margin as the first one. */
function methods(file: string, name: string | undefined, all: readonly Sign[], lines: readonly string[], c: Part, limit: number, broken: number): void {
  const at = all.findIndex((s) => s.first >= c.word);
  let to = all.findIndex((s) => s.first > c.last);
  if (to < 0) to = all.length;
  const from = all.findIndex((s, k) => k > at && k < to && s.first > c.word && !s.comment && s.column > 0 && (all[k - 1]?.last ?? 0) < s.first && /^[\w$@#"'[*]/.test(s.text));
  if (from < 0) return;
  // The `}` of the class.
  const end = lastOf(all, to);
  if (all[end]?.text === "}" && all[end]?.column === 0) to = end;
  let begin = from;
  while (all[begin - 1]?.comment) begin--;
  const head = name ? `class ${name} {` : "export default class {";
  const alone = (p: Part, mark = 0): Source => new Source(file, `${head}\n${p.text}\n}`, p.first - 1, mark);
  for (const p of partsOf(all, lines, [begin, to], all[from]?.column ?? 0, (p) => alone(p).isOneMember())) {
    const own = alone(p, p.sure && p.last < limit ? 0 : broken);
    if (own.isOneMember()) { own.readMembers(); continue; }
    const word = /^\s*(?:(?:public|private|protected|static|override|readonly|abstract|async|get|set)\s+)*\*?\s*["']?([#\w$]+)/.exec(lines[p.word] ?? "")?.[1];
    if (word) out.push(["named", `${names.module(own.tree)}.${name ?? "default"}.${word}`, index.get(file), p.first + 1, p.last + 1, broken].join("\t"));
  }
}

/** The signatures of a function stand before its code, and are one with it. */
function joinSignatures(lines: readonly string[], all: readonly Sign[], before: number): void {
  const code = new Set(all.flatMap((s) => (s.comment ? [] : [s.first + 1])));
  // One with an error has no code if it has no `{`.
  const isOpen = (r: readonly string[]): boolean => r[0] === "named" && (bodyless.has([r[1], r[2], r[3]].join("\t")) ||
    (r[5] !== "" && !lines.slice(Number(r[3]) - 1, Number(r[4])).some((l) => l.includes("{"))));
  for (let i = out.length - 2; i >= before; i--) {
    const [a, b] = [(out[i] ?? "").split("\t"), (out[i + 1] ?? "").split("\t")];
    const last = Number(a[4]);
    if (!isOpen(a) || Number(b[3]) <= last) continue;
    let between = false;
    for (let l = last + 1; l < Number(b[3]); l++) between ||= code.has(l);
    if (a[1] === b[1] && b[0] === "named" && !between) {
      if (isOpen(b)) bodyless.add([a[1], a[2], a[3]].join("\t"));
      else bodyless.delete([a[1], a[2], a[3]].join("\t"));
      out.splice(i, 2, [a[0], a[1], a[2], a[3], b[4], a[5] || b[5]].join("\t"));
    } else if (!a[5] && b[5]) out[i] += b[5]; // its code can be in what has the error
  }
}

for (const file of files) {
  let text: string;
  try { text = fs.readFileSync(path.join(root, file), "utf8"); } catch { out.push(`unread\t\t${index.get(file)}\t0\t0\t`); continue; }
  const whole = new Source(file, text);
  if (!whole.errors.length) { whole.read(); continue; }
  byForm(file, text, Math.min(...whole.errors));
}
process.stdout.write([...out, ...inside].filter((l) => !word || !l.endsWith("\t") || l.startsWith("unread") || (l.split("\t")[1] ?? "").replace(/@\d+:\d+$/, "").endsWith(word)).map((l) => l + "\n").join(""));
