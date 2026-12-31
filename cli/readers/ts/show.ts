// Prints where each declaration of some files of TypeScript or JavaScript is, for `mitos show`. It only parses, so the code need not compile.
//
//     node js/main.js <root of the repository> [<word>] < the files, one a line
//
// It is built alone with `names.ts`, as a `main.ts`. With a word it leaves out each name that does not end with it. `../README.md` says what the lines are.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { Names, bare, isAssignment } from "./names.js";

type Kind = "named" | "part" | "unnamed";

const root = process.argv[2] ?? ".";
const word = process.argv[3] ?? "";
const files = fs.readFileSync(0, "utf8").split("\n").filter((f) => f !== "");
const out: string[] = [];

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
    out.push([kind, name.replace(/\s+/g, " "), this.file, first + this.shift, last + this.shift, this.broken || ""].join("\t"));
  }

  private node(kind: Kind, all: readonly string[], n: ts.Node, last: ts.Node = n): void {
    for (const name of all) this.put(kind, name, this.from(n), this.line(last.getEnd()));
  }

  read(): void { this.statements(this.sf.statements); }

  private statements(all: readonly ts.Statement[]): void {
    for (let i = 0; i < all.length; i++) {
      const s = all[i];
      if (!s) continue;
      if (ts.isFunctionDeclaration(s)) {
        // The signatures of a function that has several stand before its code, and are one with it.
        let last = s;
        for (let next = all[i + 1]; !last.body && next && ts.isFunctionDeclaration(next) && next.name?.text === s.name?.text; next = all[++i + 1]) last = next;
        this.node("named", names.of(s), s, last);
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
    }
  }

  private fields(all: readonly ts.TypeElement[]): void {
    for (const m of all) if (names.hasOwn(m)) this.node("part", names.of(m), m);
  }
}

/** How many lines of comment end right before this line. */
function above(lines: readonly string[], i: number, from: number): number {
  let k = i;
  for (;;) {
    const l = (lines[k - 1] ?? "").trim();
    if (k <= from) return i - k;
    if (l.startsWith("//")) k--;
    else if (l.endsWith("*/")) {
      let j = k - 1;
      while (j > from && !(lines[j] ?? "").trim().startsWith("/*")) j--;
      if (!(lines[j] ?? "").trim().startsWith("/*")) return i - k;
      k = j;
    } else return i - k;
  }
}

/** The parts of these lines that start where `begins` says, each with the comments above it: the first line, the one with its first word, and the end. A
 * decorator belongs to what comes after it. */
function* partsOf(lines: readonly string[], from: number, to: number, begins: (l: string) => boolean): Generator<[number, number, number]> {
  const at: number[] = [];
  let decorates = false;
  for (let i = from; i < to; i++) {
    const l = lines[i] ?? "";
    if (!begins(l)) continue;
    if (!decorates) at.push(i);
    decorates = l.trim().startsWith("@");
  }
  for (const [k, i] of at.entries()) {
    let [first, end] = [i, at[k + 1] ?? to];
    while (end > i + 1 && ((lines[end - 1] ?? "").trim() === "" || above(lines, end, from))) end = Math.max(i + 1, end - Math.max(1, above(lines, end, from)));
    first -= above(lines, first, from);
    yield [first, i, end];
  }
}

/** Reads a file with an error: each statement alone, from its first word at the margin up to the next one. So the error stays in the statement that has it.
 * The parser cannot say that for a whole file: without a `}` it takes all that follows for code of one function. */
function byForm(file: string, text: string, broken: number): void {
  const lines = text.split("\n");
  const before = out.length;
  // A line in backquotes starts nothing, if the file has as many as it needs. If not, each part can be in some.
  const paired = text.split("`").length % 2 === 1;
  let quotes = 0;
  const outside = lines.map((l) => {
    const inside = paired && quotes % 2 === 1;
    quotes += l.split("`").length - 1;
    return inside ? "`" : l;
  });
  const module = names.module(ts.createSourceFile(path.posix.join(root, file), "", ts.ScriptTarget.Latest));
  const word = /^(?:(?:export|default|declare|abstract|async)\s+)*(?:function\s*\*?|class|const|let|var|type|interface|enum|namespace|module)\s+([\w$]+)/;
  for (const [first, i, end] of partsOf(outside, 0, lines.length, (l) => /^[A-Za-z_$@]/.test(l) && !/^(?:else|catch|finally|from|extends|implements)\b/.test(l))) {
    const part = new Source(file, lines.slice(first, end).join("\n"), first, paired ? 0 : broken);
    if (!part.errors.length) { part.read(); continue; }
    const at = lines.findIndex((l, k) => k >= i && k < end && !l.startsWith("@"));
    const line = (lines[at] ?? "").trim();
    const name = word.exec(line)?.[1];
    out.push([name ? "named" : "unnamed", name ? `${module}.${name}` : line.slice(0, 80), file, first + 1, end, broken].join("\t"));
    if (name && /\bclass\s/.test(line)) methods(file, `${module}.${name}`, lines, at, end, broken);
  }
  joinSignatures(lines, before);
}

/** The signatures of a function stand before its code, and are one with it. */
function joinSignatures(lines: readonly string[], before: number): void {
  const signature = /^\s*(?:(?:export|default|declare|public|private|protected|static|override|abstract|async)\s+)*(?:function\b|[\w$#]+\s*[<(])/;
  for (let i = out.length - 1; i > before; i--) {
    const [a, b] = [(out[i - 1] ?? "").split("\t"), (out[i] ?? "").split("\t")];
    const own = lines.slice(Number(a[3]) - 1, Number(a[4]));
    if (a[1] !== b[1] || a[0] !== "named" || Number(b[3]) <= Number(a[4]) || !(own.at(-1) ?? "").trimEnd().endsWith(";") || !signature.test(own.find((l) => !/^\s*(?:\/\/|\/\*|\*|$)/.test(l)) ?? "")) continue;
    if (lines.slice(Number(a[4]), Number(b[3]) - 1).some((l) => l.trim() !== "")) continue;
    out.splice(i - 1, 2, [a[0], a[1], a[2], a[3], b[4], a[5] || b[5]].join("\t"));
  }
}

/** The same for the methods of a class with an error. They all begin as far from the margin as the first one. */
function methods(file: string, owner: string, lines: readonly string[], from: number, to: number, broken: number): void {
  const margin = /^\s+/.exec(lines.slice(from + 1, to).find((l) => l.trim() !== "") ?? "")?.[0];
  if (margin === undefined) return;
  const own = (l: string): string => l.startsWith(margin) ? l.slice(margin.length) : "";
  const head = /^(?:(?:public|private|protected|static|override|readonly|abstract|async|get|set)\s+)*\*?\s*([#\w$]+)/;
  for (const [first, i, end] of partsOf(lines, from + 1, to, (l) => /^[A-Za-z_$@#*[]/.test(own(l)))) {
    const name = head.exec(own(lines.slice(i, end).find((l) => !own(l).startsWith("@")) ?? ""))?.[1];
    if (name === undefined) continue;
    // The `}` of the class stands behind its last method.
    const last = end === to && end > i + 1 && /^\}/.test(lines[end - 1] ?? "") ? end - 1 : end;
    const alone = ts.createSourceFile("a.ts", `class A {\n${lines.slice(first, last).join("\n")}\n}`, ts.ScriptTarget.Latest) as unknown as { parseDiagnostics?: readonly unknown[]; statements: { length: number } };
    const clean = !alone.parseDiagnostics?.length && alone.statements.length === 1;
    out.push(["named", `${owner}.${name}`, file, first + 1, last, clean ? "" : broken].join("\t"));
  }
}

for (const file of files) {
  let text: string;
  try { text = fs.readFileSync(path.join(root, file), "utf8"); } catch { out.push(`unread\t\t${file}\t0\t0\t`); continue; }
  const whole = new Source(file, text);
  if (!whole.errors.length) { whole.read(); continue; }
  byForm(file, text, Math.min(...whole.errors));
}
process.stdout.write(out.filter((l) => !word || !l.endsWith("\t") || l.startsWith("unread") || (l.split("\t")[1] ?? "").endsWith(word)).map((l) => l + "\n").join(""));
