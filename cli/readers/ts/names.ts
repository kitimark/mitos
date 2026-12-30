// The name of each function and variable, and which one a piece of code belongs to.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";

export const posix = (p: string): string => p.split(path.sep).join("/");

export const isRecord = (x: unknown): x is Record<string, unknown> => typeof x === "object" && x !== null;

/** What a file of JSON says, or nothing if it is none. */
export function readJson(file: string): unknown {
  try {
    return JSON.parse(fs.readFileSync(file, "utf8"));
  } catch {
    return undefined;
  }
}

/** The texts that `{ name: "Get", localName: "get" }` has under these keys, or nothing if one of them is no plain text. */
export function textsIn(e: ts.Expression, keys: readonly string[]): Record<string, string> | undefined {
  if (!ts.isObjectLiteralExpression(e)) return undefined;
  const all: Record<string, string> = {};
  for (const m of e.properties) {
    const key = memberName(m.name);
    if (key === undefined) return undefined;
    if (!keys.includes(key)) continue;
    const value = ts.isPropertyAssignment(m) ? bare(m.initializer) : undefined;
    if (!value || !ts.isStringLiteralLike(value)) return undefined;
    all[key] = value.text;
  }
  return all;
}

type Wrapper = ts.ParenthesizedExpression | ts.AsExpression | ts.SatisfiesExpression | ts.NonNullExpression | ts.TypeAssertion;

/** What only the types see: `x as T`, `x!`, `x satisfies T`, `(x)`. */
const isWrapper = (n: ts.Node): n is Wrapper =>
  ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isSatisfiesExpression(n) || ts.isNonNullExpression(n) || ts.isTypeAssertionExpression(n);

export function bare(e: ts.Expression): ts.Expression {
  while (isWrapper(e)) e = e.expression;
  return e;
}

/** The expression with all that is only around it for the types. */
export function whole(n: ts.Node): ts.Node {
  while (isWrapper(n.parent)) n = n.parent;
  return n;
}

export type FunctionValue = ts.ArrowFunction | ts.FunctionExpression;
export const isFunctionValue = (n: ts.Node): n is FunctionValue => ts.isArrowFunction(n) || ts.isFunctionExpression(n);
export const holdsFunction = (e: ts.Expression | undefined): boolean => e !== undefined && isFunctionValue(bare(e));

/** A function or a class with its code. */
export type Body = FunctionValue | ts.FunctionDeclaration | ts.MethodDeclaration | ts.AccessorDeclaration | ts.ClassLikeDeclaration;
export const isBody = (n: ts.Node): n is Body =>
  isFunctionValue(n) || ts.isClassLike(n) || ((ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || ts.isAccessor(n)) && n.body !== undefined);

const atTop = (n: ts.Node): boolean => ts.isSourceFile(n.parent) || ts.isModuleBlock(n.parent);

/** `submit`, `#x`, `@@iterator`, or nothing for a name that is computed or that would look like two. */
export function memberName(n: ts.Node | undefined): string | undefined {
  if (!n) return undefined;
  if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) return n.text;
  if (ts.isStringLiteralLike(n)) return /^[^./\s]+$/.test(n.text) ? n.text : undefined;
  if (!ts.isComputedPropertyName(n)) return undefined;
  const e = n.expression;
  if (ts.isStringLiteralLike(e)) return memberName(e);
  if (ts.isIdentifier(e)) return `[${e.text}]`; // `[key]`, where `key` is a symbol or a constant text
  return ts.isPropertyAccessExpression(e) && e.expression.getText() === "Symbol" ? "@@" + e.name.text : undefined;
}

export type Assignment = ts.BinaryExpression;
export const isAssignment = (n: ts.Node): n is Assignment => ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken;
/** Also `x ??= f`, `x ||= f` and `x &&= f`. */
export const isStore = (n: ts.Node): n is Assignment => isAssignment(n) || (ts.isBinaryExpression(n) &&
  [ts.SyntaxKind.QuestionQuestionEqualsToken, ts.SyntaxKind.BarBarEqualsToken, ts.SyntaxKind.AmpersandAmpersandEqualsToken].includes(n.operatorToken.kind));

/** `["app", "use"]` for `app.use`, and nothing if a part has no plain name. */
function pathOf(e: ts.Expression): string[] | undefined {
  if (ts.isIdentifier(e)) return [e.text];
  const last = ts.isPropertyAccessExpression(e) ? memberName(e.name) : ts.isElementAccessExpression(e) ? memberName(e.argumentExpression) : undefined;
  const first = last !== undefined && (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) ? pathOf(e.expression) : undefined;
  return first && last !== undefined ? [...first, last] : undefined;
}

/** Whether an assignment stands at the top of a file, also inside of `var a = exports.a = …`. */
function runsAtTop(n: Assignment): boolean {
  let up = whole(n).parent;
  while (isAssignment(up)) up = whole(up).parent;
  return ts.isExpressionStatement(up) ? ts.isSourceFile(up.parent) : ts.isVariableDeclaration(up) && ts.isVariableStatement(up.parent.parent) && ts.isSourceFile(up.parent.parent.parent);
}

/** The path that an assignment gives a name to, below the file. `module.exports = …` is the file itself, and has none. */
function assignedPath(n: Assignment): string[] | undefined {
  const path = runsAtTop(n) ? pathOf(n.left) : undefined;
  if (!path) return undefined;
  const [root, second] = path;
  const own = root === "exports" ? path.slice(1) : root === "module" && second === "exports" ? path.slice(2) : path.length > 1 ? path : undefined;
  return own?.filter((x) => x !== "prototype");
}

/** `run` for `x.run = f`, whatever `x` is. */
export const storedName = (n: Assignment): string | undefined =>
  ts.isPropertyAccessExpression(n.left) ? memberName(n.left.name) : ts.isElementAccessExpression(n.left) ? memberName(n.left.argumentExpression) : undefined;

/** The names that `const { a, b: [c] } = x` makes. */
const bound = (name: ts.BindingName): string[] =>
  ts.isIdentifier(name) ? [name.text] : name.elements.flatMap((e) => (ts.isOmittedExpression(e) ? [] : bound(e.name)));

export class Names {
  private readonly root: string;
  private readonly modules = new Map<string, string>();
  private readonly owners = new Map<ts.Node, readonly string[]>();
  private readonly versions = new Map<string, string | undefined>();
  private readonly numbers = new Map<ts.SourceFile, Map<ts.Node, string>>();
  /** Whether a function can be in this field or property. Only the type checker knows. */
  holds: (member: ts.Node) => boolean = () => false;

  /** `clash` has the paths, without the ending, that several files have. */
  constructor(root: string, private readonly clash: ReadonlySet<string>) {
    this.root = root + "/";
  }

  /** The path of a file of the repository from its root, or nothing. */
  inside(file: string): string | undefined {
    return file.startsWith(this.root) && !file.includes("/node_modules/") ? file.slice(this.root.length) : undefined;
  }

  isInside(n: ts.Node): boolean { return this.inside(n.getSourceFile().fileName) !== undefined; }

  static stem(file: string): string { return file.replace(/\.d\.[cm]?ts$|\.[cm]?[jt]sx?$/, ""); }

  /** What stands in front of the names of a file: its path, or the package that it is from. */
  module(sf: ts.SourceFile): string {
    let m = this.modules.get(sf.fileName);
    if (m === undefined) this.modules.set(sf.fileName, (m = this.findModule(sf.fileName)));
    return m;
  }

  private findModule(file: string): string {
    const own = this.inside(file);
    if (own !== undefined) return this.clash.has(Names.stem(own)) ? own : Names.stem(own);
    if (/\/lib\.[\w.]*\.?d\.ts$/.test(file)) return "js";
    const [first = "", second = ""] = file.slice(file.lastIndexOf("/node_modules/") + 14).split("/");
    const pkg = first.startsWith("@") ? `${first}/${second}` : first;
    return pkg.startsWith("@types/") ? pkg.slice(7).replace("__", "/").replace(/^(\w[\w-]*\/)/, "@$1") : pkg;
  }

  /** The names that this code belongs to. It is one, but for `const { a, b } = f()`. */
  of(node: ts.Node): readonly string[] {
    let o = this.owners.get(node);
    if (!o) this.owners.set(node, (o = this.find(node)));
    return o;
  }

  /** The first of them, for code that has only one. */
  one(node: ts.Node): string { return this.of(node)[0] ?? this.module(node.getSourceFile()); }

  /** Whether this has a name of its own. If not, it shares that of the code around it. */
  hasOwn(node: ts.Node): boolean { return ts.isSourceFile(node) || this.of(node) !== this.of(node.parent); }

  private find(n: ts.Node): readonly string[] {
    if (ts.isSourceFile(n)) return [this.module(n)];
    // `@log get() {}` runs `log` for the class, and not when somebody calls `get`.
    if (ts.isDecorator(n) && !ts.isClassLike(n.parent)) {
      let c: ts.Node = n.parent;
      while (!ts.isClassLike(c) && !ts.isSourceFile(c)) c = c.parent;
      return this.of(c);
    }
    const around = this.of(n.parent);
    const under = (name: string | undefined): readonly string[] => (name === undefined ? around : around.map((p) => `${p}.${name}`));
    if (ts.isModuleDeclaration(n)) return ts.isIdentifier(n.name) && n.name.text !== "global" ? under(n.name.text) : around;
    if (ts.isExportAssignment(n)) return under("default");
    if ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n)) && atTop(n)) return under(n.name?.text ?? "default");
    if ((ts.isEnumDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n)) && atTop(n)) return under(n.name.text);
    if (ts.isVariableDeclaration(n) && ts.isVariableStatement(n.parent.parent) && atTop(n.parent.parent)) {
      const names = bound(n.name);
      return names.length ? names.flatMap(under) : around;
    }
    if (ts.isBindingElement(n) && ts.isIdentifier(n.name)) {
      let d: ts.Node = n;
      while (ts.isBindingElement(d) || ts.isObjectBindingPattern(d) || ts.isArrayBindingPattern(d)) d = d.parent;
      const { text } = n.name;
      if (ts.isVariableDeclaration(d) && this.hasOwn(d)) return this.of(d.parent).map((p) => `${p}.${text}`);
    }
    if (isAssignment(n)) return this.assigned(n) ?? around;
    const holder = ts.isObjectLiteralExpression(n.parent) ? whole(n.parent).parent : undefined;
    if (holder && isAssignment(holder) && this.isMember(n) && ts.isObjectLiteralElement(n)) {
      // `module.exports = { get() {} }` exports `get`, and `X.prototype = { get() {} }` makes `X.get`.
      const name = memberName(n.name);
      if (name !== undefined && assignedPath(holder)?.length === 0) return [`${this.module(n.getSourceFile())}.${name}`];
    }
    if (!this.isMember(n)) return around;
    const name = memberName(ts.isClassElement(n) || ts.isTypeElement(n) || ts.isObjectLiteralElement(n) || ts.isParameter(n) ? n.name : undefined);
    // Two types without a name in one function can have the same members.
    return ts.isTypeLiteralNode(n.parent) && !ts.isTypeAliasDeclaration(n.parent.parent) && name !== undefined ? under(`${name}@${this.place(n)}`) : under(name);
  }

  /** The name that `exports.get = …`, `X.prototype.get = …` or `module.exports = …` gives, at the top of a file. */
  private assigned(n: Assignment): readonly string[] | undefined {
    const path = assignedPath(n);
    if (!path) return undefined;
    if (path.length) return [[this.module(n.getSourceFile()), ...path].join(".")];
    const value = bare(n.right);
    const name = ts.isFunctionExpression(value) || ts.isClassExpression(value) ? value.name?.text : undefined;
    return [`${this.module(n.getSourceFile())}.${name ?? "default"}`];
  }

  /** Whether this value is what a named thing holds: a variable of a file, a property, or `exports.x`. */
  isHeld(value: ts.Node): boolean {
    const p = whole(value).parent;
    return this.hasOwn(p) && (ts.isVariableDeclaration(p) || ts.isPropertyDeclaration(p) || ts.isPropertyAssignment(p) || ts.isExportAssignment(p) || isAssignment(p));
  }

  /** Whether this function or class has a name of its own. */
  isNamed(b: Body): boolean { return isFunctionValue(b) || ts.isClassExpression(b) ? this.isHeld(b) : this.hasOwn(b); }

  /** The name of a value that has none, for where it is put: `Story.func1` for the first such function in `Story`, and
   * `Story.func@7:12` for what an expression at line 7 gives. */
  value(n: ts.Node): string {
    const sf = n.getSourceFile();
    if (!isBody(n)) return `${this.one(n)}.func@${this.place(n)}`;
    let names = this.numbers.get(sf);
    if (!names) this.numbers.set(sf, (names = this.number(sf)));
    return names.get(n) ?? this.one(n);
  }

  private number(sf: ts.SourceFile): Map<ts.Node, string> {
    const names = new Map<ts.Node, string>();
    const last = new Map<string, number>();
    const visit = (n: ts.Node): void => {
      if (isBody(n) && !this.isNamed(n)) {
        const around = this.one(n);
        let k = (last.get(around) ?? 0) + 1;
        while (sf.text.includes("func" + k)) k++; // the source can have this name itself
        last.set(around, k);
        names.set(n, `${around}.func${k}`);
      }
      ts.forEachChild(n, visit);
    };
    visit(sf);
    return names;
  }

  /** Where a node is: `7:12`. */
  place(n: ts.Node): string {
    const sf = n.getSourceFile();
    const { line, character } = sf.getLineAndCharacterOfPosition(n.getStart(sf));
    return `${line + 1}:${character + 1}`;
  }

  /** A method, or a field or a property that can hold a function, of a class, an interface, a type or a constant that has a name itself. */
  private isMember(n: ts.Node): boolean {
    const p = n.parent;
    const isNamedClass = (c: ts.ClassLikeDeclaration): boolean => (ts.isClassDeclaration(c) ? atTop(c) : this.isHeld(c));
    if (ts.isConstructorDeclaration(p)) return ts.isParameterPropertyDeclaration(n, p) && isNamedClass(p.parent) && this.holds(n);
    if (ts.isClassLike(p)) return isNamedClass(p) && (ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyDeclaration(n) && (holdsFunction(n.initializer) || this.holds(n))));
    if (ts.isInterfaceDeclaration(p)) return ts.isTypeElement(n);
    if (ts.isTypeLiteralNode(p)) return ts.isTypeElement(n) && (ts.isTypeAliasDeclaration(p.parent) || this.holds(n));
    if (!ts.isObjectLiteralExpression(p)) return false;
    const v = whole(p).parent;
    if (!((ts.isVariableDeclaration(v) || ts.isExportAssignment(v) || isAssignment(v)) && this.hasOwn(v))) return false;
    // The type is asked for last, since that takes the longest.
    return ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyAssignment(n) && holdsFunction(n.initializer)) || ((ts.isPropertyAssignment(n) || ts.isShorthandPropertyAssignment(n)) && this.holds(n));
  }

  /** The version of the package that a file outside of the repository is from. */
  version(file: string): string {
    for (let dir = path.dirname(file); ; dir = path.dirname(dir)) {
      const v = this.versionIn(dir);
      if (v !== undefined) return v;
      if (dir === path.dirname(dir)) return "";
    }
  }

  private versionIn(dir: string): string | undefined {
    if (!this.versions.has(dir)) {
      const j = readJson(dir + "/package.json");
      this.versions.set(dir, isRecord(j) && typeof j["version"] === "string" ? j["version"] : undefined);
    }
    return this.versions.get(dir);
  }
}
