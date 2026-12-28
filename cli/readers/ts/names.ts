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

const atTop = (n: ts.Node): boolean => ts.isSourceFile(n.parent) || ts.isModuleBlock(n.parent);

/** `submit`, `#x`, `@@iterator`, or nothing for a name that is computed or that would look like two. */
export function memberName(n: ts.Node | undefined): string | undefined {
  if (!n) return undefined;
  if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) return n.text;
  if (ts.isStringLiteralLike(n)) return /^[^./\s]+$/.test(n.text) ? n.text : undefined;
  if (!ts.isComputedPropertyName(n)) return undefined;
  const e = n.expression;
  if (ts.isStringLiteralLike(e)) return memberName(e);
  return ts.isPropertyAccessExpression(e) && e.expression.getText() === "Symbol" ? "@@" + e.name.text : undefined;
}

/** The names that `const { a, b: [c] } = x` makes. */
const bound = (name: ts.BindingName): string[] =>
  ts.isIdentifier(name) ? [name.text] : name.elements.flatMap((e) => (ts.isOmittedExpression(e) ? [] : bound(e.name)));

export class Names {
  private readonly root: string;
  private readonly modules = new Map<string, string>();
  private readonly owners = new Map<ts.Node, readonly string[]>();
  private readonly versions = new Map<string, string | undefined>();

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
    return this.isMember(n) ? under(memberName(ts.isClassElement(n) || ts.isTypeElement(n) || ts.isObjectLiteralElement(n) ? n.name : undefined)) : around;
  }

  /** A method, or a property with a function in it, of a class, an interface or a constant that has a name itself. */
  private isMember(n: ts.Node): boolean {
    const p = n.parent;
    if (ts.isClassDeclaration(p)) {
      return atTop(p) && (ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyDeclaration(n) && holdsFunction(n.initializer)));
    }
    if (ts.isInterfaceDeclaration(p)) return ts.isTypeElement(n);
    if (ts.isTypeLiteralNode(p)) return ts.isTypeElement(n) && ts.isTypeAliasDeclaration(p.parent);
    if (!ts.isObjectLiteralExpression(p)) return false;
    if (!(ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyAssignment(n) && holdsFunction(n.initializer)))) return false;
    const v = whole(p).parent;
    return (ts.isVariableDeclaration(v) || ts.isExportAssignment(v)) && this.hasOwn(v);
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
