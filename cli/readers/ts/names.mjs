// The name of each function and variable, and which one a piece of code belongs to.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";

export const posix = (p) => p.split(path.sep).join("/");

/** Without what only the types see: `x as T`, `x!`, `x satisfies T`, `(x)`. */
export function bare(e) {
  while (e && (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) || ts.isNonNullExpression(e) || ts.isTypeAssertionExpression(e))) e = e.expression;
  return e;
}

export const isFunction = (e) => !!(e = bare(e)) && (ts.isArrowFunction(e) || ts.isFunctionExpression(e));

const atTop = (n) => ts.isSourceFile(n.parent) || ts.isModuleBlock(n.parent);

/** `submit`, `#x`, `@@iterator`, or nothing for a name that is computed or that would look like two. */
export function memberName(n) {
  if (!n) return undefined;
  if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) return n.text;
  if (ts.isStringLiteralLike(n) && /^[^./\s]+$/.test(n.text)) return n.text;
  if (ts.isComputedPropertyName(n)) {
    const e = n.expression;
    if (ts.isStringLiteralLike(e)) return memberName(e);
    if (ts.isPropertyAccessExpression(e) && e.expression.getText() === "Symbol") return "@@" + e.name.text;
  }
  return undefined;
}

function bound(pattern) {
  return pattern.elements.flatMap((e) => (ts.isOmittedExpression(e) ? [] : ts.isIdentifier(e.name) ? [e.name.text] : bound(e.name)));
}

export class Names {
  /** `clash` has the paths, without the ending, that several files have. */
  constructor(root, clash) {
    this.root = root + "/";
    this.clash = clash;
    this.modules = new Map();
    this.owners = new Map();
    this.packages = new Map();
  }

  /** The path of a file of the repository from its root, or nothing. */
  inside(file) {
    return file.startsWith(this.root) && !file.includes("/node_modules/") ? file.slice(this.root.length) : undefined;
  }

  static stem(file) {
    return file.replace(/\.d\.[cm]?ts$|\.[cm]?[jt]sx?$/, "");
  }

  /** What stands in front of the names of a file: its path, or the package that it is from. */
  module(sf) {
    let m = this.modules.get(sf.fileName);
    if (m === undefined) {
      const own = this.inside(sf.fileName);
      const at = sf.fileName.lastIndexOf("/node_modules/");
      const parts = sf.fileName.slice(at + 14).split("/");
      const pkg = parts[0].startsWith("@") ? parts[0] + "/" + parts[1] : parts[0];
      m = own !== undefined ? (this.clash.has(Names.stem(own)) ? own : Names.stem(own))
        : /\/lib\.[\w.]*\.?d\.ts$/.test(sf.fileName) ? "js"
        : pkg.startsWith("@types/") ? pkg.slice(7).replace("__", "/").replace(/^(\w[\w-]*\/)/, "@$1") : pkg;
      this.modules.set(sf.fileName, m);
    }
    return m;
  }

  /** The names that this code belongs to. It is one, but for `const { a, b } = f()`. */
  of(node) {
    let o = this.owners.get(node);
    if (!o) this.owners.set(node, (o = this.find(node)));
    return o;
  }

  find(n) {
    if (ts.isSourceFile(n)) return [this.module(n)];
    const up = () => this.of(n.parent);
    const under = (name) => (name === undefined ? up() : up().map((p) => p + "." + name));
    if (ts.isModuleDeclaration(n)) return ts.isIdentifier(n.name) && n.name.text !== "global" ? under(n.name.text) : up();
    if (ts.isExportAssignment(n)) return under("default");
    if ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n)) && atTop(n)) return under(n.name ? n.name.text : "default");
    if ((ts.isEnumDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n)) && atTop(n)) return under(n.name.text);
    if (ts.isVariableDeclaration(n) && ts.isVariableStatement(n.parent.parent) && atTop(n.parent.parent)) {
      const names = ts.isIdentifier(n.name) ? [n.name.text] : bound(n.name);
      return names.length ? names.flatMap(under) : up();
    }
    if (ts.isBindingElement(n) && ts.isIdentifier(n.name)) {
      let d = n;
      while (ts.isBindingElement(d) || ts.isBindingPattern(d)) d = d.parent;
      if (ts.isVariableDeclaration(d) && this.of(d) !== this.of(d.parent)) return this.of(d.parent).map((p) => p + "." + n.name.text);
    }
    if (this.isMember(n)) return under(memberName(n.name));
    return up();
  }

  /** A method, or a property with a function in it, of a class, an interface or a constant that has a name itself. */
  isMember(n) {
    const p = n.parent;
    if (ts.isClassDeclaration(p)) {
      return atTop(p) && (ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyDeclaration(n) && isFunction(n.initializer)));
    }
    if (ts.isInterfaceDeclaration(p)) return ts.isTypeElement(n);
    if (ts.isTypeLiteralNode(p)) return ts.isTypeElement(n) && ts.isTypeAliasDeclaration(p.parent);
    if (!ts.isObjectLiteralExpression(p)) return false;
    if (!(ts.isMethodDeclaration(n) || ts.isAccessor(n) || (ts.isPropertyAssignment(n) && isFunction(n.initializer)))) return false;
    let v = p.parent;
    while (bare(v) !== v) v = v.parent;
    return (ts.isVariableDeclaration(v) || ts.isExportAssignment(v)) && this.of(v) !== this.of(v.parent) && bare(v.initializer ?? v.expression) === p;
  }

  /** The version and the folder of the package that a file outside of the repository is from. */
  version(file) {
    let dir = path.dirname(file);
    while (!fs.existsSync(dir + "/package.json") || !this.manifest(dir).version) {
      const next = path.dirname(dir);
      if (next === dir) return "";
      dir = next;
    }
    return this.manifest(dir).version;
  }

  manifest(dir) {
    if (!this.packages.has(dir)) {
      let j = {};
      try { j = JSON.parse(fs.readFileSync(dir + "/package.json", "utf8")); } catch { /* it has no version then */ }
      this.packages.set(dir, j);
    }
    return this.packages.get(dir);
  }
}
