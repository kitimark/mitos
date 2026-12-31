// Every place that has the text of a name and does not say what it means.
//
// `code.ts` follows what the checker resolves. Here nothing is followed: each name that is written as a member, in a pattern or in a text is looked at once more,
// whatever the form of the code around it. If the checker does not say what it is, it can be anything with that name.
import ts from "typescript";
import { bare, isAssignment } from "./names.js";
import type { Owner, Program } from "./program.js";

/** Whether `e` is what an assignment or a loop gives values to: `({ a: [e] } = x)`. */
function isTarget(e: ts.Node): boolean {
  const p = e.parent;
  if (isAssignment(p)) return p.left === e || (p.right !== e && isTarget(p));
  if (ts.isForOfStatement(p) || ts.isForInStatement(p)) return p.initializer === e;
  if (ts.isPropertyAssignment(p)) return p.initializer === e && isTarget(p.parent);
  return (ts.isParenthesizedExpression(p) || ts.isArrayLiteralExpression(p) || ts.isSpreadElement(p) || ts.isSpreadAssignment(p)) && isTarget(p);
}

export class Written {
  constructor(
    private readonly p: Program,
    /** Whether a value is code of a package that has no types. */
    private readonly isLibrary: (e: ts.Expression) => boolean,
    /** What a module exports by this name, if the value is a whole module that the checker does not see. */
    private readonly exported: (e: ts.Expression, name: string) => ts.Symbol | undefined,
  ) {}

  read(node: ts.Node): void {
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node)) return;
    if (ts.isPropertyAccessExpression(node)) {
      this.name(node.name, node.name.text, this.symbol(node.name) ?? this.exported(node.expression, node.name.text), node.expression);
    } else if (ts.isElementAccessExpression(node) && ts.isStringLiteralLike(bare(node.argumentExpression))) {
      const key = bare(node.argumentExpression) as ts.StringLiteralLike;
      const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(node.expression));
      this.name(key, key.text, this.p.isAny(t) ? this.exported(node.expression, key.text) : this.p.checker.getPropertyOfType(t, key.text), node.expression);
      return this.read(node.expression);
    } else if (ts.isObjectBindingPattern(node)) this.pattern(node);
    else if (ts.isObjectLiteralExpression(node) && isTarget(node)) {
      for (const m of node.properties) {
        const id = m.name;
        if (!id || !(ts.isIdentifier(id) || ts.isStringLiteralLike(id))) continue;
        const s = ts.isIdentifier(id) ? this.p.checker.getPropertySymbolOfDestructuringAssignment(id) : undefined;
        this.name(id, id.text, s);
        for (const d of this.p.code(s && this.p.behind(s))) if (this.p.names.isInside(d)) this.p.use(this.p.names.of(id), d, id);
      }
    } else if (ts.isObjectLiteralExpression(node)) this.fills(node);
    else if (ts.isJsxAttribute(node) && ts.isIdentifier(node.name)) this.name(node.name, node.name.text, this.symbol(node.name));
    else if (ts.isStringLiteralLike(node)) this.text(node);
    ts.forEachChild(node, (c) => this.read(c));
  }

  private symbol(id: ts.Node): ts.Symbol | undefined { return this.p.checker.getSymbolAtLocation(id); }

  private pattern(node: ts.ObjectBindingPattern): void {
    const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(node));
    const value = ts.isVariableDeclaration(node.parent) ? node.parent.initializer : undefined;
    for (const e of node.elements) {
      const key = e.propertyName ?? e.name;
      if (e.dotDotDotToken || !(ts.isIdentifier(key) || ts.isStringLiteralLike(key))) continue;
      this.name(key, key.text, this.p.isAny(t) ? value && this.exported(value, key.text) : this.p.checker.getPropertyOfType(t, key.text), value);
    }
  }

  /** `{ get: f }` where an `Api` is asked for gives it a `get`. That is no use that runs, but who changes `Api.get` has to look at it. */
  private fills(node: ts.ObjectLiteralExpression): void {
    const t = this.p.checker.getContextualType(node);
    for (const m of t && !this.p.isAny(t) ? node.properties : []) {
      const id = m.name;
      if (!id || !(ts.isIdentifier(id) || ts.isStringLiteralLike(id))) continue;
      // What an `async` function returns can be a promise too.
      const parts = t!.isUnion() ? t!.types : [t!];
      const to = [...new Set(parts.flatMap((x) => this.p.checker.getPropertyOfType(x, id.text)?.declarations ?? []))].filter((d) => d !== m && this.p.names.isInside(d) && this.p.names.hasOwn(d));
      if (to.length) this.p.unknown(this.p.names.of(node), { kind: "one of", names: to.flatMap((d) => [...this.p.names.of(d)]), of: this.p.at(to[0]!) }, `${this.p.at(m)} gives a ${id.text} to what asks for one`, "given", true);
    }
  }

  /** `of` is what it is a member of. */
  private name(node: ts.Node, word: string, s: ts.Symbol | undefined, of?: ts.Expression): void {
    if (s?.declarations?.length || (of && this.p.isAny(this.p.checker.getTypeAtLocation(of)) && this.isLibrary(of))) return;
    this.say(node, word, `takes ${word}, and its type does not say of what`);
  }

  /** `call(o, "get")`. The path of a module and the name of a member that is declared here are no such text. */
  private text(node: ts.StringLiteralLike): void {
    const { parent } = node;
    if (ts.isImportDeclaration(parent) || ts.isExportDeclaration(parent) || ts.isExternalModuleReference(parent) || ts.isExpressionStatement(parent) || ts.isModuleDeclaration(parent)) return;
    if ("name" in parent && parent.name === node) return;
    if (ts.isCallExpression(parent) && (parent.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(parent.expression) && parent.expression.text === "require"))) return;
    this.say(node, node.text, `has ${JSON.stringify(node.text)} as a text`);
  }

  private say(node: ts.Node, word: string, what: string): void {
    const from: Owner = this.p.names.of(node);
    const at = this.p.at(node);
    if (!this.p.hasSaid(at, word)) this.p.unknown(from, { kind: "named", words: [word], how: "takes" }, `${at} ${what}`, "written", true);
  }
}
