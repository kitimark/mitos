// What each step of the reader asks the type checker, and the lines that it prints about a piece of code.
import path from "node:path";
import ts from "typescript";
import type { End, Relation, Unknown } from "./lines.js";
import { bare, isFunctionValue, whole, type Names } from "./names.js";
import type { Out } from "./out.js";

/** The repository, as far as each program needs it. */
export interface Repository {
  root: string;
  /** The files that Git does not ignore. */
  files: ReadonlySet<string>;
  /** The names of the packages that are in it. */
  packages: ReadonlySet<string>;
}

/** A file that was built. Its code is in another file. */
export interface Built { name: string; last: string; dir: string; at: string }

/** Behind each import. */
export interface Meaning {
  /** What the name stands for, if something declares it. */
  symbol: ts.Symbol | undefined;
  /** What declares the name in this file, such as an import. */
  local: ts.Declaration | undefined;
  /** Whether the checker knows the name at all. */
  known: boolean;
}

/** The names that a piece of code belongs to. */
export type Owner = readonly string[];

export class Program {
  readonly checker: ts.TypeChecker;
  readonly options: ts.CompilerOptions;
  /** Members outside of the repository that the code uses. */
  readonly dynamic = new Set<ts.Declaration>();
  /** The types of the clients of Connect that the code makes. */
  readonly clients = new Set<ts.Type>();
  readonly built = new Map<string, Built>();

  constructor(readonly out: Out, readonly names: Names, readonly program: ts.Program, readonly repository: Repository) {
    this.checker = program.getTypeChecker();
    this.options = program.getCompilerOptions();
  }

  // ### Lines

  at(node: ts.Node): string {
    const sf = node.getSourceFile();
    const file = this.names.inside(sf.fileName) ?? sf.fileName.replace(/^.*\/node_modules\//, "");
    return `${file}:${sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1}`;
  }

  link(from: Owner, rel: Relation, to: string, node: ts.Node): void {
    for (const f of from) if (f !== to) this.out.link(rel, f, to, this.at(node));
  }

  hole(from: Owner, rel: Relation, why: string, end?: End): void {
    for (const f of from) this.out.hole(rel, f, why, end);
  }

  unknown(from: Owner, what: Unknown, why: string): void {
    for (const f of from) this.out.unknown(f, what, why);
  }

  // ### Types

  isAny(t: ts.Type): boolean { return (t.flags & ts.TypeFlags.Any) !== 0; }

  callable(t: ts.Type): boolean {
    // The parts are not asked for their own type without null: for a type parameter that is an intersection with itself.
    const calls = (x: ts.Type): boolean =>
      x.isUnionOrIntersection() ? x.types.some(calls) : x.getCallSignatures().length + x.getConstructSignatures().length > 0;
    return calls(this.checker.getNonNullableType(t)) || calls(this.checker.getApparentType(t));
  }

  /** Whether the value of this expression can be called. */
  isCallable(e: ts.Node): boolean { return this.callable(this.checker.getTypeAtLocation(e)); }

  // ### Names in expressions

  /** Whether this expression is called where it stands. */
  isCalled(node: ts.Node): boolean {
    const n = whole(node);
    const p = n.parent;
    return ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression === n) || (ts.isTaggedTemplateExpression(p) && p.tag === n);
  }

  behind(s: ts.Symbol): ts.Symbol { return s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s; }

  meaning(id: ts.Node): Meaning {
    const here = ts.isShorthandPropertyAssignment(id.parent)
      ? this.checker.getShorthandAssignmentValueSymbol(id.parent)
      : this.checker.getSymbolAtLocation(id);
    const symbol = here && this.behind(here);
    return { symbol: symbol?.declarations?.length ? symbol : undefined, local: here?.declarations?.[0], known: symbol !== undefined };
  }

  /** What `f` or `x.f` stands for. Other expressions name nothing by themselves. */
  named(e: ts.Expression): ts.Symbol | undefined {
    if (ts.isIdentifier(e)) return this.meaning(e).symbol;
    return ts.isPropertyAccessExpression(e) ? this.meaning(e.name).symbol : undefined;
  }

  /** Whether running this declaration runs code: a function, a class, a variable of a module, or a member that holds a function. */
  isCode(d: ts.Node, s: ts.Symbol | undefined): boolean {
    if (ts.isFunctionDeclaration(d) || ts.isClassLike(d) || ts.isMethodDeclaration(d) || ts.isMethodSignature(d)) return true;
    if (ts.isAccessor(d) || ts.isEnumDeclaration(d) || ts.isExportAssignment(d)) return true;
    if (ts.isVariableDeclaration(d) || ts.isBindingElement(d)) return this.names.hasOwn(d);
    const holds = ts.isParameter(d)
      ? ts.isParameterPropertyDeclaration(d, d.parent)
      : ts.isPropertyDeclaration(d) || ts.isPropertySignature(d) || ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d);
    return holds && s !== undefined && this.callable(this.checker.getTypeOfSymbol(s));
  }

  /** The declarations of a symbol that are code. */
  code(s: ts.Symbol | undefined): ts.Declaration[] { return (s?.declarations ?? []).filter((d) => this.isCode(d, s)); }

  /** The functions that an expression can be. If that is not plain, all that is named around it can be meant. */
  functions(value: ts.Expression, from: Owner): Owner {
    const e = bare(value);
    if (isFunctionValue(e)) return this.names.of(e);
    const at = this.code(this.named(e));
    return at.length ? at.flatMap((d) => this.names.of(d)) : from;
  }

  /** The function that a name stands for, and not one inside of it. */
  isNamedFunction(f: ts.Node): boolean {
    if (ts.isConstructorDeclaration(f)) return this.names.hasOwn(f.parent);
    if (ts.isMethodDeclaration(f) || ts.isAccessor(f) || ts.isFunctionDeclaration(f)) return this.names.hasOwn(f);
    const p = whole(f).parent;
    return isFunctionValue(f) && this.names.hasOwn(p) &&
      (ts.isVariableDeclaration(p) || ts.isPropertyDeclaration(p) || ts.isPropertyAssignment(p) || ts.isExportAssignment(p));
  }

  // ### Files

  /** A file of the repository that Git ignores was built. Its code is in another file, unless a generator made it. */
  noteBuilt(name: string, d: ts.Declaration, last: string): void {
    const sf = d.getSourceFile();
    const file = this.names.inside(sf.fileName);
    if (file === undefined || this.repository.files.has(file) || this.built.has(name) || /^\s*\/\/ @generated/.test(sf.text)) return;
    let dir = path.dirname(sf.fileName);
    while (dir.length > this.repository.root.length + 1 && !ts.sys.fileExists(dir + "/package.json")) dir = path.dirname(dir);
    this.built.set(name, { name, last, dir: this.names.inside(dir + "/") ?? "", at: this.at(d) });
  }
}

