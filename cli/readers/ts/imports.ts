// What the imports of a file do not find. It matters where the code uses it.
import { isBuiltin } from "node:module";
import path from "node:path";
import ts from "typescript";
import { memberName } from "./names.js";
import { isReadImport } from "./rpc.js";
import { isRequire, type Owner, type Program } from "./program.js";

const asset = /\.(css|scss|sass|less|svg|png|jpe?g|gif|webp|avif|ico|woff2?|ttf|json|html|md|txt|wasm|graphql|sql)(\?.*)?$/;
export const isAsset = (spec: string): boolean => asset.test(spec);
/** Whether a file that is not found can send something that no other hole shows. Data sends nothing, and a page is read as text. */
export const canSend = (spec: string): boolean => !isAsset(spec) && !/\.(json|ya?ml|toml|csv|txt|md|graphql|gql|vue|svelte|astro|mdx)(\?.*)?$/i.test(spec);

/** Clients of gRPC that are not read. A file that imports one can send and serve operations that nobody shows. */
const otherClients = new RegExp(
  "^(" + ["nice-grpc", "nice-grpc-web", "nice-grpc-common", "@grpc/grpc-js", "grpc", "grpc-web", "@improbable-eng/grpc-web",
    "@protobuf-ts/(runtime-rpc|\\w+-transport)", "twirp-ts", "@connectrpc/connect-query(-core)?"].join("|") + ")(/|$)");

/** What a name stands for whose import found nothing. */
export type Missing =
  /** Code of a package that has no types. */
  | { kind: "untyped"; name: string }
  /** Code of a package that is not installed. */
  | { kind: "of package"; package: string; why: string }
  /** It can be anything. The name is there if the import says it. */
  | { kind: "lost"; name: string | undefined; why: string };

export class Imports {
  private readonly missing = new Map<ts.Node, Missing>();
  private readonly cache: ts.ModuleResolutionCache;

  constructor(private readonly p: Program) {
    this.cache = ts.createModuleResolutionCache(p.repository.root, (x) => x, p.options);
  }

  /** What was missing, for the import that brings a name into its file, or for a `require`. */
  of(local: ts.Node | undefined): Missing | undefined {
    if (local && isRequire(local) && !this.missing.has(local)) {
      const [module] = local.arguments;
      if (!module || !ts.isStringLiteralLike(module) || this.p.checker.getSymbolAtLocation(module)) return undefined;
      this.missing.set(local, this.lost(local, module.text, this.resolve(local.getSourceFile(), module.text), undefined));
    }
    // The code of a value can be read before the file that it stands in.
    const s = local && !this.missing.has(local) ? ts.findAncestor(local, ts.isImportDeclaration) : undefined;
    if (s?.importClause && ts.isStringLiteral(s.moduleSpecifier) && !this.p.checker.getSymbolAtLocation(s.moduleSpecifier)) {
      const found = this.resolve(s.getSourceFile(), s.moduleSpecifier.text);
      if (found || !isAsset(s.moduleSpecifier.text)) this.lose(s, s.importClause, s.moduleSpecifier.text, found);
    }
    return local && this.missing.get(local);
  }

  /** Whether an import brings code of a package that has no types, or that is not here. */
  readonly isLibrary = (local: ts.Node | undefined): boolean => {
    const kind = this.of(local)?.kind;
    return kind === "untyped" || kind === "of package";
  };

  /** Whether this is the name for a picture, a style or other data that a tool brings in. No code is in it. */
  isData(local: ts.Node | undefined): boolean {
    const s = local && ts.findAncestor(local, ts.isImportDeclaration);
    return s !== undefined && ts.isStringLiteral(s.moduleSpecifier) && isAsset(s.moduleSpecifier.text) && !this.of(local);
  }

  resolve(sf: ts.SourceFile, spec: string): ts.ResolvedModuleFull | undefined {
    return ts.resolveModuleName(spec, sf.fileName, this.p.options, ts.sys, this.cache).resolvedModule;
  }

  private lost(node: ts.Node, spec: string, found: ts.ResolvedModuleFull | undefined, name: string | undefined): Missing {
    // Node brings its own modules, also where its types are not installed.
    if (isBuiltin(spec) || (found && this.p.names.inside(found.resolvedFileName) === undefined)) return { kind: "untyped", name: `${spec}.${name ?? "default"}` };
    const outside = this.outside(spec);
    const why = found ? `${this.p.at(node)} loads ${spec}, and TypeScript does not say what that gives` : this.notFound(node, spec);
    return outside === undefined ? { kind: "lost", name, why } : { kind: "of package", package: outside, why };
  }

  /** `require("x")`: the file runs, and what it exports is named by the name that it gets. */
  require(node: ts.CallExpression, module: ts.StringLiteralLike, from: Owner): void {
    const spec = module.text;
    const p = this.p;
    if (otherClients.test(spec)) for (const rel of ["sends", "serves"] as const) p.hole([p.names.one(node.getSourceFile()), ...from], rel, `${p.at(node)} uses ${spec}, and this client of gRPC is not read`);
    const to = p.checker.getSymbolAtLocation(module)?.declarations?.find(ts.isSourceFile);
    if (to && p.names.isInside(to)) p.link(from, "uses", p.names.one(to), node);
    if (isAsset(spec)) return;
    const missing = this.of(node);
    if (missing?.kind === "untyped") p.link(from, "uses", missing.name, node);
    else if (missing?.kind === "of package") p.unknown(from, { kind: "of package", name: missing.package }, missing.why);
    else if (missing) { p.unknown(from, { kind: "anything" }, missing.why, "module"); if (canSend(spec)) p.missingFile(from, missing.why); }
  }

  /** `names` are all names of the file. */
  read(sf: ts.SourceFile, names: Owner): void {
    for (const s of sf.statements) {
      if (!ts.isImportEqualsDeclaration(s) || s.isTypeOnly || !ts.isExternalModuleReference(s.moduleReference)) continue;
      const module = s.moduleReference.expression;
      if (ts.isStringLiteral(module) && !isAsset(module.text) && !this.p.checker.getSymbolAtLocation(module)) this.unread(sf, s, module.text, this.resolve(sf, module.text));
    }
    for (const s of sf.statements) if ((ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier && ts.isStringLiteral(s.moduleSpecifier)) this.statement(sf, s, s.moduleSpecifier, names);
  }

  private statement(sf: ts.SourceFile, s: ts.ImportDeclaration | ts.ExportDeclaration, specifier: ts.StringLiteral, names: Owner): void {
    const p = this.p;
    const spec = specifier.text;
    const found = this.resolve(sf, spec);
    if (this.isOtherClient(s, spec, found)) {
      const why = `${p.at(s)} uses ${spec}, and this client of gRPC is not read`;
      p.hole(names, "sends", why);
      p.hole(names, "serves", why);
    }
    const module = p.checker.getSymbolAtLocation(specifier);
    // To import a file runs the code at its top.
    const to = module?.declarations?.find(ts.isSourceFile);
    if (to && !onlyTypes(s) && p.names.isInside(to)) p.out.link("uses", p.names.one(sf), p.names.one(to), p.at(s));
    if (module || (isAsset(spec) && !found)) return;
    this.unread(sf, s, spec, found);
    if (ts.isExportDeclaration(s)) return;
    if (s.importClause) this.lose(s, s.importClause, spec, found);
    else if (!found) {
      const outside = this.outside(spec);
      if (outside === undefined && canSend(spec)) p.missingFile([p.names.one(sf)], this.notFound(s, spec));
      p.unknown([p.names.one(sf)], outside === undefined ? { kind: "anything" } : { kind: "of package", name: outside }, this.notFound(s, spec), outside === undefined ? "module" : "package");
    }
  }

  /** What a file does that nobody can read is not known, whatever the import takes of it: `import { run } from "./gen"; run()` can use each name. */
  private unread(sf: ts.SourceFile, node: ts.Node, spec: string, found: ts.ResolvedModuleFull | undefined): void {
    if (((ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) && onlyTypes(node)) || this.lost(node, spec, found, undefined).kind !== "lost") return;
    this.p.unknown([this.p.names.one(sf)], { kind: "anything" }, `${this.p.at(node)} loads ${spec}, and ${found ? "it is not read" : "it is not there"}, so nobody knows what its code uses`, "module", true);
  }

  private isOtherClient(s: ts.ImportDeclaration | ts.ExportDeclaration, spec: string, found: ts.ResolvedModuleFull | undefined): boolean {
    if (spec.startsWith("@protobuf-ts/") && found && isReadImport(s)) return false;
    if (otherClients.test(spec)) return true;
    return /^@connectrpc\/connect($|\/)/.test(spec) && found !== undefined && /^[01]\./.test(this.p.names.version(found.resolvedFileName));
  }

  private lose(s: ts.ImportDeclaration, c: ts.ImportClause, spec: string, found: ts.ResolvedModuleFull | undefined): void {
    const missing = (name: string | undefined): Missing => this.lost(s, spec, found, name);
    if (c.name) this.missing.set(c, missing(undefined));
    const b = c.namedBindings;
    if (b && ts.isNamespaceImport(b)) this.missing.set(b, missing(undefined));
    if (b && ts.isNamedImports(b)) for (const e of b.elements) this.missing.set(e, missing(memberName(e.propertyName ?? e.name)));
  }

  /** Whether a file of the repository should be there. */
  isOwn(spec: string): boolean { return canSend(spec) && !isBuiltin(spec) && this.outside(spec) === undefined; }

  /** The package that an import names, if a package.json asks for it, and the repository has none of that name and no path of its own for it. */
  private outside(spec: string): string | undefined {
    if (/^[./#~]/.test(spec) || this.p.options.baseUrl) return undefined;
    const own = Object.keys(this.p.options.paths ?? {}).some((x) => (x.includes("*") ? spec.startsWith(x.slice(0, x.indexOf("*"))) : spec === x));
    const name = spec.split("/").slice(0, spec.startsWith("@") ? 2 : 1).join("/");
    // `@/users` is a path that some tool knows, and no package.
    return own || this.p.repository.packages.has(name) || !this.p.repository.wanted.has(name) ? undefined : name;
  }

  notFound(node: ts.Node, spec: string): string {
    const why = `${this.p.at(node)} imports ${spec}, which is not found`;
    if (/^[./]/.test(spec)) return why;
    for (let d = path.dirname(node.getSourceFile().fileName); ; d = path.dirname(d)) {
      if (ts.sys.directoryExists(d + "/node_modules")) return why;
      if (d === path.dirname(d)) return why + ". There is no node_modules, so install the packages first";
    }
  }
}

/** An import of types is gone when the code runs. */
function onlyTypes(s: ts.ImportDeclaration | ts.ExportDeclaration): boolean {
  if (ts.isExportDeclaration(s)) {
    const names = s.exportClause && ts.isNamedExports(s.exportClause) ? s.exportClause.elements : [];
    return s.isTypeOnly || (names.length > 0 && names.every((e) => e.isTypeOnly));
  }
  const c = s.importClause;
  if (!c) return false;
  const names = c.namedBindings && ts.isNamedImports(c.namedBindings) ? c.namedBindings.elements : [];
  return c.isTypeOnly || (names.length > 0 && !c.name && names.every((e) => e.isTypeOnly));
}
