// Which files are read together, and with which settings.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { Names, isRecord, posix, readJson } from "./names.js";

/** A tsconfig.json, or the files that none of them has. */
export interface Project {
  unit: string;
  /** The folder from the root. */
  folder: string;
  /** The path of the tsconfig.json, if it has one. */
  config: string | undefined;
  files: string[];
  options: ts.CompilerOptions;
  /** Why its settings are not understood. */
  error: string | undefined;
}

const isVendored = (f: string): boolean => /(^|\/)(node_modules|testdata)\//.test(f);
export const isOurs = (f: string): boolean => !isVendored(f);

/** A file that a tool wrote, such as a bundle or a minified library. It is no source, and its text says enough. */
export const isBundle = (file: string, text: string): boolean => /\.min\.[cm]?js$/.test(file) || (text.length > 20_000 && text.length / text.split("\n").length > 200);

/** Settings with which the program only reads. */
const reading = (o: ts.CompilerOptions): ts.CompilerOptions => {
  const { tsBuildInfoFile: _, ...rest } = o;
  return { ...rest, noEmit: true, incremental: false, composite: false, skipLibCheck: true, ignoreDeprecations: "6.0", types: o.types ?? ["*"], plugins: [] };
};

/** Each tsconfig.json with those that it refers to, and then the TypeScript and the JavaScript that is in none of them. */
export function projectsOf(root: string, files: readonly string[]): Project[] {
  const all = new Map<string, Project>();
  const add = (at: string): void => {
    let file = posix(path.resolve(at));
    if (ts.sys.directoryExists(file)) file += "/tsconfig.json";
    if (all.has(file) || !fs.existsSync(file)) return;
    const errors: ts.Diagnostic[] = [];
    const c = ts.getParsedCommandLineOfConfigFile(file, {}, { ...ts.sys, onUnRecoverableConfigFileDiagnostic: (d) => errors.push(d) });
    // Without files of its own it only points at others.
    const [bad] = [...errors, ...(c?.errors ?? [])].filter((d) => d.code !== 18003 && d.code !== 18002);
    const from = posix(path.relative(root, file));
    const folder = path.dirname(from);
    all.set(file, {
      unit: `TypeScript project ${path.basename(from) === "tsconfig.json" ? folder : from}`,
      folder, config: file, files: c?.fileNames ?? [], options: reading(c?.options ?? {}),
      error: bad && `${from} is not understood: ${ts.flattenDiagnosticMessageText(bad.messageText, " ")}`,
    });
    for (const r of c?.projectReferences ?? []) add(r.path);
  };
  for (const f of files) if (path.basename(f) === "tsconfig.json" && isOurs(f)) add(`${root}/${f}`);

  const known = new Set([...all.values()].flatMap((p) => p.files));
  const left = files.filter((f) => /\.[cm]?[jt]sx?$/.test(f) && isOurs(f)).map((f) => `${root}/${f}`).filter((f) => !known.has(f) && fs.existsSync(f));
  const isJs = (f: string): boolean => /\.[cm]?jsx?$/.test(f);
  // A translation of Qt has this ending too, and is XML.
  const isXml = (f: string): boolean => /\.ts$/.test(f) && /^\uFEFF?\s*<(\?xml|!DOCTYPE)/.test(fs.readFileSync(f, "utf8"));
  const rest = left.filter((f) => !isXml(f) && (!isJs(f) || !isBundle(f, fs.readFileSync(f, "utf8"))));
  const unit = rest.every(isJs) ? "JavaScript" : rest.some(isJs) ? "TypeScript and JavaScript without a tsconfig.json" : "TypeScript without a tsconfig.json";
  const plain: ts.CompilerOptions = {
    target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, jsx: ts.JsxEmit.Preserve,
    allowJs: true, checkJs: false, maxNodeModuleJsDepth: 0,
  };
  return [...all.values(), ...(rest.length ? [{ unit, folder: ".", config: undefined, files: rest, options: reading(plain), error: undefined }] : [])];
}

/** The packages of the repository, by their name. */
export class Workspace {
  private readonly packages = new Map<string, { dir: string; exports: unknown }>();
  /** What some package.json asks for. */
  readonly wanted = new Set<string>();
  private readonly files: ReadonlySet<string>;

  constructor(private readonly root: string, files: readonly string[]) {
    this.files = new Set(files);
    for (const f of files) {
      const j = path.basename(f) === "package.json" ? readJson(`${root}/${f}`) : undefined;
      for (const k of ["dependencies", "devDependencies", "peerDependencies", "optionalDependencies"]) if (isRecord(j) && isRecord(j[k])) for (const n of Object.keys(j[k])) this.wanted.add(n);
      if (!isRecord(j) || typeof j["name"] !== "string" || !j["name"]) continue;
      this.packages.set(j["name"], { dir: path.posix.dirname(f), exports: j["exports"] ?? { ".": [j["types"] ?? j["typings"], j["main"]] } });
    }
  }

  get names(): ReadonlySet<string> { return new Set(this.packages.keys()); }

  /** The source of `@shop/client/v2`, a package that is built into a folder that Git ignores: for `./dist/v2.d.ts` it is
   * `src/v2.ts`. So the package needs no build, and its names are those of the source. */
  source(spec: string): ts.ResolvedModuleFull | undefined {
    const parts = spec.split("/");
    const p = this.packages.get(parts.splice(0, spec.startsWith("@") ? 2 : 1).join("/"));
    if (!p) return undefined;
    for (const built of leaves(exported(p.exports, [".", ...parts].join("/")))) {
      const inside = /^(?:\.\/)?[^/]+\/(.+)$/.exec(built)?.[1];
      if (inside === undefined) continue;
      for (const extension of [ts.Extension.Ts, ts.Extension.Tsx, ts.Extension.Mts]) {
        const file = path.posix.join(p.dir, "src", Names.stem(inside) + extension);
        if (this.files.has(file)) return { resolvedFileName: `${this.root}/${file}`, extension, isExternalLibraryImport: false };
      }
    }
    return undefined;
  }

  /** The program of a project, which finds these packages by their source. */
  program(p: Project): ts.Program {
    const host = ts.createCompilerHost(p.options);
    const cache = ts.createModuleResolutionCache(this.root, (x) => x, p.options);
    host.resolveModuleNameLiterals = (specs, file, redirect, options, sf) => specs.map((l) => {
      const found = ts.resolveModuleName(l.text, file, options, host, cache, redirect, ts.getModeForUsageLocation(sf, l, options));
      const to = found.resolvedModule?.resolvedFileName;
      const built = to?.startsWith(this.root + "/") && !to.includes("/node_modules/") && !this.files.has(to.slice(this.root.length + 1));
      return /^[./]/.test(l.text) || (to !== undefined && !built) ? found : { resolvedModule: this.source(l.text) ?? found.resolvedModule };
    });
    return ts.createProgram({ rootNames: p.files, options: p.options, host });
  }
}

/** What `exports` of a package.json gives for `./v2`. */
function exported(exports: unknown, key: string): unknown {
  if (isRecord(exports) && Object.keys(exports).some((k) => k.startsWith("."))) return exports[key];
  return key === "." ? exports : undefined;
}

/** Each path in it, whatever the condition is. */
const leaves = (e: unknown): string[] => (typeof e === "string" ? [e] : isRecord(e) ? Object.values(e).flatMap(leaves) : []);
