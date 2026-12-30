// The forms of code that TypeScript knows, as list.go does it for Go. The nodes and operators come from SyntaxKind. The places where a value
// lands, where the language goes through something and where it waits come from the source of the checker, and the well-known symbols from its
// library. It is run with the compiler on PATH: npm exec --package=typescript@6.0.3 -- node list.mjs <folder of cases>...
import { readdirSync, readFileSync, realpathSync, existsSync } from "node:fs";
import { createRequire } from "node:module";
import { basename, dirname, join } from "node:path";

const tsc = process.env.PATH.split(":").map((d) => join(d, "tsc")).find(existsSync);
if (!tsc) throw new Error("no tsc on PATH");
const lib = join(dirname(realpathSync(tsc)), "..", "lib");
const ts = createRequire(import.meta.url)(join(lib, "typescript.js"));

const K = ts.SyntaxKind;
const nameOf = new Map(); // several names can have one number, and the first is the real one
for (const [k, v] of Object.entries(K)) if (typeof v === "number" && !nameOf.has(v)) nameOf.set(v, k);

const searched = new Map(), named = new Set();
const form = (f) => { if (!searched.has(f)) searched.set(f, new Set()); };
// Only a transformer or a tool makes these, so no source has them.
const made = new Set(["NotEmittedStatement", "PartiallyEmittedExpression", "CommaListExpression", "SyntheticReferenceExpression", "NotEmittedTypeElement", "SyntaxList", "Bundle", "MissingDeclaration", "SyntheticExpression", "ImportTypeAssertionContainer"]);
const inSource = (k) => k >= K.FirstNode && k < K.Count && !(k >= K.FirstJSDocNode && k <= K.LastJSDocNode) && !made.has(nameOf.get(k));
for (const k of nameOf.keys()) if (inSource(k)) form(`node ${nameOf.get(k)}`);
for (let k = 0; k < K.FirstNode; k++) if (ts.isBinaryOperatorToken({ kind: k })) form(`operator ${ts.tokenToString(k)}`);
for (const o of ["++", "--", "+", "-", "~", "!"]) form(`prefix ${o}`);
for (const o of ["++", "--"]) form(`postfix ${o}`);
for (let k = 0; k < K.FirstNode; k++) if (ts.isModifierKind(k)) form(`modifier ${ts.tokenToString(k)}`);
for (const f of ["let", "const", "using", "await using"]) form(`declares ${f}`);

// The checker. `find` goes through its functions, and `inside` is the function that a call stands in.
const checker = ts.createSourceFile("typescript.js", readFileSync(join(lib, "typescript.js"), "utf8"), ts.ScriptTarget.Latest, true);
// The bundle gives a second function with the same name a number, as in getContextualType2.
const contextual = /^getContextualType\d*$/, goes = "checkIteratedTypeOrElementType", waits = ["getAwaitedType", "checkAwaitedType"];
let lands = [], callers = 0;
const find = (n, inside) => {
  if (ts.isFunctionDeclaration(n) && n.name) {
    if (contextual.test(n.name.text)) {
      const kinds = [];
      ts.forEachChild(n.body, function visit(c) {
        if (ts.isSwitchStatement(c)) {
          for (const x of c.caseBlock.clauses) if (ts.isCaseClause(x)) kinds.push(nameOf.get(Number(x.expression.getText())));
        } else ts.forEachChild(c, visit);
      });
      if (kinds.length > lands.length) lands = kinds; // the smaller one is of the editor
    }
    inside = n.name.text;
  }
  if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
    const f = n.expression.text;
    if (f === goes) { callers++; named.add(`goes through, in ${inside}`); }
    if (waits.includes(f)) { callers++; named.add(`waits for, in ${inside}`); }
  }
  ts.forEachChild(n, (c) => find(c, inside));
};
find(checker, "");
if (lands.length < 20 || lands.includes(undefined) || !callers) throw new Error(`the checker has no ${contextual} or no ${goes} any more, so this list has to be made in another way`);
for (const k of lands) form(`a function lands in ${k}`);

// The well-known symbols: what the library declares on SymbolConstructor.
for (const f of readdirSync(lib).filter((f) => /^lib\..*\.d\.ts$/.test(f))) {
  for (const s of ts.createSourceFile(f, readFileSync(join(lib, f), "utf8"), ts.ScriptTarget.Latest).statements) {
    if (ts.isInterfaceDeclaration(s) && s.name.text === "SymbolConstructor") {
      for (const m of s.members) if (ts.isPropertySignature(m) && m.type && ts.isTypeOperatorNode(m.type)) form(`symbol ${m.name.text}`);
    }
  }
}

for (const dir of process.argv.slice(2)) {
  for (const file of readdirSync(dir).filter((f) => f.endsWith(".txt"))) {
    const name = `${basename(dir)}/${file.slice(0, -4)}`;
    const has = (f) => searched.get(f)?.add(name);
    for (const part of ("\n" + readFileSync(join(dir, file), "utf8")).split("\n== ").slice(1)) {
      const path = part.slice(0, part.indexOf("\n"));
      if (!/\.[cm]?[jt]sx?$/.test(path) || path.includes("node_modules/")) continue;
      const sf = ts.createSourceFile(path, part.slice(path.length + 1), ts.ScriptTarget.Latest, true);
      const functions = new Set(sf.statements.filter((s) => ts.isFunctionDeclaration(s) && s.name).map((s) => s.name.text));
      // A function that is written there, or the name of one, or an object with functions that is spread out.
      const isFunction = (n) => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isIdentifier(n) && functions.has(n.text) && !ts.isFunctionDeclaration(n.parent) ||
        ts.isObjectLiteralExpression(n) && (ts.isSpreadAssignment(n.parent) || ts.isJsxSpreadAttribute(n.parent));
      const visit = (n) => {
        has(`node ${nameOf.get(n.kind)}`);
        if (ts.isBinaryExpression(n)) has(`operator ${ts.tokenToString(n.operatorToken.kind)}`);
        if (ts.isPrefixUnaryExpression(n)) has(`prefix ${ts.tokenToString(n.operator)}`);
        if (ts.isPostfixUnaryExpression(n)) has(`postfix ${ts.tokenToString(n.operator)}`);
        if (ts.canHaveModifiers(n)) for (const m of n.modifiers ?? []) has(`modifier ${ts.tokenToString(m.kind)}`);
        if (ts.isVariableDeclarationList(n)) {
          const f = n.flags & ts.NodeFlags.BlockScoped;
          if (f) has(`declares ${{ [ts.NodeFlags.Let]: "let", [ts.NodeFlags.Const]: "const", [ts.NodeFlags.Using]: "using", [ts.NodeFlags.AwaitUsing]: "await using" }[f]}`);
        }
        if (ts.isPropertyAccessExpression(n) && n.expression.getText(sf) === "Symbol") has(`symbol ${n.name.text}`);
        if (isFunction(n) && !(ts.isCallExpression(n.parent) && n.parent.expression === n)) has(`a function lands in ${nameOf.get(n.parent.kind)}`);
        ts.forEachChild(n, visit);
      };
      visit(sf);
    }
  }
}
const by = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
for (const f of [...searched.keys()].sort(by)) console.log(`${f}\tyes\t${[...searched.get(f)].sort(by).join(" ")}`);
for (const f of [...named].sort(by)) console.log(`${f}\tno\t`);
