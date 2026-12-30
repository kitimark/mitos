// Alternative stage: listen to the checker's own comparisons and its own implicit lookups, and join them with a plain walk of the calls.
import fs from "node:fs"; import path from "node:path"; import {createRequire} from "node:module";
let src=fs.readFileSync(process.env.TS6+"/lib/typescript.js","utf8"); let n=0;
const rep=(a,b)=>{const i=src.indexOf(a); if(i<0||src.indexOf(a,i+1)>=0) throw Error("hook: "+a.slice(0,60)); src=src.slice(0,i)+b+src.slice(i+a.length); n++};
rep(`const related = isPropertySymbolTypeRelated(sourceProp, targetProp, getTypeOfSourceProperty, reportErrors2, intersectionState);`,
    `globalThis.__F.prop(sourceProp, targetProp); const related = isPropertySymbolTypeRelated(sourceProp, targetProp, getTypeOfSourceProperty, reportErrors2, intersectionState);`);
{ const m=src.match(/function compareSignaturesRelated\([^)]*\) \{/); rep(m[0],m[0]+" globalThis.__F.sig(source, target);"); }
{ const m=src.match(/function checkIteratedTypeOrElementType\(([^)]*)\) \{/); rep(m[0],m[0]+" if (errorNode) globalThis.__F.implicit(errorNode, inputType, 'iterator');"); }
{ const m=src.match(/function getAwaitedType\(type, errorNode[^)]*\) \{/); rep(m[0],m[0]+" if (errorNode) globalThis.__F.implicit(errorNode, type, 'then');"); }
{ const m=src.match(/function isSimpleTypeRelatedTo\(source, target, relation, errorReporter\) \{/); rep(m[0],m[0]+" globalThis.__F.any(source, target);"); }
let OBJ=0,UNI=0; const F=globalThis.__F={on:false,props:new Map(),sigs:new Map(),impl:[],pairs:[],fromAny:new Set(),toAny:new Set(),
  add(m,a,b){let s=m.get(a);if(!s)m.set(a,s=new Set());s.add(b)},
  prop(s,t){ if(s===t)return; F.pairs.push([s,t]); for(const a of t.declarations??[]) for(const b of s.declarations??[]) if(a!==b) F.add(F.props,a,b)},
  sig(s,t){ const a=t.declaration,b=s.declaration; if(a&&b&&a!==b) F.add(F.sigs,a,b)},
  implicit(node,type,how){ F.impl.push([node,type,how]) },
  any(s,t){ const O=OBJ|UNI; if((s.flags&3)&&(t.flags&O)) F.toAny.add(t); if((t.flags&3)&&(s.flags&O)) F.toAny.add(s) } };
const mod={exports:{}}; new Function("module","exports","require","__filename","__dirname",src)(mod,mod.exports,createRequire(process.env.TS6+"/lib/"),process.env.TS6+"/lib/typescript.js",process.env.TS6+"/lib"); const ts=mod.exports; OBJ=ts.TypeFlags.Object; UNI=ts.TypeFlags.UnionOrIntersection;
const libs=new Map();
export function analyse(root,rootFiles,options,mode){
  F.props.clear();F.sigs.clear();F.impl.length=0;F.pairs.length=0;F.fromAny.clear();F.toAny.clear();
  const t0=Date.now(); const host=ts.createCompilerHost(options); const g=host.getSourceFile; host.getSourceFile=(f,...a)=>{ if(!/\/lib\.[\w.]*d\.ts$/.test(f)) return g(f,...a); let x=libs.get(f); if(!x) libs.set(f,x=g(f,...a)); return x}; const prog=ts.createProgram(rootFiles,options,host); const c=prog.getTypeChecker();
  const chk=[...prog.getSourceFiles()]; if(process.env.REV) chk.reverse(); for(const sf of chk) if(!sf.isDeclarationFile||sf.fileName.startsWith(root)) prog.getSemanticDiagnostics(sf); if(process.env.DUMP){const k=d=>d.getSourceFile().fileName.replace(root,"")+":"+d.pos+":"+d.kind; const o=[]; for(const [w,m] of [["p",F.props],["s",F.sigs]]) for(const [a,s] of m) for(const b of s) o.push(w+" "+k(a)+" "+k(b)); fs.writeFileSync(process.env.DUMP,o.sort().join("\n"))}
  const tCheck=Date.now()-t0;
  const K=ts.SyntaxKind, inside=d=>d.getSourceFile().fileName.startsWith(root)&&!d.getSourceFile().fileName.includes("node_modules");
  const uses=new Map(), holes=new Map(); const link=(a,b)=>{ if(b&&a!==b) F.add(uses,a,b)}; const hole=(a,w)=>F.add(holes,a,w);
  const isFn=x=>ts.isFunctionLike(x)&&!!x.body;
  const owner=n=>{ for(let u=n;u;u=u.parent){ if(isFn(u)) return u; if(ts.isClassStaticBlockDeclaration(u)) continue; if(ts.isPropertyDeclaration(u)&&!ts.hasStaticModifier(u)&&n!==u&&!(ts.isDecorator(n))) return u.parent; if(ts.isSourceFile(u)) return u;} };
  const decls=s=>s?((s.flags&ts.SymbolFlags.Alias)?c.getAliasedSymbol(s):s).declarations??[]:[];
  const memberOf=(t,name)=>{const out=[];const v=(t,d)=>{ if(!t||d>3)return; if(t.isUnionOrIntersection()) return t.types.forEach(x=>v(x,d)); if(t.flags&(3|ts.TypeFlags.NonPrimitive)) return out.push("?"); const a=c.getApparentType(t); if(t.flags&ts.TypeFlags.TypeParameter&&a===t) return out.push("?"); if(a!==t&&!(t.flags&ts.TypeFlags.StringLike)) {if(a.flags&3) return out.push("?"); if(a.isUnionOrIntersection()) return v(a,d+1);}
      const ps=c.getPropertiesOfType(a); if(t.flags&ts.TypeFlags.TypeParameter&&!ps.length) return out.push("?"); for(const p of ps) if(name(p.escapedName)) out.push(...(p.declarations??[])) }; v(t,0); return out};
  const wk=(...ns)=>n=>ns.some(x=>n.startsWith("__@"+x+"@"));
  const codeIn=(t,seen=new Set(),d=0)=>{const out=[]; if(!t||d>3||seen.has(t))return out; seen.add(t); if(t.isUnionOrIntersection()){for(const x of t.types)out.push(...codeIn(x,seen,d));return out}
    if(t.flags&1) return ["?any"]; if(!(t.flags&ts.TypeFlags.Object)) return out; for(const s of [...t.getCallSignatures(),...t.getConstructSignatures()]) if(s.declaration) out.push(s.declaration);
    const own=t.symbol?.declarations?.some(inside); if(own) for(const p of c.getPropertiesOfType(t)) {for(const x of p.declarations??[]) if(inside(x)) {out.push(x)}; if(p.valueDeclaration&&d<2) out.push(...codeIn(c.getTypeOfSymbol(p),seen,d+1))}
    if(t.objectFlags&ts.ObjectFlags.Reference) for(const a of c.getTypeArguments(t)) out.push(...codeIn(a,seen,d+1)); return out};
  const calls=(o,node)=>{ let sg; try{sg=c.getResolvedSignature(node)}catch{} const d=sg?.declaration; const callee=node.expression??node.tag??node.tagName; const isNew=node.kind===K.NewExpression;
      const ct=callee&&callee.kind!==K.SuperKeyword&&callee.kind!==K.ImportKeyword&&c.getTypeAtLocation(callee);
      if(d) link(o,d); if(ct&&ct.flags&1) hole(o,"call of any"); if(!d&&ct&&!(ct.flags&1)&&ct.symbol) for(const x of ct.symbol.declarations??[]) if(ts.isClassLike(x)||isFn(x)) link(o,x); if(!d&&ct?.symbol?.name==="Function") hole(o,"Function");
      if(isNew||ts.isJsxOpeningLikeElement(node)) for(const x of [ct?.symbol,sg?.getReturnType().symbol]) for(const y of x?.declarations??[]) if(ts.isClassLike(y)) link(o,y);
      if(callee?.kind===K.SuperKeyword){ const cl=ts.getContainingClass(node); if(cl) link(o,"base:"+0) }
      if(!d||!inside(d)) { const args=[...(node.arguments??[]),...(callee&&ts.isPropertyAccessExpression(callee)?[callee.expression]:[])]; for(const a of args) for(const x of codeIn(c.getTypeAtLocation(ts.isSpreadElement(a)?a.expression:a))) x==="?any"?hole(o,"any to a library"):link(o,x);} };
  const asText=(o,e)=>{for(const x of memberOf(c.getTypeAtLocation(e),n=>n==="toString"||n==="valueOf"||wk("toPrimitive","toStringTag")(n))) x==="?"?hole(o,"text of unknown"):link(o,x)};
  const visit=n=>{ if(ts.isTypeNode(n)&&!ts.isExpressionWithTypeArguments(n)) return; const o=owner(n);
    if(ts.isCallExpression(n)||ts.isNewExpression(n)||ts.isTaggedTemplateExpression(n)||ts.isDecorator(n)||ts.isJsxOpeningLikeElement(n)) calls(o,n);
    if(ts.isJsxOpeningLikeElement(n)||ts.isJsxFragment(n)) { const j=options.jsxFactory??"React"; const s=c.resolveName(j,n,ts.SymbolFlags.Value,false); const p=s&&c.getPropertyOfType(c.getTypeOfSymbol(s),"createElement"); for(const d of p?.declarations??[]) {link(o,d); }}
    if(ts.isPropertyAccessExpression(n)||ts.isElementAccessExpression(n)) { const s=ts.isPropertyAccessExpression(n)?c.getSymbolAtLocation(n.name):c.getSymbolAtLocation(n.argumentExpression); if(s) for(const d of decls(s)) link(o,d); else { const t=c.getTypeAtLocation(n.expression); if(t.flags&1) hole(o,"member of any"); else if(ts.isElementAccessExpression(n)) { for(const p of c.getPropertiesOfType(c.getApparentType(t))) for(const d of p.declarations??[]) if(inside(d)) link(o,d)} else for(const x of codeIn(t)) if(x!=="?any") link(o,x)}
       if(ts.isElementAccessExpression(n)) asText(o,n.argumentExpression)}
    if(ts.isBindingElement(n)&&ts.isObjectBindingPattern(n.parent)) { const t=c.getTypeAtLocation(n.parent); if(n.dotDotDotToken) for(const x of codeIn(t)) x!=="?any"&&link(o,x); else { const k=n.propertyName??n.name; if(ts.isIdentifier(k)) for(const d of decls(c.getPropertyOfType(t,k.text))) link(o,d)}}
    if(ts.isSpreadAssignment(n)||ts.isJsxSpreadAttribute(n)) for(const x of codeIn(c.getTypeAtLocation(n.expression))) x!=="?any"&&link(o,x);
    if(ts.isObjectLiteralExpression(n)&&ts.isAssignmentTarget?.(n)) for(const x of codeIn(c.getTypeAtLocation(ts.isBinaryExpression(n.parent)?n.parent.right:n))) x!=="?any"&&link(o,x);
    if(ts.isTemplateExpression(n)&&!ts.isTaggedTemplateExpression(n.parent)) n.templateSpans.forEach(s=>asText(o,s.expression));
    if(ts.isBinaryExpression(n)) { const op=n.operatorToken.kind; if(op===K.InstanceOfKeyword) for(const x of memberOf(c.getTypeAtLocation(n.right),wk("hasInstance"))) x==="?"?hole(o,"?"):link(o,x); else if(![K.EqualsToken,K.CommaToken,K.BarBarToken,K.AmpersandAmpersandToken,K.QuestionQuestionToken,K.EqualsEqualsEqualsToken,K.ExclamationEqualsEqualsToken,K.InKeyword].includes(op)) {asText(o,n.left);asText(o,n.right)} }
    if(ts.isAsExpression(n)||ts.isTypeAssertionExpression(n)) { const a=c.getTypeAtLocation(n.expression),b=c.getTypeAtLocation(n); if(b.flags&3) F.toAny.add(a); if(a.flags&3) F.toAny.add(b);}
    if(ts.isThrowStatement(n)) F.toAny.add(c.getTypeAtLocation(n.expression));
    if(ts.isPostfixUnaryExpression(n)||ts.isPrefixUnaryExpression(n)&&n.operator!==K.ExclamationToken) asText(o,n.operand);
    if(ts.isVariableDeclarationList(n)&&(n.flags&ts.NodeFlags.Using)===ts.NodeFlags.Using||ts.isVariableDeclarationList(n)&&(n.flags&ts.NodeFlags.BlockScoped)===ts.NodeFlags.AwaitUsing) for(const d of n.declarations) for(const x of memberOf(c.getTypeAtLocation(d),wk("dispose","asyncDispose"))) x==="?"?hole(o,"?"):link(o,x);
    if(ts.isClassLike(n)) { const b=ts.getEffectiveBaseTypeNode(n); if(b) for(const s of c.getSignaturesOfType(c.getTypeAtLocation(b.expression),1)) {link(n,s.declaration); for(const d of s.getReturnType().symbol?.declarations??[]) if(ts.isClassLike(d)) link(n,d)} for(const m of n.members) if(ts.isConstructorDeclaration(m)&&m.body){link(n,m);link(m,n)} if(b) for(const d of c.getTypeAtLocation(b.expression).symbol?.declarations??[]) if(ts.isClassLike(d)) link(n,d)}
    if(ts.isPropertyDeclaration(n)||ts.isPropertyAssignment(n)||ts.isShorthandPropertyAssignment(n)||ts.isParameter(n)) { const s=n.name&&c.getSymbolAtLocation(n.name); if(s&&!ts.isParameter(n)) for(const g of c.getTypeOfSymbol(s).getCallSignatures()) if(g.declaration) link(n,g.declaration)}
    if(ts.isFunctionLike(n)&&!n.body&&n.name) for(const d of decls(c.getSymbolAtLocation(n.name))) if(isFn(d)) link(n,d);
    ts.forEachChild(n,visit)};
  const tw=Date.now(); const impl=[...F.impl]; const props0=F.props;
  for(const sf of prog.getSourceFiles()) if(inside(sf)) visit(sf);
  for(const [node,type,how] of impl){ if(!inside(node)) continue; const o=owner(node)??node; const nm=how==="then"?(x=>x==="then"):wk("iterator","asyncIterator"); for(const x of memberOf(type,nm)) { if(x==="?") hole(o,how+" of unknown"); else {link(o,x); if(how!=="then") {const r=c.getTypeAtLocation(x).getCallSignatures()[0]?.getReturnType(); if(r) for(const y of memberOf(r,n=>n==="next"||n==="return"||n==="throw")) y!=="?"&&link(o,y)}}} }
  // any: a member of what goes into an any can be the member of the same name of what comes out of one
  for(const [a,b] of F.pairs) if(c.getTypeOfSymbol(b).flags&3) F.toAny.add(c.getTypeOfSymbol(a));
  // Lossy places: what goes into an any or unknown can come out where any type is called. These links are soft.
  const soft=new Map(), hub={hub:1}, byName=new Map(); const members=[]; const sg=new Set();
  const seenT=new Set(); for(const t of F.toAny) { const v=(t,d)=>{ if(d>2||seenT.has(t))return; seenT.add(t); if(t.isUnionOrIntersection()) return t.types.forEach(x=>v(x,d)); if(!(t.flags&OBJ)) return; for(const g of [...t.getCallSignatures(),...t.getConstructSignatures()]) if(g.declaration&&inside(g.declaration)) sg.add(g.declaration);
      if(t.symbol?.declarations?.some(inside)) for(const p of c.getPropertiesOfType(t)) { for(const y of p.declarations??[]) if(inside(y)) F.add(byName,p.escapedName,y); if(p.valueDeclaration) v(c.getTypeOfSymbol(p),d+1)} if(t.objectFlags&4) for(const a of c.getTypeArguments(t)) v(a,d+1)}; v(t,0)}
  if(sg.size) for(const x of sg) F.add(soft,hub,x);
  const called=new Set([...uses.values()].flatMap(s=>[...s])); for(const x of called) if(x.kind&&!x.body&&!ts.isClassLike(x)&&ts.isFunctionLike(x)) F.add(soft,x,hub);
  for(const x of called) if(x.kind&&inside(x)&&(ts.isTypeElement(x)||ts.isClassElement(x)||ts.isPropertyAssignment(x))) for(const y of byName.get(c.getSymbolAtLocation(x.name??x)?.escapedName)??[]) if(x!==y) F.add(soft,x,y);
  const anyLinks=sg.size;
  const both=mode!=="oneway"; const next=new Map(); const nx=(a,b)=>F.add(next,a,b); for(const [a,s] of uses) for(const b of s) nx(a,b);
  // flows: written by the checker as target <- source. Both ways, since lists, properties, methods and `as` are not sound.
  const back=new Map(); for(const m of [F.props,F.sigs]) for(const [a,s] of m) for(const b of s){ F.add(next,a,b); if(both) F.add(back,b,a)}
  return {soft,ts,prog,c,uses,holes,next,back,inside,stats:{check:tCheck,walk:Date.now()-tw,props:[...F.props.values()].reduce((a,s)=>a+s.size,0),sigs:[...F.sigs.values()].reduce((a,s)=>a+s.size,0),fromAny:F.fromAny.size,toAny:F.toAny.size,anyLinks}};
}
export function reach(r,start,level){ // 0: only what the checker saw. 1: also through lossy places, both ways and through any
  const seen=new Set([start]),q=[start]; let holes=[]; while(q.length){const a=q.pop(); for(const w of r.holes.get(a)??[]) holes.push(w); const go=b=>{if(!seen.has(b)){seen.add(b);q.push(b)}}; for(const b of r.next.get(a)??[]) go(b);
    if(level) {if(level!==2) for(const b of r.soft.get(a)??[]) go(b); if(level!==3&&!(a.body&&a.kind===r.ts.SyntaxKind.FunctionDeclaration)) for(const b of r.back.get(a)??[]) go(b)}} return {seen,holes};
}
export const verdict=(r,s,t)=>{const a=reach(r,s,0); if(a.seen.has(t)) return "reached"; const b=reach(r,s,1); return b.seen.has(t)?"maybe":b.holes.length?"open":"NO"};
