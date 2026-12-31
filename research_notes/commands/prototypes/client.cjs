const ts=require('typescript'),path=require('path'),fs=require('fs');const [root,...dirs]=process.argv.slice(2);process.chdir(root);
// Finds HTTP calls (fetch, superagent, EventSource) and folds the URL. A parameter in it makes the function a helper, so its callers are read too.
const files=require('child_process').execFileSync('git',['ls-files',...dirs],{encoding:'utf8',maxBuffer:1e8}).split('\n').filter(f=>/\.tsx?$/.test(f)&&!/\.(test|spec|d)\.tsx?$|__tests__|\/mocks?\//.test(f));
const p=ts.createProgram(files,{allowJs:false,jsx:4,noEmit:true,skipLibCheck:true,target:99,module:99,moduleResolution:100,lib:['lib.esnext.d.ts','lib.dom.d.ts'],types:[]}),c=p.getTypeChecker();
const at=n=>{const f=n.getSourceFile();return path.relative(root,f.fileName)+':'+(f.getLineAndCharacterOfPosition(n.getStart()).line+1)};
const fnOf=n=>{while(n&&!ts.isFunctionLike(n))n=n.parent;return n};
const nameOf=f=>{let n=f,o=[];while(n){if((ts.isFunctionDeclaration(n)||ts.isMethodDeclaration(n)||ts.isClassDeclaration(n))&&n.name)o.unshift(n.name.getText());else if((ts.isArrowFunction(n)||ts.isFunctionExpression(n))&&n.parent&&(ts.isVariableDeclaration(n.parent)||ts.isPropertyDeclaration(n.parent)||ts.isPropertyAssignment(n.parent)))o.unshift(n.parent.name.getText());n=n.parent}return o.join('.')||'(top)'};
const sym=n=>{let s=c.getSymbolAtLocation(n);if(s&&s.flags&ts.SymbolFlags.Alias)s=c.getAliasedSymbol(s);return s};
let P=[],uid=new Map();const mark=(fn,i,prop)=>{const k=fn.pos+fn.getSourceFile().fileName+i+(prop||'');if(!uid.has(k)){uid.set(k,P.length);P.push({fn,i,prop})}return '\x01'+uid.get(k)+'\x02'};
const cross=(a,b)=>a.flatMap(x=>b.map(y=>x+y)).slice(0,16);const U='{}';
function ev(e,d=0){if(!e||d>12)return[U];const r=x=>ev(x,d+1);
 if(ts.isStringLiteralLike(e))return[e.text];
 if(ts.isParenthesizedExpression(e)||ts.isAsExpression(e)||ts.isNonNullExpression(e))return r(e.expression);
 if(ts.isTemplateExpression(e)){let o=[e.head.text];for(const s of e.templateSpans)o=cross(cross(o,r(s.expression)),[s.literal.text]);return o}
 if(ts.isBinaryExpression(e)){if(e.operatorToken.kind==ts.SyntaxKind.PlusToken)return cross(r(e.left),r(e.right));if([ts.SyntaxKind.BarBarToken,ts.SyntaxKind.QuestionQuestionToken].includes(e.operatorToken.kind))return[...r(e.left),...r(e.right)]}
 if(ts.isConditionalExpression(e))return[...r(e.whenTrue),...r(e.whenFalse)];
 if(ts.isIdentifier(e)||ts.isPropertyAccessExpression(e)){const s=sym(ts.isIdentifier(e)?e:e.name),v=s&&s.valueDeclaration;if(!v)return[U];
  if(ts.isVariableDeclaration(v)&&v.initializer&&ts.isIdentifier(v.name)){ if(v.parent.flags&ts.NodeFlags.Const)return r(v.initializer);
    // let: join of all plain assignments
    const f=fnOf(v)||v.getSourceFile();let o=[...r(v.initializer)],ok=true;const w=n=>{if(ts.isBinaryExpression(n)&&ts.isIdentifier(n.left)&&sym(n.left)==s){if(n.operatorToken.kind==ts.SyntaxKind.EqualsToken)o.push(...r(n.right));else ok=false}ts.forEachChild(n,w)};w(f);return ok?o.slice(0,16):[U]}
  if(ts.isVariableDeclaration(v)&&!v.initializer&&ts.isIdentifier(v.name)){const o=[];const w=n=>{if(ts.isBinaryExpression(n)&&ts.isIdentifier(n.left)&&sym(n.left)==s&&n.operatorToken.kind==ts.SyntaxKind.EqualsToken)o.push(...r(n.right));ts.forEachChild(n,w)};w(fnOf(v)||v.getSourceFile());return o.length?o.slice(0,16):[U]}
  if(ts.isParameter(v)&&ts.isFunctionLike(v.parent)){return[mark(v.parent,v.parent.parameters.indexOf(v))]}
  if(ts.isBindingElement(v)){const pat=v.parent,q=pat.parent;const pn=(v.propertyName||v.name).getText();if(ts.isParameter(q))return[mark(q.parent,q.parent.parameters.indexOf(q),pn)];if(ts.isVariableDeclaration(q)&&q.initializer&&ts.isIdentifier(q.initializer)){const z=sym(q.initializer)?.valueDeclaration;if(z&&ts.isParameter(z))return[mark(z.parent,z.parent.parameters.indexOf(z),pn)]}}
  if(ts.isPropertyAssignment(v)||ts.isPropertyDeclaration(v)&&v.initializer&&v.modifiers?.some(m=>m.kind==ts.SyntaxKind.ReadonlyKeyword))return r(v.initializer);
  return[U]}
 if(ts.isCallExpression(e)){const n=e.expression.getText();if(/(^|\.)join$/.test(n)&&/^path\./.test(n)){let o=[''];e.arguments.forEach((a,i)=>o=cross(o,i?cross(['/'],r(a)):r(a)));return o.map(x=>x.replace(/\/+/g,'/'))}
  if(/\.toString$/.test(n)&&e.arguments.length==0)return r(e.expression.expression);
  const s=c.getResolvedSignature(e),d2=s&&s.declaration;if(d2&&d2.body&&d2.parameters.every?.(()=>true)){let q=ts.isBlock(d2.body)?d2.body.statements.length==1&&ts.isReturnStatement(d2.body.statements[0])?d2.body.statements[0].expression:null:d2.body;if(q){let o=r(q);return o.map(x=>x.replace(/\x01(\d+)\x02/g,(m,k)=>{const y=P[k];return y.fn==d2&&!y.prop&&e.arguments[y.i]?ev(e.arguments[y.i],d+1)[0]:m}))}}}
 return[U]}
const calls=[],sinks=[];for(const f of p.getSourceFiles()){if(f.isDeclarationFile||/node_modules/.test(f.fileName))continue;const w=n=>{if(ts.isCallExpression(n)||ts.isNewExpression(n)){calls.push(n);const t=n.expression.getText();
 let m=null;if(/^(window\.|this\.)?fetch(Fn)?$/.test(t))m='GET';else if(t=='EventSource'||t=='fetchEventSource')m='GET';else{const k=/^(?:agent|superagent|axios|\w*[aA]gent)\.(get|post|put|del|delete|patch|head)$/.exec(t);if(k)m=k[1].toUpperCase().replace(/^DEL$/,'DELETE')}
 if(m&&n.arguments?.length){const o=n.arguments[1];let ms=[m];if(o&&/fetch/.test(t)){if(ts.isObjectLiteralExpression(o)){const q=o.properties.find(x=>x.name?.getText()=='method');if(q&&q.initializer)ms=ev(q.initializer)}else ms=[ '?' ]}
  for(const x of ev(n.arguments[0]))for(const y of ms)sinks.push({m:y,u:x,n,via:[]})}}ts.forEachChild(n,w)};w(f)}
const byDecl=new Map();for(const n of calls){let d=c.getResolvedSignature(n)?.declaration;if(d&&!d.body&&d.name){const im=sym(d.name)?.declarations?.find(x=>x.body);if(im)d=im}if(d){if(!byDecl.has(d))byDecl.set(d,[]);byDecl.get(d).push(n)}}
const pick=(n,q)=>{let a=n.arguments?.[q.i];if(!q.prop)return a?ev(a):[''];if(a&&ts.isObjectLiteralExpression(a)){const z=a.properties.find(x=>x.name?.getText()==q.prop);if(z&&ts.isPropertyAssignment(z))return ev(z.initializer);if(z&&ts.isShorthandPropertyAssignment(z)){const v=c.getShorthandAssignmentValueSymbol(z)?.valueDeclaration;if(v&&ts.isBindingElement(v)){const pr=v.parent.parent;if(ts.isParameter(pr))return[mark(pr.parent,pr.parent.parameters.indexOf(pr),(v.propertyName||v.name).getText())]}if(v&&ts.isParameter(v))return[mark(v.parent,v.parent.parameters.indexOf(v))];if(v&&ts.isVariableDeclaration(v)&&v.initializer)return ev(v.initializer)}if(z)return[U];return['']}return[U]};
const out=[];const seen=new Set();let todo=sinks.map(s=>({...s,d:0}));while(todo.length){const s=todo.pop();s.u=s.u.replace(/(?<=\/[\w-]+(?:\/[^\x01?]*)?\/)\x01\d+\x02(?=$|[\/?])/g,U).replace(/(\?[^\x01]*)\x01\d+\x02/g,'$1'+U);const k=/\x01(\d+)\x02/.exec(s.u+' '+s.m);
 if(!k){const key=[s.m,s.u,s.n.pos,s.n.getSourceFile().fileName].join();if(!seen.has(key)){seen.add(key);out.push({method:s.m,url:s.u,at:at(s.n),in:nameOf(fnOf(s.n)),via:s.via})}continue}
 const q=P[k[1]],cs=byDecl.get(q.fn)||[];if(!cs.length||s.d>4){todo.push({...s,u:s.u.split(k[0]).join(U),m:s.m.split(k[0]).join('?')});continue}
 // only follow a helper if the parameter carries path text; the caller takes the place
 for(const n of cs)for(const x of pick(n,q))todo.push({m:s.m.split(k[0]).join(x),u:s.u.split(k[0]).join(x),n,via:[...new Set([...s.via,nameOf(q.fn)])],d:s.d+(n==s.n?0:1)})}
console.log(JSON.stringify(out))
