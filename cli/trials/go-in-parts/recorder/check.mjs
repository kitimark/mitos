// node check.mjs list : asks each question again and prints the first answers that differ. Exit 1 if any.
import fs from "node:fs"; import crypto from "node:crypto"; import cp from "node:child_process";
const h=x=>crypto.createHash("sha1").update(x).digest("base64").slice(0,12); const kind=s=>s.isDirectory()?"d":s.isFile()?"f":"o";
const t0=performance.now(); const tr=f=>{try{return f()}catch{return "-"}}; let n=0,bad=[],c={},bytes=0;
const T={R:p=>{const b=fs.readFileSync(p);bytes+=b.length;return h(process.env.REC_TEXT||!/\.wasm$/.test(p)?b:b)},S:p=>{const s=fs.statSync(p,{throwIfNoEntry:false});return s?kind(s):"-"},L:p=>{const s=fs.lstatSync(p);return s.isSymbolicLink()?"l":kind(s)},E:p=>fs.existsSync(p)?"y":"-",
D:p=>h(fs.readdirSync(p,{withFileTypes:true}).map(e=>e.name+(process.env.NAMES?"":e.isDirectory()?"/":e.isSymbolicLink()?"@":"")).sort().join("\n")),P:p=>fs.realpathSync.native(p),O:p=>fs.existsSync(p)?"y":"-",
X:p=>{const [a,b]=JSON.parse(p);return h(cp.execFileSync(a,b,{maxBuffer:2**30,encoding:"utf8"}))},V:p=>process.env[p]===undefined?"-":h(process.env[p]),N:()=>null};
for(const l of fs.readFileSync(process.argv[2],"utf8").split("\n")){ if(!l)continue; const i=l.indexOf("\t"),j=l.lastIndexOf("\t"); const k=l.slice(0,i),p=l.slice(i+1,j),v=l.slice(j+1); c[k]=(c[k]||0)+1; const now=tr(()=>T[k](p)); if(now!==null&&now!==v){ bad.push(`${k} ${p}: ${v} -> ${now}`)} }
console.log(JSON.stringify({ms:Math.round(performance.now()-t0),counts:c,MB:+(bytes/1e6).toFixed(1),changed:bad.length,first:bad.slice(0,3)})); process.exit(bad.length?1:0);
