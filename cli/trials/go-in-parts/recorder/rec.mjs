// node --import rec.mjs main.js : records every question that the process asks the disk, with its answer (also "not there")
import fs from "node:fs"; import crypto from "node:crypto"; import cp from "node:child_process"; import { syncBuiltinESMExports } from "node:module";
const log=new Map(); const out=process.env.REC_OUT; const h=x=>crypto.createHash("sha1").update(x).digest("base64").slice(0,12);
const abs=p=>{p=String(p); if(p.startsWith("file:"))p=new URL(p).pathname; return p.startsWith("/")?p:process.cwd()+"/"+p};
const put=(k,p,v)=>{ if(typeof p==="number")return; const key=k+"\t"+abs(p); if(!log.has(key))log.set(key,v); };
const orig={}; const wrap=(n,k,f)=>{orig[n]=fs[n]; fs[n]=function(p,...a){ let r; try{ r=orig[n].call(fs,p,...a) }catch(e){ put(k,p,"-"); throw e } put(k,p,r===undefined?"-":f(r)); return r }};
const kind=s=>s.isDirectory()?"d":s.isFile()?"f":"o";
wrap("readFileSync","R",r=>h(r)); wrap("statSync","S",kind); wrap("lstatSync","L",s=>s.isSymbolicLink()?"l":kind(s)); wrap("existsSync","E",r=>r?"y":"-");
wrap("readdirSync","D",r=>h(r.map(e=>typeof e==="string"?e:e.name+(e.isDirectory()?"/":e.isSymbolicLink()?"@":"")).sort().join("\n")));
wrap("realpathSync","P",r=>String(r)); const nat=orig.realpathSync.native; fs.realpathSync.native=orig.realpathSync.native=function(p,...a){let r;try{r=nat.call(fs,p,...a)}catch(e){put("P",p,"-");throw e} put("P",p,String(r));return r};
wrap("openSync","O",()=>"y");
const ex=cp.execFileSync; cp.execFileSync=function(c,a,o){quiet=true;let r;try{r=ex.call(cp,c,a,o)}finally{quiet=false} log.set("X\t"+JSON.stringify([c,a]),h(r)); return r};
let quiet=false; const env=process.env; const seen=new Set; process.env=new Proxy(env,{get(t,k){ if(!quiet&&typeof k==="string"&&k!=="REC_OUT"&&!seen.has(k)){seen.add(k);log.set("V\t"+k,t[k]===undefined?"-":h(t[k]))} return t[k]}, has(t,k){return k in t}});
log.set("N\tversion",process.version+" "+process.argv.slice(2).join(" ")); syncBuiltinESMExports();
process.on("exit",()=>orig.openSync&&fs.writeFileSync(out,[...log].map(([k,v])=>k+"\t"+v).sort().join("\n")+"\n"));
