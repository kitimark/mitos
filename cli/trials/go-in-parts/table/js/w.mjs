import fs from 'node:fs'; import zlib from 'node:zlib'; import {DatabaseSync} from 'node:sqlite'; import {Encoder} from '@msgpack/msgpack'
const [,, inp, out] = process.argv
const ls = fs.readFileSync(inp,'utf8').split('\n').filter(Boolean).map(l=>JSON.parse(l))
const split = at => { const i=at.lastIndexOf(':'); const n=at.slice(i+1); return i>=0 && /^[1-9][0-9]*$/.test(n) ? [at.slice(0,i),+n] : [at,0] }
class B { b=Buffer.allocUnsafe(1<<20); n=0
 room(k){ if(this.n+k>this.b.length){ const c=Buffer.allocUnsafe(Math.max(this.b.length*2,this.n+k)); this.b.copy(c,0,0,this.n); this.b=c } }
 v(x){ this.room(10); while(x>=128){ this.b[this.n++]=x%128+128; x=Math.floor(x/128)} this.b[this.n++]=x }
 t(s){ const k=Buffer.byteLength(s); this.v(k); this.room(k); this.n+=this.b.write(s,this.n) }
 raw(c){ this.room(c.length); c.copy(this.b,this.n); this.n+=c.length } get(){ return this.b.subarray(0,this.n) } }
function table(ls){ const ids=new Map(), tab=[], w=new B(); const s=x=>{ let i=ids.get(x); if(i===undefined){ i=tab.length; ids.set(x,i); tab.push(x)} w.v(i) }
 const o=x=>x===undefined?w.v(0):(w.v(1),s(x)), l=xs=>{w.v(xs.length);xs.forEach(s)}, ol=xs=>xs===undefined?w.v(0):(w.v(1),l(xs)), side=(n,g)=>n!==undefined?(w.v(1),s(n)):g!==undefined?(w.v(2),s(g)):w.v(0)
 for(const x of ls){ if(x.group!==undefined){w.v(5);s(x.group);o(x.of);l(x.under??[]);ol(x.in);ol(x.names);ol(x.words);w.v(x.registered?1:0);w.v(x.loosely?1:0)}
  else if(x.apart!==undefined){w.v(6);s(x.apart);l(x.names)} else if(x.name!==undefined){w.v(4);s(x.unit);s(x.rel);s(x.name);o(x.in);o(x.note);w.v(x.registered?1:0);w.v(0)}
  else if(x.hole!==undefined){w.v(2);s(x.unit);s(x.rel);side(x.from,x['from-among']);side(x.to,x.among);s(x.hole)} else if(x.read){w.v(3);s(x.unit);s(x.rel);s(x.reader??'')}
  else {const [p,n]=split(x.at??''); w.v(1);s(x.unit);s(x.rel);s(x.from);s(x.to);s(p);w.v(n)} }
 const h=new B(); h.raw(Buffer.from('MTF\x01........','latin1')); h.v(tab.length); tab.forEach(t=>h.t(t)); h.v(ls.length); h.raw(w.get()); const b=h.get(); b.writeUInt32LE(b.length,4); let c=2166136261; for(let i=12;i<b.length;i++) c=Math.imul(c^b[i],16777619); b.writeUInt32LE(c>>>0,8); return b }
const js=()=>Buffer.from(ls.map(x=>JSON.stringify(x)).join('\n')+'\n')
const enc=new Encoder({initialBufferSize:1<<24}); const pack=()=>enc.encode(ls.map(x=>x.group!==undefined||x.apart!==undefined?[5,JSON.stringify(x)]:x.name!==undefined?[4,x.unit,x.rel,x.name,x.in??'']:x.hole!==undefined?[2,x.unit,x.rel,x.from??'',x['from-among']??'',x.to??'',x.among??'',x.hole]:x.read?[3,x.unit,x.rel,x.reader]:[1,x.unit,x.rel,x.from,x.to,x.at??'']))
function lite(){ const f=out+'.js.sqlite'; fs.rmSync(f,{force:true}); const d=new DatabaseSync(f); d.exec('pragma journal_mode=off;pragma synchronous=off;create table s(id integer primary key,t text not null);create table r(k int,a int,b int,c int,d int,e int,f int);begin'); const a=d.prepare('insert into s values(?,?)'), r=d.prepare('insert into r values(?,?,?,?,?,?,?)'), ids=new Map(); const id=s=>{let i=ids.get(s); if(i===undefined){i=ids.size+1;ids.set(s,i);a.run(i,s)} return i}
 for(const x of ls) if(x.from!==undefined&&x.to!==undefined&&x.hole===undefined){const [p,n]=split(x.at??''); r.run(1,id(x.unit),id(x.rel),id(x.from),id(x.to),id(p),n)} else if(x.hole!==undefined) r.run(2,id(x.unit),id(x.rel),x.from!==undefined?id(x.from)*4+1:x['from-among']!==undefined?id(x['from-among'])*4+2:0,x.to!==undefined?id(x.to)*4+1:x.among!==undefined?id(x.among)*4+2:0,id(x.hole)); else if(x.name!==undefined) r.run(4,id(x.unit),id(x.rel),id(x.name),x.in?id(x.in):0,0,0); else r.run(5,id(JSON.stringify(x)),0,0,0,0,0)
 d.exec('commit'); d.close() }
const t=(n,g)=>{ const ts=[]; let len; for(let i=0;i<3;i++){ const a=performance.now(); const b=g(); if(b){fs.writeFileSync(out+'.js.'+n,b);len=b.length} ts.push((performance.now()-a)/1000)} ts.sort((a,b)=>a-b); console.log(n,len??fs.statSync(out+'.js.'+n).size,ts[1].toFixed(3),`(${ts[0].toFixed(3)}-${ts[2].toFixed(3)})`) }
t('jsonl',js); t('jsonl.gz',()=>zlib.gzipSync(js(),{level:1})); t('jsonl.zst',()=>zlib.zstdCompressSync(js(),{params:{[zlib.constants.ZSTD_c_compressionLevel]:1}})); t('mtf',()=>table(ls)); t('mtf.zst',()=>zlib.zstdCompressSync(table(ls))); t('msgpack',pack); t('sqlite',lite)
if(fs.existsSync(out+'.mtf')) console.log('same bytes as Go:', fs.readFileSync(out+'.mtf').equals(fs.readFileSync(out+'.js.mtf')))
