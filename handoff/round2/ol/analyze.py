from lib import *
import collections, statistics as st, os, subprocess
R=[json.loads(l) for l in open('scale_raw.jsonl').read().splitlines()]
rk=lambda n:(byname[n]['user'],file(byname[n]['module']))
types=[x for x in rows if x['kind']=='inductive' and x['range']]
def cls(n):
    r=byname[n]
    if r['range'][0]==r['range'][1] or r['inst']:
        if any(x['module']==r['module'] and x['name']!=n and x['range'][0]<=r['range'][0] and r['range'][1]<=x['range'][1] for x in types):
            return 'derived instance' if whole(n)==n else 'helper of a derived instance'
    if whole(n)!=n: return 'function after where'
    if r['inst']: return 'instance'
    return {'inductive':'structure/inductive','theorem':'theorem'}.get(r['kind'],'def/abbrev')
# uses in a #guard, example or other command: the elaborator wrote them down without a declaration around them
CMD=collections.defaultdict(set)
for m,l,c,t,p,tm in SRC:
    if not p and (t in byname or t in fields): CMD[owner(t)].add(file(m))
# ambiguous names are asked again with the file in front, as mitos says
def again(r,key):
    f='retry.json'; C=json.load(open(f)) if os.path.exists(f) else {}
    k=r['decl']+key
    if k not in C:
        name=byname[r['decl']]['module']+'/'+r['user']
        p=subprocess.run([W+'cli/.lake/build/bin/mitos','uses',name,'--json','--all']+(['--in','cli'] if key=='cli' else []),cwd=W,capture_output=True,text=True)
        C[k]={'code':p.returncode,'out':p.stdout,'err':p.stderr,'s':0,'bytes':len(p.stdout)}; json.dump(C,open(f,'w'))
    return C[k]
stat={k:collections.Counter() for k in('all','cli')}; bycls=collections.defaultdict(collections.Counter)
miss=[];extra=[];err=[];why=collections.Counter();left=[];cmdmiss=[];amb=0
for r in R:
    n=r['decl']; c=cls(n)
    want={rk(whole(u)) for u in users[n]}; own=rk(whole(n)) in want and whole(n)!=n; want.discard(rk(whole(n)))
    for key in('all','cli'):
        s=stat[key]; o=r[key]; s['asked']+=1
        if o['code']==1 and 'things are named' in o['err']: s['ambiguous name, asked again with the file']+=1; o=again(r,key)
        if o['code'] not in(0,3): s['error']+=1; err.append((key,c,r['user'],o['err'].strip()[:160])); continue
        j=json.loads(o['out']); got=set(); cmds=set()
        for x in j['uses']:
            f=x['at'].rsplit(':',1)[0]
            if x['name']==f: cmds.add(f)
            else: got.add((x['name'].split('/')[-1],f))
        s['COMPLETE' if o['code']==0 else 'OPEN']+=1
        if key=='cli': bycls[c]['COMPLETE' if o['code']==0 else 'OPEN']+=1
        m=want-got; e=got-want
        s['true users']+=len(want); s['true users listed']+=len(want&got); s['files with a use in a command: true']+=len(CMD[n]); s['... listed']+=len(cmds&CMD[n]); s['... listed and not in the .ilean']+=len(cmds-CMD[n])
        if CMD[n]-cmds: cmdmiss.append((key,o['code'],c,r['user'],sorted(CMD[n]-cmds)))
        if cmds-CMD[n]: extra.append((key,o['code'],c,r['user'],sorted(cmds-CMD[n])))
        if m: miss.append((key,o['code'],c,r['user'],sorted(m)))
        if e: extra.append((key,o['code'],c,r['user'],sorted(e)))
        if own and key=='cli': left.append((o['code'],r['user']))
        if key=='cli' and o['code']==3:
            ks=set()
            for w in j['open_because']:
                w=re.sub(r'^\S+ ','',w); w=re.sub(r'the word \S+','the word X',w); ks.add(w)
            why.update(ks); why['ONLY '+' + '.join(sorted(ks))]+=1
if __name__=='__main__':
    for k in stat: print(k,dict(stat[k]))
    print({k:dict(v) for k,v in bycls.items()})
    for t,l in(('MISS',miss),('EXTRA',extra),('CMDMISS',cmdmiss)):
        print(t,collections.Counter((x[0],x[1],x[2]) for x in l))
        for x in l: 
            if x[0]=='cli': print('  ',x[1],x[2],x[3],x[4][:6],len(x[4]))
    print('LEFT',collections.Counter(c for c,_ in left),left)
    print('ERR',collections.Counter((x[0],x[1],re.sub(r'named .*','named',x[3])) for x in err))
    print('WHY',why.most_common(25))
    for k in('all','cli','text'):
        ok=[r for r in R if r[k]['code'] in(0,3)]; S=[r[k]['s'] for r in ok]; B=[r[k]['bytes'] for r in ok]
        print(k,'median s',round(st.median(S),2),'p90',round(sorted(S)[int(.9*len(S))],2),'max',round(max(S),2),'bytes median',st.median(B),'mean',round(st.mean(B)),'max',max(B),'sum',sum(B))
    # grep
    G={g['decl']:g for g in map(json.loads,open('grep_raw.jsonl'))}
    LN=collections.defaultdict(set); DL=collections.defaultdict(set)
    for m,l,c,t,p,tm in SRC:
        if t in byname or t in fields: LN[owner(t)].add((file(m),l))
    # ... the same place in the text, for the declaration's own name only
    L=F=D=0; U=MU=0; nouse=collections.Counter(); perf=[]; zero=0; allfound=0; lang=collections.Counter()
    for n,g in G.items():
        hits={(f,int(x)) for f,x in g['hits'] if x.isdigit()}
        r=byname[n]; d=(file(r['module']),r['range'][2]); good=hits&LN[n]; dd=hits&{d}
        L+=len(hits); D+=len(dd); F+=len(hits-good-dd)
        for f,x in hits-good-dd: lang['.lean' if f.endswith('.lean') else 'other']+=1
        lost=0
        for u in {whole(u) for u in users[n]}-{whole(n)}:
            U+=1; q=byname[u]; f=file(q['module'])
            if not any(h[0]==f and q['range'][0]<=h[1]<=q['range'][1] for h in hits): MU+=1; lost+=1; nouse[cls(n)]+=1
        perf.append((len(hits-good-dd),r['user'])); allfound+= lost==0
        zero+= not(hits-good-dd) and lost==0
    print('grep lines',L,'the definition',D,'a true use',L-D-F,'false',F,dict(lang),'users',U,'without a line',MU,dict(nouse),'decls with every user on a line',allfound,'and no false line',zero,'of',len(G))
    print('false per decl median',st.median(x for x,_ in perf),'max',sorted(perf)[-6:])
    B=[g['src']['bytes'] for g in G.values()]; S=[g['src']['s'] for g in G.values()]
    print('grep bytes median',st.median(B),'mean',round(st.mean(B)),'max',max(B),'sum',sum(B),'s median',round(st.median(S),4))
    A=[g['all'] for g in G.values() if 'all' in g]; print('with .lake',len(A),'bytes median',st.median(a['bytes'] for a in A),'max',max(a['bytes'] for a in A),'s median',round(st.median(a['s'] for a in A),2), 'extra lines median', st.median(g['all']['lines']-g['src']['lines'] for g in G.values() if 'all' in g))
