import json,re,statistics as st,collections
S='/tmp/claude-0/s/454364024775/scratchpad/out2/og/'
R=json.load(open(S+'runs.json')); G=json.load(open(S+'go.json')); T=json.load(open(S+'ts.json'))
truth={}
for f in G['Funcs']: truth.setdefault(('go',f['Name']),dict(at=f"{f['File']}:{f['Line']}",uses=[]))['uses']+=[dict(user=u['User'],at=u['At'],kind=u['Kind']) for u in f['Uses']]
def norm(u): return u.split(' ')[0]
for t in T['targets']:
    e=truth.setdefault(('ts',t['name']),dict(at=f"{t['file']}:{t['line']}",uses=[]))
    e['uses']+=[dict(user=norm(u['user']),at=u['at'],kind=u['kind']) for u in t['uses']]
def one(r,mode):
    a=r[mode]; t=truth[(r['lang'],r['name'])]; pre='cli/readers/go.' if r['lang']=='go' else 'cli/readers/ts/'
    try: j=json.loads(a['out'])
    except Exception: return dict(err=(a['exit'],(a['out']+a['err'])[:300]))
    want={}; selfs=False
    for u in t['uses']:
        if u['kind']=='import': continue
        if u['user']==r['name']: selfs=True; continue
        want.setdefault(u['user'],[]).append(u['at'])
    got={};wide=set();clos=[];badline=[];outside=[]
    for u in j['uses']:
        n=u['name']
        if not n.startswith(pre): (outside if u['of']==r['full'] else []).append((n,u['at'])) ; 
        if u['of']!=r['full']: wide.add((n,u['of'])); continue
        if not n.startswith(pre): continue
        n=n[len(pre):]; m=re.match(r'(.*)\.func\d+$',n)
        at=u['at'].split('/')[-1]
        if m: clos.append((m[1],at)); n=m[1]
        elif at not in want.get(n,[]) : badline.append((n,at,want.get(n)))
        elif at!=want[n][0]: badline.append(('notfirst',n,at,want[n]))
        got.setdefault(n,[]).append(at)
    wideu={n[len(pre):] if n.startswith(pre) else n for n,_ in wide}
    wideu|={re.sub(r'\.func\d+$','',n) for n in wideu}
    miss=sorted(set(want)-set(got)); 
    return dict(complete=j['complete'],why=j['open_because'],nl=j['not_listed'],nf=j['not_followed'],miss=[(m,want[m],m in wideu) for m in miss],extra=sorted(set(got)-set(want)-{r['name']}),selfs=selfs,selflisted=r['name'] in got,clos=clos,badline=badline,wide=len(wide),same=len(j['same_signature']),outside=outside,want=len(want),got=len(got),exit=a['exit'])
if __name__=='__main__':
  for lang in 'go','ts':
    rs=[r for r in R if r['lang']==lang]
    for mode in 'whole','inn':
        X=[(r,one(r,mode)) for r in rs]; ok=[(r,x) for r,x in X if 'err' not in x]
        print('=====',lang,mode,'targets',len(rs),'errors',len(X)-len(ok)); 
        for r,x in X:
            if 'err' in x: print('  ERR',r['full'],x['err'])
        c=[(r,x) for r,x in ok if x['complete']]
        print('complete',len(c),'open',len(ok)-len(c),'pairs want',sum(x['want'] for _,x in ok),'got',sum(x['got'] for _,x in ok))
        print('COMPLETE+missing',[(r['full'],x['miss']) for r,x in c if x['miss']])
        print('OPEN+missing',[(r['full'],x['miss']) for r,x in ok if not x['complete'] and x['miss']])
        print('extra',[(r['full'],x['extra']) for r,x in ok if x['extra']])
        print('outside',[(r['full'],x['outside']) for r,x in ok if x['outside']])
        print('self-recursive',[(r['name'],x['selflisted'],x['complete']) for r,x in ok if x['selfs']])
        print('closure lines',sum(len(x['clos']) for _,x in ok),'targets with widening',sum(x['wide']>0 for _,x in ok),'widened user rows',sum(x['wide'] for _,x in ok))
        print('badline',[(r['name'],x['badline']) for r,x in ok if x['badline']][:40])
        tm=[r[mode]['time'] for r in rs]; b=[r[mode]['bytes'] for r in rs]
        print('time median',round(st.median(tm),3),'max',round(max(tm),2),'bytes median',st.median(b),'sum',sum(b))
        rc=collections.Counter()
        for r,x in ok:
            for w in x['why']: rc[re.sub(r'^(\S+?)(:\d+)? .*?((has the word|loads a module|takes a member|has the parameter|calls)).*',r'\1 \3',w if isinstance(w,str) else json.dumps(w))[:160]]+=1
        fo=collections.Counter(); 
        for r,x in ok:
            for k in {re.sub(r'/[^/]*$','',w.split(' ')[0].split(':')[0]) if isinstance(w,str) else json.dumps(w)[:80] for w in x['why']}: fo[k]+=1
        print(' reasons',len(rc),rc.most_common(12)); print(' folders',fo.most_common(40))
        print(' open names',[r['name'] for r,x in ok if not x['complete']][:80])
