import os,json,statistics as st,sys
S=os.environ['TRIAL']; H=os.path.dirname(os.path.abspath(__file__))
q=lambda xs,p: sorted(xs)[min(len(xs)-1,int(len(xs)*p))] if xs else None
for r in ['raft','etcd','argo-cd','prometheus']:
    try: L=[json.loads(l) for l in open(f'{S}/log/history-{r}.jsonl')]
    except Exception: continue
    full=[d for d in L if d['full']]; inc=[d for d in L if not d['full'] and d['code']==0]; g=[d for d in inc if d.get('changed')]
    cmp=[d for d in L if 'lines' in d]
    print(f"{r}: commits {len(L)} | go.mod or outside changed {len(full)} | refused {sum(d['code']!=0 for d in L)} | no Go package changed {len(inc)-len(g)} | with Go change {len(g)} | type-param rule {sum(d['tp'] for d in L)} | compared {len(cmp)} missing {sum(d['missing'] for d in cmp)} extra {sum(d['extra'] for d in cmp)}")
    if g:
        of=g[-1]['of']
        for k,n in (('changed','changed'),('read','re-read by declaration')): print(f"   {n}: median {q([d[k] for d in g],.5)} p90 {q([d[k] for d in g],.9)} max {max(d[k] for d in g)} of {of}")
        for k,n in (('importers','re-read if direct importers'),('above','re-read if all above')): 
            v=[d['changed']+d[k] for d in g]; print(f"   {n} (upper): median {q(v,.5)} p90 {q(v,.9)} max {max(v)}")
        print(f"   commits where no declaration changed for others: {sum(d['api']==0 for d in g)} of {len(g)}; seconds (incl. join, 2 of 4 cores, noisy) median {q([d['s'] for d in g],.5)} p90 {q([d['s'] for d in g],.9)} max {max(d['s'] for d in g)}")
