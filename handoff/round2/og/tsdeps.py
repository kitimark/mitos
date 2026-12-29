import json,subprocess,sys
O='/tmp/claude-0/s/454364024775/scratchpad/out2/og'; M='/tmp/claude-0/s/454364024775/scratchpad/w/og/cli/.lake/build/bin/mitos'
import collections
T=json.load(open(O+'/ts.json'))['targets']
for v in 'bare','installed':
    c=collections.Counter(); why=collections.Counter(); miss=[]; op=[]
    for t in T:
        p=subprocess.run([M,'uses','cli/readers/ts/'+t['name'],'--use','grpc','--json','--all'],cwd=O+'/mini/ts-'+v,capture_output=True,text=True)
        try: j=json.loads(p.stdout)
        except: c['error']+=1; print(t['name'],p.stdout[:200],p.stderr[:200]); continue
        c['complete' if j['complete'] else 'open']+=1
        if not j['complete']: op.append(t['name'])
        for w in j['open_because']: why[w]+=1
        got={u['name'][len('cli/readers/ts/'):] for u in j['uses']}
        m={u['user'].split(' ')[0] for u in t['uses'] if u['kind']!='import'}-got-{t['name']}
        if m: miss.append((t['name'],j['complete'],m))
    print(v,dict(c),'missing',miss,'\n open:',op,'\n',why.most_common(12))
