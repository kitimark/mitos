import json,subprocess,time,os,re
S='/tmp/claude-0/s/454364024775/scratchpad'; W=S+'/w/og'; os.chdir(W)
os.environ['PATH']=S+'/tc/lean-4.37.1-linux/bin:'+os.environ['PATH']
G=json.load(open(S+'/out2/og/go.json')); T=json.load(open(S+'/out2/og/ts.json'))
rows=[]
def ask(full,inn=None):
    cmd=['cli/.lake/build/bin/mitos','uses',full,'--use','grpc','--json','--all']+(['--in',inn] if inn else [])
    t=time.time(); p=subprocess.run(cmd,capture_output=True,text=True); dt=time.time()-t
    return dict(cmd=' '.join(cmd),exit=p.returncode,time=dt,bytes=len(p.stdout.encode())+len(p.stderr.encode()),out=p.stdout,err=p.stderr)
seen=set()
for lang,folder,ts,pre in (('go','cli/readers/go',G['Funcs'],'cli/readers/go.'),('ts','cli/readers/ts',T['targets'],'cli/readers/ts/')):
    for f in ts:
        n=f.get('Name') or f['name']
        if n.startswith('?') or (lang,n) in seen: continue
        seen.add((lang,n)); last=n.split('.')[-1]
        g=subprocess.run(['grep','-rnw','--',last,folder],capture_output=True,text=True).stdout
        rows.append(dict(lang=lang,name=n,full=pre+n,whole=ask(pre+n),inn=ask(pre+n,folder),grep=g))
json.dump(rows,open(S+'/out2/og/runs.json','w'))
print(len(rows))
