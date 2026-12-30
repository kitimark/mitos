# history.py <repo> <mod> <n> <every>: replay the last n commits, and compare with a full read at each `every`-th
import subprocess,sys,os,re,json
S=os.environ['TRIAL']; H=os.path.dirname(os.path.abspath(__file__))
repo,mod,n,every=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
W=f'{S}/work/h-{repo}'; ST=f'{S}/store/h-{repo}'
def sh(*a,cwd=W,env=None): return subprocess.run(a,cwd=cwd,env={**os.environ,**(env or {})},capture_output=True,text=True)
if not os.path.exists(W): sh('git','clone','-q',f'{S}/repos/{repo}',W,cwd='/')
sh('git','checkout','-q','-f','--detach','origin/HEAD')
cs=sh('git','rev-list','--first-parent',f'--max-count={n+1}','HEAD').stdout.split()[::-1]
sh('git','checkout','-q','-f',cs[0]); sh('rm','-rf',ST,cwd='/')
print(sh(f'{S}/proto/part3','init',W,mod,ST).stdout[-300:],flush=True)
out=open(f'{S}/log/history-{repo}.jsonl','w')
for i,c in enumerate(cs[1:],1):
    sh('git','checkout','-q','-f',c)
    files=sh('git','diff','--name-only',c+'~1',c).stdout.split()
    go=[f for f in files if f.endswith('.go') and not f.endswith('_test.go')]
    e={'OUT':f'{S}/tmp/h.{repo}.part'}
    sh('go','mod','download',cwd=f'{W}/{mod}') if any(f.endswith('go.mod') for f in files) else None
    r=sh(f'{S}/proto/part3','update',W,mod,ST,env=e)
    last=(r.stdout.strip().split('\n') or [''])[-1]
    d=dict(i=i,c=c[:10],files=len(files),go=len(go),code=r.returncode,full='all is read' in r.stdout,tp='type parameters' in r.stdout,err=r.stderr[-300:] if r.returncode else '')
    m=re.match(r'changed (\d+) types-changed (\d+) importers (\d+) all-above (\d+) affected (\d+) read (\d+) of (\d+)',last)
    if m: d.update(zip(('changed','api','importers','above','affected','read','of'),map(int,m.groups())))
    d['s']=round(sum(float(x) for x in re.findall(r' (\d+\.\d{3})(?: |$)',last)),3)
    if i%every==0 and r.returncode==0:
        with open(f'{S}/tmp/h.{repo}.jsonl','w') as f: subprocess.run([f'{S}/proto/reader-fix',W],stdout=f,env={**os.environ,'ONLYMOD':mod})
        sh('python3','-I',f'{H}/norm.py',f'{S}/tmp/h.{repo}.jsonl',f'{S}/tmp/h.{repo}.base',cwd='/')
        a,b=set(open(f'{S}/tmp/h.{repo}.base')),set(open(f'{S}/tmp/h.{repo}.part'))
        d.update(lines=len(a),missing=len(a-b),extra=len(b-a),ex=[x[:200] for x in list(a-b)[:2]+list(b-a)[:2]])
    out.write(json.dumps(d)+'\n'); out.flush()
    if r.returncode: # start again from here
        sh(f'{S}/proto/part3','init',W,mod,ST)
