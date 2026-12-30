import subprocess,sys,os,re,statistics as st
S=os.environ['TRIAL']; H=os.path.dirname(os.path.abspath(__file__)); repo=sys.argv[1]
mod,f,struct={'argo-cd':('.','pkg/apis/application/v1alpha1/types.go','Cluster'),'etcd':('server','server/config/config.go','ServerConfig'),'prometheus':('.','model/histogram/float_histogram.go','FloatHistogram')}[repo]
W=f'{S}/work/t-{repo}'; ST=f'{S}/store/t-{repo}'
if not os.path.exists(W): subprocess.run(['cp','-r',f'{S}/repos/{repo}',W])
subprocess.run('git checkout -q . && git clean -fdq',shell=True,cwd=W)
import time
def run(*a,env={}):
    t=time.time(); r=subprocess.run(a,cwd=W,env={**os.environ,**env},capture_output=True,text=True); return time.time()-t,r.stdout.strip().split('\n')[-1]
t,o=run(f'{S}/proto/part3','init',W,mod,ST); print(repo,'init %.1f'%t,o[:200])
src=open(f'{W}/{f}').read()
def body(i): return re.sub(r'(\nfunc [^\n]*\{\n)',lambda m:m[1]+'\t_ = %d\n'%i,src,count=1)
def typ(i): return re.sub(r'(\ntype %s struct \{\n)'%struct,lambda m:m[1]+'\tExtra%d func()\n'%i,src,count=1)
def rep(name,edit,n):
    ts,o=[],''
    for i in range(n):
        if edit: open(f'{W}/{f}','w').write(edit(i+1))
        t,o=run(f'{S}/proto/part3','update',W,mod,ST); ts.append(t)
    m=re.search(r'read \d+ of \d+',o)
    print(f'  {name}: median {st.median(ts):.2f} ({min(ts):.2f}-{max(ts):.2f}) n={n}',m and m[0], '|', o.split('listed |')[-1].split('no list |')[-1],flush=True)
rep('nothing changed',None,5); rep('body',body,5); rep('field of a struct',typ,5)
open(f'{W}/{f}','w').write(src)
ts=[run(f'{S}/proto/reader-fix',W,env={'ONLYMOD':mod})[0] for _ in range(3)]
print(f'  today reader, this module: median {st.median(ts):.2f} ({min(ts):.2f}-{max(ts):.2f}) n=3')
