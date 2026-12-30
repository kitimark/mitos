# fuzz.py <repo> <mod> <seconds> <seed>: random edits that stay, each compared with a full read
import subprocess,sys,os,re,random,time
S=os.environ['TRIAL']; H=os.path.dirname(os.path.abspath(__file__)); repo,mod,sec,seed=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); random.seed(seed)
W=f'{S}/work/f-{repo}'; ST=f'{S}/store/f-{repo}'
if not os.path.exists(W): subprocess.run(['cp','-r',f'{S}/repos/{repo}',W])
subprocess.run('git checkout -q . && git clean -fdq',shell=True,cwd=W); subprocess.run([f'{S}/proto/part3','init',W,mod,ST],capture_output=True)
pk=subprocess.run(['go','list','-f','{{$d := .Dir}}{{range .GoFiles}}{{$d}}/{{.}}\n{{end}}','-deps','./...'],cwd=f'{W}/{mod}',capture_output=True,text=True).stdout.split()
fs=[f for f in pk if f.startswith(W+'/')]
def funcs(s): return [m for m in re.finditer(r'(?ms)^func [^\n]*\{\n.*?^\}\n',s)]
def mutate(s):
    k=random.choice(['stmt','stmt','stmt','fn','order','lines','dup','field','unexport','val','iface'])
    F=funcs(s)
    if not F: return k,None
    m=random.choice(F); b=m[0]
    if k=='stmt':
        L=b.split('\n'); c=[i for i,l in enumerate(L) if re.match(r'^\t+[a-zA-Z_].*\)$',l) and not re.match(r'^\t+(return|if|for|switch|case|go func|defer func)',l)]
        if not c: return k,None
        i=random.choice(c); L.pop(i); return k,s[:m.start()]+'\n'.join(L)+s[m.end():]
    if k=='fn': return k,s[:m.start()]+s[m.end():]
    if k=='order': return k,s[:m.start()]+s[m.end():]+'\n'+b
    if k=='lines': return k,s[:m.start()]+'// x\n'*random.randint(1,5)+s[m.start():]
    if k=='dup':
        n=re.sub(r'^func (\([^)]*\) )?(\w+)',lambda x:'func '+(x[1] or '')+x[2]+'Dup%d'%random.randint(1,10**6),b,count=1); return k,s+'\n'+n
    if k=='field':
        t=re.search(r'(?m)^type \w+ struct \{\n',s)
        return k,t and s[:t.end()]+'\tX%d func(int) error\n'%random.randint(1,10**6)+s[t.end():]
    if k=='unexport': # a closure around the body of a function without results
        x=re.match(r'^func (\([^)]*\) )?\w+\([^()]*\) \{\n',b)
        return k,x and s[:m.start()]+x[0]+'\tinner := func() {\n'+b[x.end():-2]+'\t}\n\tinner()\n}\n'+s[m.end():]
    if k=='val': # a function of the file becomes a value of the package
        x=re.match(r'^func (\w+)\(',b)
        return k,x and x[1] not in('init','main') and s+'\nvar Kept%d = %s\n'%(random.randint(1,10**6),x[1])
    if k=='iface':
        x=re.match(r'^func \(\w* ?\*?(\w+)\) (\w+)(\([^\n]*) \{\n',b)
        return k,x and '[' not in x[1] and s+'\ntype If%d interface{ %s%s }\n\nfunc Call%d(x If%d) { _ = x.%s }\n'%((r:=random.randint(1,10**6)),x[2],x[3],r,r,x[2])
end=time.time()+sec; done={}; bad=0; refused=0; reread=[]
while time.time()<end:
    f=random.choice(fs); s=open(f).read(); k,n=mutate(s)
    if not n or n==s: continue
    open(f,'w').write(n)
    r=subprocess.run([f'{S}/proto/part3','update',W,mod,ST],env={**os.environ,'OUT':f'{S}/tmp/f.{repo}.part'},capture_output=True,text=True)
    if r.returncode or 'all is read' in r.stdout:
        refused+=1; open(f,'w').write(s); continue
    m=re.search(r'read (\d+) of',r.stdout); reread.append(int(m[1]))
    with open(f'{S}/tmp/f.{repo}.jsonl','w') as o: subprocess.run([f'{S}/proto/reader-fix',W],stdout=o,env={**os.environ,'ONLYMOD':mod})
    subprocess.run(['python3','-I',f'{H}/norm.py',f'{S}/tmp/f.{repo}.jsonl',f'{S}/tmp/f.{repo}.base'])
    a,b=set(open(f'{S}/tmp/f.{repo}.base')),set(open(f'{S}/tmp/f.{repo}.part'))
    done[k]=done.get(k,0)+1
    if a!=b:
        bad+=1; print('DIFF',k,f[len(W):],len(a-b),len(b-a),[x[:180] for x in list(a-b)[:2]+list(b-a)[:2]],flush=True)
        if bad>6: break
reread.sort(); print(repo,'edits',sum(done.values()),done,'with a difference',bad,'refused (does not compile)',refused,'re-read median',reread[len(reread)//2],'max',reread[-1],flush=True)
