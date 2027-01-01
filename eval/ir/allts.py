import re,os,sys,subprocess,concurrent.futures as cf,collections,shutil,time,queue,json
P=os.environ['IR_WORK']; B=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); C=B+'/eval/coverage/cases/ts'; W=P+'/poc/ts'; D=W+'/case'
M=os.environ.get('IR',B+'/cli/.lake/build/bin/mitos-ir')
today={l.split('\t')[0][3:]:l.split('\t')[1] for l in open(B+'/eval/coverage/today.tsv') if l.startswith('ts/')}
socks=queue.Queue(); procs=[]
for i in range(3):
    s=f'{W}/s{i}'
    for x in (s,s+'.promise'):
        if os.path.exists(x): os.remove(x)
    procs.append(subprocess.Popen(['node','--no-warnings','--max-old-space-size=3000',B+'/eval/ir/server.ts',s],cwd=B)); socks.put(s)
for i in range(3):
    while not os.path.exists(f'{W}/s{i}'): time.sleep(.05)
def case(f):
    n=f[:-4]; d=f'{D}/{n}'; case={}
    files={'package.json':'{"type": "module"}\n','tsconfig.json':'{"compilerOptions": {"strict": true, "target": "es2022", "module": "nodenext", "noEmit": true, "allowImportingTsExtensions": true}}\n'}
    for part in re.split(r'^== ',open(f'{C}/{f}').read(),flags=re.M)[1:]:
        h,b=part.split('\n',1)
        if h=='case': case=dict(l.split(': ',1) for l in b.strip().split('\n') if ': ' in l)
        else: files[h]=b
    if not os.path.isdir(d):
        for h,b in files.items(): os.makedirs(os.path.dirname(f'{d}/{h}') or d,exist_ok=True); open(f'{d}/{h}','w').write(b)
    return n,d,case
def run(f):
    n,d,c=case(f); a,b=c.get('start','start'),c.get('target','target').replace('b.target','b.ts.target')
    if ' /' in a or ' /' in b: return n,'http',c['true'],''
    s=socks.get()
    try: r=subprocess.run([M,'reach',W+'/client',d,a,b],capture_output=True,text=True,timeout=60,env={**os.environ,'IR_SOCK':s}); o=(r.stdout.strip() or 'ERROR '+r.stderr.strip()[-300:])
    except subprocess.TimeoutExpired: o='ERROR timeout'
    finally: socks.put(s)
    return n,o.split()[0],c['true'],o[:300].replace('\n',' | ').replace('\t',' ')
fs=sorted(os.listdir(C)); want=set(sys.argv[2:])
if want: fs=[f for f in fs if f[:-4] in want]
t=time.time()
with cf.ThreadPoolExecutor(3) as ex: rs=list(ex.map(run,fs))
for p in procs: p.kill()
def cls(v,t): return {('YES','yes'):'right yes',('NO','no'):'right no',('OPEN','yes'):'OPEN(yes)',('OPEN','no'):'OPEN(no)',('NO','yes'):'WRONG NO',('YES','no'):'too wide'}.get((v,t),'http' if v=='http' else 'error')
c=collections.Counter(cls(v,t) for _,v,t,_ in rs); print(sys.argv[1] if len(sys.argv)>1 else '',dict(c),f'{time.time()-t:.0f}s')
if 'False' in ' '.join(o.split(' ')[2] for *_,o in rs if o.count(' ')>2): print('check FALSE', [n for n,*_,o in rs if 'check false' in o][:5])
pr=[l for i in range(3) if os.path.exists(f'{W}/s{i}.promise') for l in open(f'{W}/s{i}.promise')]; print('promise broken in',len({l.split(chr(9))[0] for l in pr}),'cases'); open(W+'/promise.txt','w').writelines(pr)
out=open(f'{W}/out-{sys.argv[1]}.txt','w')
for n,v,t,o in rs:
    print(cls(v,t),n,today.get(n),o,sep='\t',file=out)
    if want: print(cls(v,t),n,today.get(n),o,sep='\t')
