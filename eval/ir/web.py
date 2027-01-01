# The cases about operations: web.py [<word>...]. It asks `mitos-rows`, with one reader for each language that a case has.
import re,os,sys,subprocess,concurrent.futures as cf,collections,shutil
P=os.environ['IR_WORK']; B=P+'/build/next'; C=B+'/eval/coverage/cases'; M=B+'/cli/.lake/build/bin/mitos-rows'; D=P+'/poc/web'
today={l.split('\t')[0]:l.split('\t')[1] for l in open(B+'/eval/coverage/today.tsv') if l[0]!='#' and '\t' in l}
def lean(f):
    """The files that a case gets, out of the Lean file that lists them."""
    s=open(f'{B}/cli/Coverage/{f}').read().replace('{version}',(re.search(r'def version := "(.*?)"',s:=open(f'{B}/cli/Coverage/{f}').read()) or [0,''])[1])
    return {m[1]:'\n'.join(x.encode().decode('unicode_escape') for x in re.findall(r'"((?:[^"\\]|\\.)*)"',m[2]))+'\n' for m in re.finditer(r'⟨"([^"]*)", \[(.*?)\]⟩',s,re.S)}
more={'http':{**lean('Http.lean'),'go.mod':'module a\n\ngo 1.23\n'},'go-grpc':lean('Grpc.lean'),'ts':{'package.json':'{"type": "module"}\n','tsconfig.json':'{"compilerOptions": {"strict": true, "target": "es2022", "module": "nodenext", "noEmit": true, "allowImportingTsExtensions": true}}\n'},'go':{'go.mod':'module a\n\ngo 1.23\n'}}
def run(n):
    k,c=n.split('/'); d=f'{D}/{k}/{c}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d); files=dict(more[k]); case={}
    for part in re.split(r'^== ',open(f'{C}/{n}.txt').read(),flags=re.M)[1:]:
        h,b=part.split('\n',1)
        if h=='case': case=dict(l.split(': ',1) for l in b.strip().split('\n') if ': ' in l)
        else: files[h]=b
    for h,b in files.items(): os.makedirs(os.path.dirname(f'{d}/{h}') or d,exist_ok=True); open(f'{d}/{h}','w').write(b)
    go=any(f.endswith('.go') for f in files); ts=any(f.endswith('.ts') and 'node_modules' not in f for f in files)
    rs=([P+'/poc/ir-go-27'] if go else [])+([P+'/ts.sh'] if ts else []); ds=([d] if go else [])+([d+'/web' if k=='http' else d] if ts else [])
    a,b=case.get('start','start'),case.get('target','target')
    try: r=subprocess.run([M,'ask',','.join(rs),','.join(ds),a,b],capture_output=True,text=True,timeout=60); o=(r.stdout.strip() or 'ERROR '+r.stderr.strip()[-250:]).replace('\n',' | ')
    except subprocess.TimeoutExpired: o='ERROR timeout'
    return n,case['true'],o.split()[0],o[:260]
def names():
    for k in ('http','go-grpc'): yield from (f'{k}/{f[:-4]}' for f in sorted(os.listdir(f'{C}/{k}')))
    for f in sorted(os.listdir(C+'/ts')):
        s=open(f'{C}/ts/{f}').read()
        if re.search(r'^(target|start): .* /',s,re.M): yield 'ts/'+f[:-4]
    for f in sorted(os.listdir(C+'/go')):
        if re.search(r'^(target|start): .* /',open(f'{C}/go/{f}').read(),re.M): yield 'go/'+f[:-4]
want=sys.argv[1:]; ns=[n for n in names() if not want or any(w in n for w in want)]
with cf.ThreadPoolExecutor(4) as ex: rs=list(ex.map(run,ns))
kind={('yes','YES'):'right yes',('no','NO'):'right no',('yes','OPEN'):'OPEN(yes)',('no','OPEN'):'OPEN(no)',('yes','NO'):'WRONG NO',('no','YES'):'too wide'}
c=collections.Counter()
for n,t,v,o in rs: k=kind.get((t,v),v); c[(n.split('/')[0],k)]+=1; print(k,n,today.get(n),'' if k.startswith('right') else o,sep='\t')
for k,v in sorted(c.items()): print(*k,v)
