import sys,re,os,subprocess,shutil,glob,concurrent.futures as cf
N,work=sys.argv[1:3]
def fix(s):
    s=re.sub(r'<(?=[^\s;|$=\-])','⟨',s); return re.sub(r'(?<=[^\s;|$=\-])>','⟩',s)
def sh(c,d,t=100):
    try:
        r=subprocess.run(c,cwd=d,stdin=subprocess.DEVNULL,capture_output=True,text=True,timeout=t); return r.returncode,r.stdout+r.stderr
    except subprocess.TimeoutExpired: return 124,'TIMEOUT'
def one(f):
    n=os.path.basename(f)[:-4]; d=f'{work}/{n}'; os.makedirs(d); parts=re.split(r'^== (.*)\n',open(f).read(),flags=re.M)[1:]
    fs=dict(zip(parts[::2],parts[1::2])); case=fs.pop('case'); after={}
    for k,v in list(fs.items()):
        if k.endswith('.lean'): v=fs[k]=fix(v)
        if k.startswith('after/'): after[k[6:]]=v; continue
        os.makedirs(os.path.dirname(f'{d}/{k}') or d,exist_ok=True); open(f'{d}/{k}','w').write(v)
    # repair the stored case as well
    open(f,'w').write(''.join(f'== {k}\n{v}' for k,v in fs.items())+'== case\n'+case)
    if not any(k.startswith('lakefile') for k in fs):
        roots=[k[:-5] for k in fs if k.endswith('.lean') and '/' not in k]
        open(d+'/lakefile.toml','w').write('name = "a"\ndefaultTargets = ["A"]\n'+''.join(f'[[lean_lib]]\nname = "{r}"\n' for r in roots))
    open(d+'/lean-toolchain','w').write('leanprover/lean4:v4.37.1\n'); open(d+'/mitos.toml','w').write('use = ["lean"]\n')
    sh(['git','init','-q'],d); rc,o=sh(['lake','build'],d)
    for k,v in after.items(): open(f'{d}/{k}','w').write(v)
    g=lambda k,x:(re.search(rf'^{k}: (.*)$',case,re.M) or [0,x])[1]
    st=g('start','start'); tr=g('true','?')
    _,a=sh(['mitos','ask',st,'--to','target'],d); _,b=sh(['mitos','uses' if 0 else 'ask','target','--back','--all'],d)
    first=[l for l in a.split('\n') if l and not l.startswith('mitos: build')][:1]
    fb=[l for l in b.split('\n') if l and not l.startswith('mitos: build')][:1]
    open(d+'/out.txt','w').write(o+'\n=====\n'+a+'\n=====\n'+b)
    return n,tr,rc,(first or [''])[0].split()[0:1],(fb or [''])[0].split()[0:1],bool(re.search(r'\b'+re.escape(st.replace('.lean',''))+r'\b',b.split('\n',1)[-1]))
fs=sorted(glob.glob(N+'/lean/cases/lean/*.txt'))
r0=one(fs[0]); 
with cf.ThreadPoolExecutor(3) as ex: rs=[r0]+list(ex.map(one,fs[1:]))
for r in rs: print(*[x if not isinstance(x,list) else ''.join(x) for x in r],sep='\t')
