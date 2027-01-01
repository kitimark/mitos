import re,os,sys,subprocess,concurrent.futures as cf,collections,shutil
P=os.environ['IR_WORK']; C=os.environ.get('CASES',os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))+'/eval/coverage/cases/go'); D=P+'/poc/gocase'; M=os.environ.get('IR') or os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))+'/cli/.lake/build/bin/mitos-ir'
os.makedirs(D,exist_ok=True); os.environ.setdefault('API','1') # what nothing calls can be called from outside, as mitos says
today={l.split('\t')[0]:l.split('\t')[1] for l in open(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))+'/eval/coverage/today.tsv') if l.startswith('go/')}
def run(f):
    n=f[:-4]; d=f'{D}/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    files={'go.mod':'module a\n\ngo 1.23\n'}; case={}
    for part in re.split(r'^== ',open(f'{C}/{f}').read(),flags=re.M)[1:]:
        h,b=part.split('\n',1)
        if h=='case': case=dict(l.split(': ',1) for l in b.strip().split('\n') if ': ' in l)
        else: files[h]=b
    for h,b in files.items(): os.makedirs(os.path.dirname(f'{d}/{h}') or d,exist_ok=True); open(f'{d}/{h}','w').write(b)
    a,b=case.get('start','start'),case.get('target','target')
    if a[0]=='*' or ' /' in a: return n,'http',case['true'],''
    try: r=subprocess.run([M,'reach',os.environ.get('GOREADER',P+'/poc/ir-go-27'),d,a,b],capture_output=True,text=True,timeout=60); o=(r.stdout.strip() or 'ERROR '+r.stderr.strip()[-200:])
    except subprocess.TimeoutExpired: o='ERROR timeout'
    return n,o.split()[0],case['true'],o[:230]
fs=sorted(os.listdir(C)); k=int(sys.argv[1]) if len(sys.argv)>1 else 0
with cf.ThreadPoolExecutor(4) as ex: rs=list(ex.map(run,fs[::k] if k else fs))
c=collections.Counter((t,v) for _,v,t,_ in rs); print(dict(c))
out=open(P+'/poc/log/'+os.environ.get('LOG','allgo')+'.txt','w')
for n,v,t,o in rs:
    print(n,t,v,today.get('go/'+n),o,sep='\t',file=out)
print('WRONG NO:',' '.join(n for n,v,t,o in rs if t=='yes' and v=='NO'))
print('TOO WIDE:',' '.join(n for n,v,t,o in rs if t=='no' and v=='YES'))
print('OPEN:',' | '.join(n+' '+o[18:130] for n,v,t,o in rs if v=='OPEN'))
print('ERR:',' | '.join(n+' '+o[:150] for n,v,t,o in rs if v in('ERROR','NAME')))
