import re,json,os,subprocess,collections as C
P=os.environ['P']
def git(d,*g): return subprocess.run(['git','ls-files',*g],cwd=d,capture_output=True,text=True).stdout.split()
def prom():
    d=P+'/repos/prometheus';R=[];f='web/api/v1/api.go'
    for i,l in enumerate(open(f'{d}/{f}')):
        m=re.search(r'\br\.(Get|Post|Put|Del)\("([^"]+)",\s*(.+)\)\s*$',l)
        if m: R.append((m[1].upper(),'/api/v1'+re.sub(r':\w+','{}',m[2]),'API.'+re.findall(r'api\.(\w+)',m[3])[-1],f'{f}:{i+1}'))
    f='web/web.go'
    for i,l in enumerate(open(f'{d}/{f}')):
        m=re.search(r'router\.(Get|Post|Put|Head)\("([^"]+)",\s*(.+?)\)?\s*(\{)?$',l)
        if m: R.append((m[1].upper(),re.sub(r':\w+','{}',m[2]),m[3][:50],f'{f}:{i+1}'))
    return R
def argo():
    d=P+'/repos/argo-cd';R=[]
    for f in git(d,'*.proto'):
        svc=rpc=None
        for i,l in enumerate(open(f'{d}/{f}')):
            m=re.match(r'\s*service (\w+)',l);svc=m[1] if m else svc
            m=re.match(r'\s*rpc (\w+)',l);rpc=m[1] if m else rpc
            m=re.search(r'\b(get|post|put|delete|patch)\s*[:=]\s*"([^"]+)"',l)
            if m and svc: R.append((m[1].upper(),re.sub(r'\{[^}]*\}','{}',m[2]),f'{svc}/{rpc}',f'{f}:{i+1}'))
    for i,l in enumerate(open(d+'/server/server.go')):
        m=re.search(r'mux\.Handle(?:Func)?\("([^"]+)",\s*(.+)\)$',l)
        if m: R.append(('ANY',m[1],m[2][:40],f'server/server.go:{i+1}'))
    return R
def norm(u):
    u=u.split('?')[0].split('#')[0];u=re.sub(r'^(\{\})+(?=/)','',re.sub(r'/+','/',u));return re.sub(r'(\{\})+$','{}',u)
def fit(c,r):
    a,b=c.strip('/').split('/'),r.strip('/').split('/')
    if len(a)!=len(b): return 0
    s=2
    for x,y in zip(a,b):
        if x==y: continue
        if '{}' in y: continue
        if '{}' in x: s=1;continue
        return 0
    return s
for name,routes in(('prom',prom()),('argo',argo())):
    D=json.load(open(name+'.json'));U=C.OrderedDict()
    for x in D: U.setdefault((x['at'],x['method'],norm(x['url'])),x)
    # base set at start-up gives the same calls again: keep one per place and method
    G=C.Counter();ex=C.defaultdict(list);links=[];S=C.Counter()
    for (at,m,u),x in U.items():
        if not u.startswith('/') : k='path not known';ex[k].append((m,x['url'],at));G[k]+=1;continue
        c=[(fit(u,r[1]),r) for r in routes if (m==r[0] or r[0]=='ANY' or m=='?') and fit(u,r[1])]
        best=[r for s,r in c if s==2]
        lit=[r for r in best if '{}' not in r[1]] ; best=lit if lit and '{}' not in u else best
        if best:
            hs={r[2] for r in best};k='one handler' if len(hs)==1 else 'several handlers';links.append((x['in'],at,m,u,sorted(hs),best[0][3]))
        elif c: k='only possible'
        elif u.count('{}') and u.endswith('{}') and any(fit(u[:-2],r[1]) for r in routes): k='one handler, path then unknown text';
        else: k='no route'
        G[k]+=1
        if k!='one handler': ex[k].append((m,u,at,x['in'],[r[1] for _,r in c][:3]))
    print('==',name,'routes',len(routes),'client calls (place, method, path)',len(U),'places',len({k[0] for k in U}),dict(G))
    for k in ex:
        print('  ',k);[print('      ',e) for e in ex[k][:9]]
    json.dump(links,open(name+'-links.json','w'),indent=0);hit={h for l in links for h in l[4]};print('   handlers reached',len(hit),'of',len({r[2] for r in routes}))
