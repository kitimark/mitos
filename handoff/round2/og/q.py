import json,collections
D=json.load(open('go.json')); F={(f['Name']):f for f in D['Funcs']}
def users(n):
    m=collections.OrderedDict()
    for u in F[n]['Uses']: m.setdefault(u['User'],[]).append(f"{u['At']} {u['Kind']} d{u['Closure']}")
    return m
def show(n):
    print('##',n,F[n]['File'],F[n]['Line'])
    for k,v in users(n).items(): print('  ',k,v)
def reach(g,s):
    seen={};q=[s];par={s:None};
    while q:
        x=q.pop(0)
        for y in g.get(x,[]):
            if y not in par and not y.startswith('LIB'): par[y]=x;q.append(y)
    return par
use=collections.defaultdict(list)
for f in D['Funcs']:
    for u in f['Uses']:
        if f['Name'] not in use[u['User']]: use[u['User']].append(f['Name'])
def path(g,a,b):
    p=reach(g,a)
    if b not in p: return None
    r=[b]
    while p[r[0]]: r.insert(0,p[r[0]])
    return r
if __name__=='__main__':
    print('ifaces',D['Ifaces'], len(F), len(D['Funcs']))
    for n in ['reader.hole','values.hole','fits','library.fits','reader.each','values.solve','values.hub']: show(n)
    print('G3'); 
    for f in D['Fields']:
        if f['Field']=='reader.dynamic': print('  ',f)
    print('G4')
    for nm,g in dict(uses=use,static=D['Static'],cha=D['CHA'],vta=D['VTA'],rta=D['RTA']).items():
        r=reach(g,'values.solve'); r.pop('values.solve'); print(nm,len(r),sorted(r))
    print('G5')
    for nm,g in dict(uses=use,static=D['Static'],cha=D['CHA'],vta=D['VTA'],rta=D['RTA']).items():
        print(nm,path(g,'reader.registrations','values.hub'),path(g,'reader.brokenHoles','reader.emit'), path(g,'reader.registrations','values.solve'))
    print('G7')
    for h in D['Handed']:
        if h['to'] in('reader.each',): print('  ',h)
    print('fine each',{k:v for k,v in D['Fine'].items() if k.startswith('reader.each|')})
    print('G8',[n for n in F if not F[n]['Uses']])
    r=reach(use,'main'); r2=reach(D['RTA'],'main'); r2.update(reach(D['RTA'],'init')); r3=reach(D['VTA'],'main')
    ini=[x for x in use if x.startswith('var ')]
    print('vars',ini, [use[x] for x in ini])
    print(' not reachable uses',[n for n in F if n not in r],'rta',[n for n in F if n not in r2],'vta',[n for n in F if n not in r3])
    print('only self',[n for n in F if F[n]['Uses'] and all(u['User']==n for u in F[n]['Uses'])])
    print('G9'); by=collections.defaultdict(list)
    for n in use['reader.registrations']: by[F[n]['File']].append(n+':'+','.join(u['At'].split(':')[1] for u in F[n]['Uses'] if u['User']=='reader.registrations'))
    for k,v in by.items(): print('  ',k,v)
