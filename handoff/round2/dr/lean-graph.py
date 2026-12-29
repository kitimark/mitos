import json,re,collections,sys
S=sys.argv[1]
to={}
order=[]
for l in open(S+'/lean-split.txt'):
    f,ns=l.split(':');order.append(f)
    for n in ns.split(): to[n]=f
e=collections.defaultdict(lambda: collections.defaultdict(set))
unk=set()
for l in open(S+'/tmp/lr.out'):
    j=json.loads(l)
    if 'from' in j and 'to' in j and 'hole' not in j and j['rel'] in('states','computes','proves','names'):
        def g(n):
            p=n.split('.')
            for k in (n,'.'.join(p[:2]),p[0]):
                if k in to: return to[k]
            unk.add(n)
        a,b=g(j['from']),g(j['to'])
        if a and b and a!=b: e[a][b].add((j['from'],j['to']))
print('unknown',unk)
for a in order:
    print(a,'->',{b:len(v) if order.index(b)<order.index(a) else sorted(v) for b,v in e[a].items()})
