import sys,collections
o=collections.defaultdict(dict); h=collections.defaultdict(list)
for l in open(sys.argv[1]):
    a,b,w=l.rstrip('\n').split('\t')
    if b=='?': h[a].append(w)
    else: o[a][b]=w
v=[l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
c=collections.Counter(); miss=[]; seen=set()
for a,b,how,at in v:
    if (a,b) in seen: continue
    seen.add((a,b))
    k='found' if b in o.get(a,{}) else 'open' if a in h else 'MISSING'
    c[how,k]+=1
    if k=='MISSING': miss.append((a,b,how,at))
print(dict(c)); print('functions open',len(h),'of',len(set(o)|set(h)))
r=collections.Counter()
for a,ws in h.items():
    r[' '.join(sorted({('calls unknown' if 'calls something' in w else 'gives library unknown' if 'gives a lib' in w else 'no code' if 'no code' in w else 'wild') for w in ws}))]+=1
print(r)
for m in miss[:int(sys.argv[3]) if len(sys.argv)>3 else 15]: print('  ',*m)
direct=sum(1 for a in o for b,w in o[a].items() if w!='a library gets it' and any(1 for _ in [0]))
