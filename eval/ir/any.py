import sys,collections
to={}; 
for l in open(sys.argv[1]):
    x=l.rstrip('\n').split('\t'); to.setdefault(x[0],[]).extend(y for y in x[1:] if y)
back=collections.defaultdict(list)
for a in to:
    for b in to[a]: back[b].append(a)
roots=[a for a in to if not any(x in to for x in back[a])]
def reach(r):
    seen={r}; q=[r]
    while q:
        for y in to.get(q.pop(),[]):
            if y not in seen: seen.add(y); q.append(y)
    return seen
R=[(len(reach(r)),r) for r in roots]
print(len(to),'dark places,',len(roots),'roots')
for n,r in sorted(R,reverse=True)[:int(sys.argv[2])]: print(n,r,'->',to[r][:3])
