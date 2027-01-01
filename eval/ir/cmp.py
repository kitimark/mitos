import sys,collections
o=collections.defaultdict(dict); h=collections.defaultdict(list)
for l in open(sys.argv[1]):
    x=l.rstrip('\n').split('\t')
    if len(x)<3: continue # the rest of a text with two lines
    a,b,w=x[:3]
    if b=='?': h[a].append(w)
    else: o[a][b]=w
# A function that only Go makes hands the call on: the compiler shows none of it.
def made(b): return b.endswith((' (by its field)',' bound',' method'))
for a in list(o):
    todo=[b for b in o[a] if made(b)]; seen=set(todo)
    while todo:
        for c in o.get(todo.pop(),{}):
            o[a].setdefault(c,'handed on')
            if made(c) and c not in seen: seen.add(c); todo.append(c)
# What a library got leads on through its boxes: a question follows them too.
memo={}
def boxed(a):
    if a in memo: return memo[a]
    seen=set(); todo=[b for b in o.get(a,{}) if b.endswith(' box')]
    while todo:
        b=todo.pop()
        if b in seen: continue
        seen.add(b)
        for c in o.get(b,{}):
            if c.endswith(' box'): todo.append(c)
            else: seen.add(c)
    memo[a]=seen; return seen
v=[l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
c=collections.Counter(); miss=[]; seen=set()
for a,b,how,at in v:
    if (a,b) in seen: continue
    seen.add((a,b))
    k='found' if b in o.get(a,{}) else 'open' if a in h else 'box' if b in boxed(a) else 'MISSING'
    c[how,k]+=1
    if k=='MISSING': miss.append((a,b,how,at))
print(dict(c)); print('functions open',len(h),'of',len(set(o)|set(h)))
r=collections.Counter()
for a,ws in h.items():
    r[' '.join(sorted({('calls unknown' if 'calls something' in w else 'gives library unknown' if 'gives a lib' in w else 'no code' if 'no code' in w else 'wild') for w in ws}))]+=1
print(r)
for m in miss[:int(sys.argv[3]) if len(sys.argv)>3 else 15]: print('  ',*m)
direct=sum(1 for a in o for b,w in o[a].items() if w!='a library gets it' and any(1 for _ in [0]))
