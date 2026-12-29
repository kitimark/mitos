"""Users at the level of declarations, from the constants that truth.lean dumped, and from the .ilean files of the build."""
import json, re, glob, collections, functools
O='/tmp/claude-0/s/454364024775/scratchpad/out2/ol/'
W='/tmp/claude-0/s/454364024775/scratchpad/w/ol/'
rows=[json.loads(l) for l in open(O+'env.jsonl')]
seen={r['module'] for r in rows}
rows+=[r for r in map(json.loads,open(O+'envtest.jsonl')) if r['module'] not in seen]
byname={}
for r in rows: byname.setdefault(r['name'],r)
file=lambda m:'cli/'+m.replace('.','/')+'.lean'
pub={}; anymod={}
for r in rows:
    pub[(r['module'],r['user'])]=r
    if not r['private']: anymod[r['user']]=r
fields={f"{r['name']}.{f}":r['name'] for r in rows for f in r['fields']}
def part_of_type(r):
    """constructor or field, that is written inside of a structure or inductive type"""
    return r['kind']=='ctor' or r['name'] in fields
@functools.lru_cache(None)
def owner(name):
    """the declaration that a constant belongs to: itself, or the longest prefix that has a place in the source"""
    r=byname.get(name)
    if r is None:
        # a field without a constant (Expr.proj) or a library name
        return fields.get(name)
    if r['range'] and not part_of_type(r): return r['name']
    ps=r['user'].split('.')
    for n in range(len(ps)-1,0,-1):
        # Lean can make a helper such as `f.eq_1` in another file than `f`
        k='.'.join(ps[:n]); q=pub.get((r['module'],k)) or anymod.get(k)
        if q and q['range'] and not part_of_type(q): return q['name']
    return r['name']
@functools.lru_cache(None)
def whole(name):
    """the outermost declaration around it: a function after `where` counts for its function"""
    r=byname[owner(name)]; ps=r['user'].split('.')
    for n in range(1,len(ps)):
        q=pub.get((r['module'],'.'.join(ps[:n])))
        if q and q['range'] and not part_of_type(q) and q['kind']!='inductive' and q['range'][0]<=r['range'][0] and r['range'][1]<=q['range'][1]: return q['name']
    return r['name']
SHARED=re.compile(r'\.(match_\d+(_\d+)*|_proof_\d+(_\d+)*|_simp_\d+(_\d+)*|_sparseCasesOn_\d+)(\.|$)')
members=collections.defaultdict(list)
for r in rows: members[owner(r['name'])].append(r['name'])
def refs(u):
    """raw constants of the project that the declaration u has in its type or value (helpers folded in) -> where"""
    out={}; todo=[(m,None) for m in members[u]]; done=set()
    while todo:
        m,w0=todo.pop()
        if (m,w0) in done: continue
        done.add((m,w0)); r=byname[m]
        for w in ('type','value'):
            for c in r[w]:
                if c in byname or c in fields:
                    if SHARED.search(byname[c]['user'] if c in byname else c) and owner(c)!=u: todo.append((c,w0 or w))
                    elif c in byname or c in fields: out.setdefault(c,set()).add(w0 or w)
    return out
decls=[n for n,ms in members.items() if n in byname and byname[n]['range']]
REFS={u:refs(u) for u in decls}
users=collections.defaultdict(set)      # owner -> owners
rawusers=collections.defaultdict(set)   # raw constant or field -> owners
for u,rs in REFS.items():
    for c in rs:
        rawusers[c].add(u)
        if owner(c)!=u: users[owner(c)].add(u)
def reach(starts, up, stop=lambda x:False):
    s=set(starts); t=list(starts)
    while t:
        x=t.pop()
        for y in up.get(x,()):
            if y not in s: s.add(y); t.append(y)
    return s
def show(n):
    r=byname[n]; 
    return f"{r['user']}  {file(r['module'])}:{r['range'][2] if r['range'] else '?'}  [{('instance ' if r['inst'] else '')}{r['kind']}{', private' if r['private'] else ''}]"
def find(user): return [r['name'] for r in rows if r['user']==user]
# The references that the elaborator wrote down: (module, line, col, target name, parent declaration or '')
SRC=[]
for f in glob.glob(W+'cli/.lake/build/lib/lean/**/*.ilean',recursive=True):
    d=json.load(open(f)); a=d['references']
    for i in range(0,len(a),2):
        k=a[i]
        if k[0]=='c' or len(k)>=3:
            for u in a[i+1]['usages']: SRC.append((d['module'],u[0]+1,u[1],k[-1] if isinstance(k[-1],str) else str(k),u[4] if len(u)>4 else '', k[1]))
# The kernel graph itself, constant to constant. Used for "directly or through others".
RAWUP=collections.defaultdict(set); RAWDOWN=collections.defaultdict(set)
for r in rows:
    ds=set(r['type'])|set(r['value'])
    if r['implBy']: ds.add(r['implBy'])
    for s in ('._unsafe_rec','._mutual','._unary'):
        if r['name']+s in byname: ds.add(r['name']+s)
    p='_private.'+r['module']+'.0.'+r['user']+'._unsafe_rec'
    if p in byname: ds.add(p)
    for d in ds:
        if d in byname and d!=r['name']: RAWUP[d].add(r['name']); RAWDOWN[r['name']].add(d)
def restson(name, tests=False):
    s=reach([m for m in [name]],RAWUP); out={owner(x) for x in s}-{name}
    return {x for x in out if tests or not byname[x]['module'].startswith('CliTest')}
def order(ns): return sorted(ns,key=lambda u:(byname[u]['module'],byname[u]['range'] or [0]))
