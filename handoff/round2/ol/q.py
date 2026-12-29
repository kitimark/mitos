from lib import *
notest=lambda s:{x for x in s if not byname[x]['module'].startswith('CliTest')}
g=find('Cli.globMatch')[0]
s=restson(g); s2=notest(reach([g],users))-{g}
print('L3',len(s),len(s2), 'only raw',s-s2,'only owner',s2-s,'theorems',[x for x in s if byname[x]['kind']=='theorem'])
d=notest(users[g])
for u in order(s): print('  ','*' if u in d else ' ',show(u), '' if whole(u)==u else 'inside '+whole(u))
print('whole:',len({whole(x) for x in s}-{g}))
w=find('Cli.wired')[0]; print('L4', show(w)) 
for c,ws in sorted(REFS[w].items()):
    if owner(c)!=w or c==w: print('  ',c,'->',owner(c),byname[owner(c)]['kind'],ws)
print('src',sorted({(x[1],x[3]) for x in SRC if x[4].startswith('Cli.wired') and x[5].split('.')[0] in('Cli','Mitos')}))
print('members',members[w],[n for n in byname if n.startswith('Cli.wired.')])
sh=find('Cli.sh')[0]; 
import collections as C
def path(a,b,down):
    prev={a:None}; t=C.deque([a])
    while t:
        x=t.popleft()
        if x==b: break
        for y in sorted(down.get(x,())):
            if y not in prev: prev[y]=x; t.append(y)
    if b not in prev: return None
    p=[b]
    while prev[p[-1]]: p.append(prev[p[-1]])
    return p[::-1]
DOWN=C.defaultdict(set)
for k,v in users.items():
    for u in v: DOWN[u].add(k)
for q in ['Cli.strictOf','Cli.Reply.plan','Cli.usesOf']:
    n=find(q)[0]; print('L5',show(n),path(n,sh,RAWDOWN),'| owner level',path(n,sh,DOWN),'reach size',len(reach([n],RAWDOWN)))
    # any process at all
    al=reach([n],RAWDOWN); print('   process consts:',[(x,c) for x in al for c in byname[x]['type']+byname[x]['value'] if 'IO.Process' in c][:4])
