from lib import *
notest=lambda s:{x for x in s if not byname[x]['module'].startswith('CliTest')}
print('== L6')
f='Mitos.Query.skip'
for t in [f,'Mitos.Query.mk']:
    print(t); 
    for u in order(rawusers[t]): print('   ',show(u),REFS[u][t])
    print('    src',sorted({(s[0],s[1],s[4]) for s in SRC if s[3]==t}))
print('  all of Query', [byname[x]['user'] for x in order(users['Mitos.Query'])])
print('  mk-like',[(byname[u]['user'],[c for c in rs if c.startswith('Mitos.Query.') and owner(c)=='Mitos.Query' and c not in(f,'Mitos.Query.mk')]) for u,rs in REFS.items() if any(owner(c)=='Mitos.Query' and c not in ('Mitos.Query',f,'Mitos.Query.mk') for c in rs)])
print('== L7')
for n in byname:
    if 'instDecidable' in n and 'Takes' in n and owner(n)==n:
        print(show(n)); 
        for u in order(users[n]): print('   ',show(u))
        print('  indirect',[byname[x]['user'] for x in order(restson(n))])
print('== L8')
for q in 'alike clean below many defaultBase changed'.split():
    n='Cli.'+q; us=users[n]
    print(q, 'files:',sorted({file(byname[u]['module']) for u in us}))
    for u in order(us): print('     ',show(u))
    print('   src',sorted({(s[0],s[1],s[4]) for s in SRC if s[3]==n}))
print('== L12')
a=find('Mitos.Accounted')[0]; s=restson(a)
for u in order(s): print('   ','*' if u in users[a] else ' ',show(u))
