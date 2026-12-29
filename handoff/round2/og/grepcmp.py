import json,re,statistics as st,collections
from scale import *
SRC='/tmp/claude-0/s/454364024775/scratchpad/w/og/'
# a tokenizer good enough to see whether a word on a line stands in a comment or string: remove strings, then comments
cache={}
def code_only(lang,path):
    if path in cache: return cache[path]
    s=open(SRC+path).read(); out=[];i=0;n=len(s)
    # keep template literals in ts as code: a use can be in ${}
    while i<n:
        c=s[i]
        if s.startswith('//',i):
            j=s.find('\n',i); j=n if j<0 else j; i=j; continue
        if s.startswith('/*',i):
            j=s.find('*/',i)+2; out.append('\n'*s.count('\n',i,j)); i=j; continue
        if c in '"' or (c=="'" ) or (c=='`' and lang=='go'):
            j=i+1
            while j<n and s[j]!=c and not (s[j]=='\n' and c!='`'):
                j+=2 if s[j]=='\\' and c!='`' else 1
            out.append('""'+'\n'*s.count('\n',i,j)); i=j+1; continue
        out.append(c); i+=1
    cache[path]=''.join(out).split('\n'); return cache[path]
tot={}
for lang in 'go','ts':
    c=collections.Counter(); missed=[]; per=[]; fb=[]; wf=0
    for r in [r for r in R if r['lang']==lang]:
        t=truth[(lang,r['name'])]; last=r['name'].split('.')[-1]
        real={u['at'] for u in t['uses'] if u['kind']!='import'}; imp={u['at'] for u in t['uses'] if u['kind']=='import'}
        g=set()
        lines=[l for l in r['grep'].split('\n') if l]
        for l in lines:
            f,no,txt=l.split(':',2); at=f.split('/')[-1]+':'+no
            if not re.search(r'\.(go|ts)$',f): c['other file']+=1; continue
            g.add(at)
            if at in real: c['use']+=1
            elif at==t['at']: c['definition']+=1
            elif at in imp: c['import']+=1
            elif not re.search(r'(?<![\w])'+re.escape(last)+r'(?!\w)',code_only(lang,f)[int(no)-1]): c['only in comment or string']+=1
            else: c['another thing of that name']+=1
        missed+=[(r['name'],u) for u in real-g]
        bad=len(lines)-len(g&real); per.append(bad); fb.append(len(r['grep'].encode())); wf+= bad-(t['at'] in g)-len((imp-real)&g)>0
        c['lines']+=len(lines); c['usesites']+=len(real)
    print(lang,dict(c),'missed',missed,'false median',st.median(per),'max',max(per),'targets with a false line beyond definition/import',wf,'bytes median',st.median(fb),'sum',sum(fb))
    for m in 'whole','inn': print('   mitos bytes',m,st.median([r[m]['bytes'] for r in R if r['lang']==lang]),sum(r[m]['bytes'] for r in R if r['lang']==lang))
    w=sorted([(len([l for l in r['grep'].split('\n') if l]),r['name'],one(r,'inn')['want']) for r in R if r['lang']==lang],reverse=True)[:8]; print('  worst',w)
c=collections.Counter()
for r in R:
    if r['lang']=='ts':
        x=one(r,'whole'); w=[y for y in x['why']]
        c['go word']+=any('has the word' in y for y in w)
print(c)
