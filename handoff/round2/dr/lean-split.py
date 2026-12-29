# lean-split.py <folder> <table> <out>: move each command of the Lean reader, with its comment, to the file that the table names.
import re,sys,os,collections
src,table,out=sys.argv[1:4]
to={};order=[]
for l in open(table):
    f,ns=l.split(':');order.append(f)
    for n in ns.split(): to[n]=f
START=re.compile(r'(/--|/-!|@\[|set_option|open |import |(unsafe |partial |private )*(def|structure|abbrev|opaque|elab|inductive|theorem)\b)')
NAME=re.compile(r'(?:unsafe |partial |private )*(?:def|structure|abbrev|opaque|inductive|theorem) (\S+)|elab "(\w+)"')
blocks=[]
for f in ('Files.lean','Main.lean'):
    cur=[];blk=[]
    for l in open(os.path.join(src,f)).read().split('\n'):
        prev_doc=bool(cur) and all(True for _ in [0]) and (cur[0].startswith(('/--','@[')) and not any(NAME.search(x) and not x.startswith((' ','/--')) for x in cur))
        if START.match(l) and not prev_doc and cur: blk.append(cur);cur=[]
        cur.append(l)
    blk.append(cur);blocks+=[(f,b) for b in blk]
used=set();texts=collections.OrderedDict((f,[]) for f in order);head={}
pending=[]
for f,b in blocks:
    t='\n'.join(b).strip('\n')
    if t.startswith('import ') or t.startswith('set_option autoImplicit') or t=='open Lean': continue
    if t.startswith('/-!'):
        if t.startswith('/-!\n# '): head['Built' if f=='Files.lean' else 'Main']=t
        elif 'When a name acts' in t: head['Acts']=t
        elif 'What Lean unfolds' in t: head['Unfolds']=t
        else: pending.append(t)
        continue
    m=next(NAME.search(x) for x in b if NAME.search(x) and not x.startswith((' ','/--')))
    n=m.group(1) or m.group(2)
    if n not in to: sys.exit('no file for '+n)
    used.add(n);texts[to[n]]+=pending+[t];pending=[]
print('not found:',set(to)-used)
imports=dict(l.strip().split(':') for l in open(table.replace('.txt','-imports.txt'))) if os.path.exists(table.replace('.txt','-imports.txt')) else {}
docs=eval(open(table.replace('.txt','-docs.py')).read()) if os.path.exists(table.replace('.txt','-docs.py')) else {}
for f in order:
    h='\n'.join('import '+i for i in imports.get(f,'Lean').split())
    d=head.get(f) or docs.get(f)
    body='\n\n'.join(texts[f])
    s=h+'\n\n'+(d+'\n\n' if d else '')+'set_option autoImplicit false\n\nopen Lean\n\n'+body+'\n'
    open(os.path.join(out,f+'.lean'),'w').write(s)
