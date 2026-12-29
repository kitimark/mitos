"""The naive way: `grep -rnw <last part> cli/`, as asked, and the same without the build folder."""
import subprocess, time, json
from lib import *
import random
out=open('grep_raw.jsonl','w')
# The build folder makes one grep slow, so only 30 of them read it (seed 20261229).
SAMPLE=set(random.Random(20261229).sample([n for n in order(decls) if not byname[n]['module'].startswith('CliTest')],30))
for n in order(decls):
    if byname[n]['module'].startswith('CliTest'): continue
    w=byname[n]['user'].split('.')[-1]; rec={'decl':n,'word':w}
    for k,x in(('src',['--exclude-dir=.lake']),)+((('all',[]),) if n in SAMPLE else ()):
        t=time.time(); p=subprocess.run(['grep','-rnw']+x+['--',w,'cli/'],cwd=W,capture_output=True)
        rec[k]={'s':time.time()-t,'bytes':len(p.stdout),'lines':p.stdout.count(b'\n')}
        if k=='src': rec['hits']=[l.split(':',2)[:2] for l in p.stdout.decode(errors='replace').splitlines() if l.count(':')>=2]
    out.write(json.dumps(rec)+'\n'); out.flush()
