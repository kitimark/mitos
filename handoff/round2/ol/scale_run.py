"""Ask mitos about every declaration of cli/Mitos, cli/Cli and cli/Main.lean. All of them, so there is no sample and no seed."""
import subprocess, time, json, sys
from lib import *
M=W+'cli/.lake/build/bin/mitos'
todo=[n for n in order(decls) if not byname[n]['module'].startswith('CliTest')]
out=open('scale_raw.jsonl','w'); print(len(todo))
for n in todo:
    rec={'decl':n,'user':byname[n]['user']}
    for key,extra in (('all',[]),('cli',['--in','cli'])):
        t=time.time(); p=subprocess.run([M,'uses',rec['user'],'--json','--all']+extra,cwd=W,capture_output=True,text=True)
        rec[key]={'code':p.returncode,'s':time.time()-t,'bytes':len(p.stdout.encode()),'out':p.stdout if key=='cli' or p.returncode!=3 else json.dumps({k:v for k,v in json.loads(p.stdout).items() if k!='open_because'}|{'n_open':len(json.loads(p.stdout)['open_because'])}),'err':p.stderr[-2000:]}
    t=time.time(); p=subprocess.run([M,'uses',rec['user'],'--all'],cwd=W,capture_output=True,text=True); rec['text']={'code':p.returncode,'s':time.time()-t,'bytes':len(p.stdout.encode())}
    out.write(json.dumps(rec)+'\n'); out.flush()
