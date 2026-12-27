#!/usr/bin/env python3
"""Runs `mitos trace` on each production call: trace_today.py <compiler.tsv> <checkout> <snapshot.jsonl>"""
import sys,subprocess,concurrent.futures as F,collections
W='mitos'
c=[l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l[0]!='#']
c=[x for x in c if '.pb.' not in x[0] and not x[0].startswith('test/')]
def t(x):
    b=open(sys.argv[2]+'/'+x[0],'rb').read().split(b'\n'); o=sum(len(l)+1 for l in b[:int(x[1])-1])+int(x[2])-1
    r=subprocess.run([W,'trace','--snapshot',sys.argv[3],'--repo','argo-cd','--path',x[0],'--byte',str(o)],text=True,capture_output=True)
    return x,r.stdout+r.stderr
with F.ThreadPoolExecutor(3) as p: rs=list(p.map(t,c))
n=collections.Counter('no call read' if 'No gRPC call that Mitos reads' in o else 'call read' for _,o in rs)
print(len(rs),n, sum(len(o) for _,o in rs)//len(rs),'bytes avg')
for x,o in rs:
    if 'No gRPC call that Mitos reads' not in o: print(x,'\n'.join(o.split('\n')[4:12]))
