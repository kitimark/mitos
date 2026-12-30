"""Drops one entry of the solution, 150 times, and counts how often the checker refuses. python3 drop.py <facts> <flow>"""
import sys,random,subprocess,os
f,flow=sys.argv[1:3]; L=open(f).read().split('\n'); random.seed(1)
S=[(i,k) for i,l in enumerate(L) if l.startswith('S ') for k in range(2,len(l.split()))]
n=min(150,len(S)); ref=0; surv=[]
for i,k in random.sample(S,n):
    M=L[:]; w=M[i].split(); d=w.pop(k); M[i]=' '.join(w)
    p=f+'.drop'; open(p,'w').write('\n'.join(M).rstrip()+'\n')
    r=subprocess.run([flow,p],capture_output=True,text=True)
    if r.returncode==1 and 'REFUSED' in r.stdout: ref+=1
    else: surv.append((w[1],d,(r.stdout+r.stderr)[-90:]))
print(os.path.basename(f),'dropped one entry:',n,'refused:',ref,surv[:3])
E=[l for l in L if l.startswith('K ')]; has={l.split()[1] for l in L if l.startswith('S ')}
name={l.split()[1]:l.split(' ',2)[2] for l in L if l.startswith('L ')}
e=[name[l.split()[1]] or '(local)' for l in E if l.split()[1] not in has]
from collections import Counter
print('  calls of a place with nothing in it:',len(e),'of',len(E),Counter(e).most_common(7))
os.remove(f+'.drop')
