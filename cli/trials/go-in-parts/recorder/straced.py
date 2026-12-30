# strace log -> set of questions to the disk with answers: opened / exists / missing / directories listed
import re,sys,os,collections
cwd=sys.argv[2]; q={}
fdr=re.compile(r'(openat|open|newfstatat|stat|lstat|access|faccessat2?|readlinkat|readlink|statx|execve|chdir)\((?:AT_FDCWD(?:<[^>]*>)?, |(\d+)(?:<([^>]*)>)?, )?"([^"]*)"(.*)')
cur={}
pend={}
for l in open(sys.argv[1],errors="replace"):
    m=re.match(r'(\d+)\s+(.*)',l); pid,rest=m.groups() if m else ("0",l)
    if "<unfinished ...>" in rest: pend[pid]=rest.replace("<unfinished ...>","").rstrip(); continue
    r=re.match(r'<\.\.\. \w+ resumed>(.*)',rest)
    if r: rest=pend.pop(pid,"")+r.group(1)
    m=fdr.search(rest)
    if not m: continue
    call,_,base,p,tail=m.groups(); ok=not re.search(r'= -1 ',tail)
    p=os.path.normpath(os.path.join(base or cur.get(pid,cwd),p)) if not p.startswith("/") else os.path.normpath(p)
    if call=="chdir" and ok: cur[pid]=p; continue
    wr="O_WRONLY" in tail or "O_CREAT" in tail
    k="write" if wr else "missing" if not ok else "dir" if "O_DIRECTORY" in tail or (call.startswith("open") and os.path.isdir(p)) else "read" if call.startswith("open") else "stat"
    q.setdefault(p,set()).add(k)
c=collections.Counter()
grp=lambda p:"repo" if p.startswith(cwd) else "modcache" if "/pkg/mod" in p else "gocache" if "go-build" in p or "/tmp/" in p and "go" in p.split("/")[-1] else "goroot" if "/usr/local/go" in p or "toolchain" in p else "proc/sys/lib" if re.match(r'/(proc|sys|lib|etc|dev|usr)',p) else "other"
for p,ks in q.items():
    for k in ks:c[(grp(p),k)]+=1
for k,v in sorted(c.items()):print(k,v)
for p,ks in sorted(q.items()):
    if grp(p)=="other" and len(sys.argv)<4:print("  other",ks,p)
if len(sys.argv)>3: open(sys.argv[3],"w").write("".join(f"{p}\t{','.join(sorted(k))}\n" for p,k in sorted(q.items())))
