import os,json,subprocess,sys,collections,re,time
# How much less a `main` reaches if a step into a package that its program does not import is dropped.
# python3 -I ctx.py <checkout> <lines of the Go reader> <module folder>...
def go(root,lines,mods):
    root=os.path.abspath(root); repo=os.path.basename(root); out,into=collections.defaultdict(list),0
    names=set()
    for l in open(lines):
        o=json.loads(l)
        if "hole" in o or "read" in o or "call" in o or "group" in o or "apart" in o: continue
        if "name" in o: names.add(o["name"]); continue
        if o["rel"] in("uses","can-be"): out[o["from"]].append(o["to"])
        elif o["rel"]=="sends": out[o["from"]].append("op "+o["to"])
        elif o["rel"]=="serves": out["op "+o["to"]].append(o["from"])
    deps={}
    t=time.time()
    for m in mods:
        r=subprocess.run(["go","list","-e","-deps","-f","{{if not .Standard}}{{.Dir}}{{end}}|{{.Name}}|{{if not .Standard}}{{join .Deps \" \"}}{{end}}|{{.ImportPath}}","./..."],cwd=f"{root}/{m}",capture_output=True,text=True).stdout
        dirs={};rows=[]
        for l in r.split("\n"):
            p=l.split("|")
            if len(p)<4: continue
            if p[0].startswith(root): dirs[p[3]]=p[0][len(root)+1:] or p[3].split("/")[-1]
            rows.append(p)
        for p in rows:
            if p[1]=="main" and p[3] in dirs: deps[dirs[p[3]]]={dirs[x] for x in p[2].split() if x in dirs}|{dirs[p[3]]}
    tl=time.time()-t
    folder=lambda n: None if n.startswith("op ") else n
    def pk(n):
        i=n.rfind("/"); j=n.find(".",i+1); return n[:j]
    alld=set(d for v in deps.values() for d in v)|{pk(n) for n in names}
    rows=[];t=time.time()
    for m,ds in deps.items():
        s=m+".main"
        if s not in names: continue
        for flt in(False,True):
            seen={s};todo=[s]
            while todo:
                n=todo.pop()
                for x in out.get(n,[]):
                    if x in seen: continue
                    # an operation crosses to another program: from there the other program's packages count, so no filter behind it
                    if flt and not x.startswith("op ") and x in names and pk(x) not in ds: continue
                    if flt and x.startswith("op "): continue
                    if not flt and x.startswith("op "): continue
                    seen.add(x);todo.append(x)
            if flt: b=len([x for x in seen if x in names])
            else: a=len([x for x in seen if x in names])
        rows.append((m,a,b))
    print(repo,"mains",len(rows),"go list %.1fs walks %.2fs"%(tl,time.time()-t))
    for r in sorted(rows,key=lambda r:r[2]-r[1])[:12]: print("  ",r)
    print("   sum",sum(r[1] for r in rows),"->",sum(r[2] for r in rows))
go(sys.argv[1],sys.argv[2],sys.argv[3:])
