# record: gokey.py rec <root> <list> ; check: gokey.py chk <list>. The questions of the Go reader to the disk, from strace.
import sys,os,subprocess,hashlib,time
S=os.environ["TRIAL"]; H=os.path.dirname(os.path.abspath(__file__))
h=lambda b:hashlib.sha1(b).hexdigest()[:10]
ENV=lambda root:h(subprocess.run(["go","env"],cwd=root,capture_output=True).stdout.replace(b"\n",b"\n")) 
def goenv(root):
    o=subprocess.run(["go","env"],cwd=root,capture_output=True,text=True).stdout
    return h("\n".join(l for l in o.split("\n") if not l.startswith(("GOGCCFLAGS","GOTELEMETRY"))).encode())
def ans(k,p):
    try:
        if k=="read": return h(open(p,"rb").read())
        if k=="dir": return h("\n".join(sorted(e.name+("/" if e.is_dir(follow_symlinks=False) else "@" if e.is_symlink() else "") for e in os.scandir(p))).encode())
        s=os.stat(p); return "d" if os.path.isdir(p) else "f"
    except OSError: return "-"
if sys.argv[1]=="rec":
    root,out=sys.argv[2:4]
    r=subprocess.run(["strace","-f","-y","-o",out+".st","-e","trace=%file,chdir",S+"/proto/reader-base",root],capture_output=True); open(out+".out","wb").write(r.stdout)
    subprocess.run(["python3",H+"/straced.py",out+".st",root,out+".raw"],capture_output=True)
    skip=("/proc","/sys","/dev","/lib","/usr","/etc","/bin","/sbin","/opt","/nix",os.path.expanduser("~/go/pkg/mod/"),os.path.expanduser("~/.cache"),os.path.expanduser("~/.config/go/telemetry"),os.path.expanduser("~/.bun"),os.path.expanduser("~/.cargo"),os.path.expanduser("~/.local/bin"),os.path.expanduser("~/.claude"),"/tmp/go-","/tmp/gopackages")
    with open(out,"w") as f:
        f.write(f"env\t{root}\t{goenv(root)}\n")
        for l in open(out+".raw"):
            p,ks=l.rstrip("\n").split("\t"); 
            if p.startswith(skip) or "/.git/" in p+"/": continue
            for k in ks.split(","):
                if k!="write": f.write(f"{k}\t{p}\t{ans(k,p)}\n")
else:
    t=time.time(); bad=[];n=0
    for l in open(sys.argv[2]):
        k,p,v=l.rstrip("\n").split("\t"); n+=1
        now=goenv(p) if k=="env" else ans(k,p)
        if now!=v: bad.append(f"{k} {os.path.basename(p)}")
    print(f"questions {n} {1000*(time.time()-t):.0f}ms changed {len(bad)} {bad[:3]}"); sys.exit(bool(bad))
