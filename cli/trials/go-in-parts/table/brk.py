import subprocess,random,os,shutil,re
random.seed(1); L=os.path.dirname(os.path.abspath(__file__))+'/lean/.lake/build/bin/loader'; os.chdir(os.environ['TRIAL']+'/fmt'); os.makedirs('brk',exist_ok=True); src='out/raft.go'
ext={'jsonl':'.jsonl','gz':'.jsonl.gz','mtf':'.mtf','fix':'.fix','msgpack':'.msgpack','sqlite':'.sqlite','region':'.region'}
def run(k):
    try: r=subprocess.run([L,'brk/x','go',k],capture_output=True,text=True,timeout=10)
    except subprocess.TimeoutExpired: return 'crash'
    if r.returncode<0 or r.returncode>=128: return 'crash'
    if r.returncode: return 'refused'
    return re.sub(r'.*\t','',r.stdout.strip())
for k,e in ext.items():
    b=open(src+e,'rb').read(); open('brk/x'+e,'wb').write(b); good=run(k)
    def tally(cs):
        t={}
        for c in cs:
            open('brk/x'+e,'wb').write(c); r=run(k); r=r if r in('refused','crash') else 'same' if r==good else 'WRONG'; t[r]=t.get(r,0)+1
        return t
    n=len(b); cuts=[0,1,3,11,12,13,n//4,n//2,3*n//4,n-1,n-2,n-100]+[random.randrange(n) for _ in range(28)]
    if k=='jsonl': nl=[i+1 for i,c in enumerate(b) if c==10]; line=[b[:i] for i in random.sample(nl[:-1],40)]
    fl=[]
    for _ in range(150):
        i=random.randrange(n); c=bytearray(b); c[i]^=1<<random.randrange(8); fl.append(bytes(c))
    print(k,'cut',tally(b[:c] for c in cuts), ('cut at a line end',tally(line)) if k=='jsonl' else '', 'one bit',tally(fl),flush=True)
