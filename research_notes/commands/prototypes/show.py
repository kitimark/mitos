"""Prototype. show.py outline <file or folder>... | show.py show <name>... [--in <folder>] [--limit chars]
Text only: a declaration starts at a line of its form and ends before the next one at the same depth."""
import re,sys,os,subprocess
KW={'go':r'^(?:func\s+(?:\((?:\w+\s+)?\*?(?P<r>\w+)[^)]*\)\s*)?(?P<n>\w+)|(?:type|var|const)\s+(?P<m>\w+))',
'lean':r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(?:def|theorem|lemma|structure|inductive|class|abbrev|instance|opaque|axiom|macro|syntax|elab)\s+(?P<n>[^\s:({\[⦃]+)',
'ts':r'^(?P<i>\s*)(?:export\s+)?(?:default\s+)?(?:declare\s+)?(?:abstract\s+)?(?:async\s+)?(?:function\*?|class|interface|type|enum|const|let|var|namespace)\s+(?P<n>[\w$]+)'}
METH=re.compile(r'^  (?:(?:public|private|protected|static|readonly|async|override|get|set)\s+)*(?P<n>[\w$#]+)\s*(?:<[^>]*>)?\([^;]*$')
def lang(f): return {'go':'go','lean':'lean','ts':'ts','tsx':'ts','js':'ts','mjs':'ts'}.get(f.rsplit('.',1)[-1])
def decls(f,src=None):
    L=(src if src is not None else open(f,errors='replace').read()).split('\n');g=lang(f);out=[];own='';ns=[]
    if not g: return L,[]
    for i,l in enumerate(L):
        if g=='lean':
            m=re.match(r'^namespace\s+(\S+)',l)
            if m: ns.append(m[1])
            m=re.match(r'^end\s+(\S+)',l)
            if m and ns and ns[-1]==m[1]: ns.pop()
        m=re.match(KW[g],l)
        if m and g=='ts' and m['i']: m=None
        if m:
            d=m.groupdict();n=d.get('n') or d.get('m');n=(d['r']+'.'+n) if d.get('r') else n;n='.'.join(ns+[n]) if g=='lean' else n
            own=n if g=='ts' and re.search(r'\bclass\b',l) else '';out.append([n,i])
        elif g=='ts' and own:
            m=METH.match(l)
            if m and m['n'] not in('if','for','while','switch','return','catch'): out.append([own+'.'+m['n'],i])
            elif l.startswith('}'): own=''
    R=[]
    for k,(n,i) in enumerate(out):
        nx=[j for x,j in out[k+1:] if '.' in x and x.startswith(n+'.') is False or '.' not in x or g!='ts']
        e=(nx[0] if nx else len(L))
        s=i
        while s>0 and re.match(r'^\s*(//|/\*|\*|--|/-|@\[)',L[s-1]) or (g=='lean' and s>0 and L[s-1].rstrip().endswith('-/')):
            s-=1
            if g=='lean' and L[s].rstrip().endswith('-/'):
                while s>0 and '/-' not in L[s]: s-=1
        R.append([n,s,i,e])
    for k in range(len(R)-1): R[k][3]=min(R[k][3],R[k+1][1]) if not(g=='ts' and R[k+1][0].startswith(R[k][0]+'.')) else R[k][3]
    for r in R:
        if g in('go','ts') and not L[r[2]].rstrip().endswith((';','}')) or g=='go' and L[r[2]].rstrip().endswith('{'):
            ind=re.match(r'\s*',L[r[2]])[0]
            for j in range(r[2]+1,r[3]):
                if re.match('^'+ind+r'[})\]]',L[j]) and not re.search(r'[{(\[]\s*$',L[j]): r[3]=j+1;break
        if g=='lean':
            for j in range(r[2]+1,r[3]):
                if re.match(r'(end|section|namespace|open|variable|universe|set_option|attribute|mutual|export|#\w+|/-|--|@\[|local|scoped|notation|infix\w*|deriving instance|run_cmd|initialize)\b|/-|--|@\[|#',L[j]): r[3]=j;break
        while r[3]>r[2]+1 and not L[r[3]-1].strip(): r[3]-=1
    return L,R
def doc(L,s,i):
    t=' '.join(x.strip() for x in L[s:i]);t=re.sub(r'^(/--|/\*\*?|//|--|\*)\s*|\s*(-/|\*/)$','',t);t=re.sub(r'\s*(//|\*)\s',' ',t);return re.split(r'(?<=[.!?])\s',t)[0][:110]
def head(L,i,e):
    h=L[i].strip();k=i+1
    while k<e and not re.search(r'(:=|\bwhere|\{|=>|=)\s*(by|do|fun.*)?\s*$',h) and len(h)<170 and L[k-1].strip() and not re.search(r':=|\bwhere\b',h): h+=' '+L[k].strip();k+=1
    return re.sub(r'\s*(:=.*|\{|where|by)?\s*$','',h)[:170]
def outline(fs,src=None):
    o=[]
    for f in fs:
        L,D=decls(f,src);o.append(f'{f}  {len(L)} lines, {len(D)} declarations')
        for n,s,i,e in D:
            d=doc(L,s,i);o.append(f'  {i+1}-{e}  {head(L,i,e)}'+(f'\n      {d}' if d else ''))
    return '\n'.join(o)
def show(names,folder,limit):
    fs=[f for f in subprocess.run(['git','ls-files',folder],capture_output=True,text=True).stdout.split('\n') if lang(f)];o=[];tot=0
    for q in names:
        hit=[(f,L,d) for f in fs if re.search(re.escape(q.split('.')[-1]),open(f,errors='replace').read()) for L,D in [decls(f)] for d in D if d[0]==q or d[0].endswith('.'+q)]
        if not hit: o.append(f'nothing is named {q}');continue
        if len(hit)>3: o.append(f'{len(hit)} are named {q}: '+', '.join(f'{d[0]} {f}:{d[2]+1}' for f,L,d in hit[:12]));continue
        for f,L,(n,s,i,e) in hit:
            b='\n'.join(L[s:e])
            if tot+len(b)>limit: o.append(f'{n}  {f}:{s+1}-{e}  left out, {len(b)} characters (--limit)');continue
            tot+=len(b);o.append(f'{n}  {f}:{s+1}-{e}\n{b}')
    return '\n\n'.join(o)
SKIPF=re.compile(r'(_test\.go|\.(test|spec)\.[tj]sx?|_pb2?\.|\.pb\.(gw\.)?go|\.gen\.|_generated|/mocks?/|/vendor/|/node_modules/|/testdata/)|(^|/)(tests?|__tests__)/')
def find(words,folder,limit):
    r=subprocess.run(['git','grep','-nIwE','|'.join(words),'--',folder],capture_output=True,text=True).stdout.split('\n')
    G={};side={};C={}
    for l in r:
        m=re.match(r'([^:]+):(\d+):(.*)',l)
        if not m: continue
        f,n,t=m[1],int(m[2]),m[3].strip()
        k='tests and generated' if SKIPF.search(f) else 'not code' if not lang(f) else 'comments' if re.match(r'(//|/?\*|--|/-)',t) else ''
        if k: side.setdefault(k,{}).setdefault(f,0);side[k][f]+=1;continue
        if f not in C: C[f]=decls(f)[1]
        own=[d for d in C[f] if d[2]<n<=d[3] or d[2]+1==n];own=min(own,key=lambda d:d[3]-d[2])[0] if own else '(top)'
        G.setdefault((f,own),[]).append((n,t))
    o=[f"{' | '.join(words)}: {sum(map(len,G.values()))} lines in {len(G)} places"];sz=0;left=0
    for (f,own),v in G.items():
        l=f"  {f}:{v[0][0]}  {own}  {v[0][1][:90]}"+(f"  (and {', '.join(str(x) for x,_ in v[1:6])}{' …' if len(v)>6 else ''})" if len(v)>1 else '')
        sz+=len(l)
        if sz>limit: left+=1
        else: o.append(l)
    if left: o.append(f'left out: {left} places (--in, --limit)')
    for k,v in side.items(): o.append(f'{k}: {sum(v.values())} lines in {len(v)} files'+(f" ({', '.join(list(v)[:3])}{' …' if len(v)>3 else ''})"))
    return '\n'.join(o)
if __name__=='__main__':
    a=sys.argv[2:]
    def opt(n,d):
        if n in a: i=a.index(n);v=a[i+1];del a[i:i+2];return v
        return d
    fold=opt('--in','.');lim=int(opt('--limit','12000'))
    if sys.argv[1]=='outline':
        fs=[];[fs.extend([x] if os.path.isfile(x) else [f for f in subprocess.run(['git','ls-files',x],capture_output=True,text=True).stdout.split('\n') if lang(f)]) for x in a];print(outline(fs))
    elif sys.argv[1]=='find': print(find(a,fold,min(lim,6000)))
    else: print(show(a,fold,lim))
