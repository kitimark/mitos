#!/usr/bin/env python3
"""What each tool call of an agent costs. python3 steps.py <label> <out folder> <transcript.jsonl>...
Writes rows.tsv (one line a call), scripts.txt (each script an agent wrote) and summary.json (counts only, no code).
tokens = characters / 4. carry = tokens of a result x requests that came after it in the same context.
used = share of the result's lines that have a rare word (5+ letters, new here) which the agent writes later."""
import json,re,sys,os,collections as C
SEARCH=re.compile(r'^(rg|grep|egrep|fgrep|ag|git\s+grep|zgrep)\b'); READ=re.compile(r'^(cat|head|tail|less|nl|bat|sed\s+(-E\s+)?-n|awk\s+\S*NR)\b')
LIST=re.compile(r'^(ls|find|tree|fd|wc|du|stat|file|git\s+ls-files)\b'); HIST=re.compile(r'^git\s+(-\S+\s+\S+\s+)*(log|show|diff|blame|status|branch|rev-parse|merge-base)\b')
SCRIPT=re.compile(r'^(python3?|node|perl|ruby|deno|awk)\b'); BUILD=re.compile(r'^(go|lake|lean|npm|npx|pnpm|yarn|make|cargo|pytest|tsc|elan|jest|vitest)\b')
GIT=re.compile(r'^git\b'); GH=re.compile(r'^(gh|curl|wget)\b'); EDIT=re.compile(r'^(sed\s+(-\S+\s+)*-i|tee|cp|mv|rm|mkdir|touch|chmod|ln|patch)\b'); WAIT=re.compile(r'^(sleep|wait|until|timeout\s+\d+\s+bash)\b')
SKIP=re.compile(r'^(cd|export|set|echo|printf|true|for|do|done|if|then|fi|else|while|\w+=|source|\.|:|date|\[|test)\b|^\s*$')
def segs(c):
    c=re.sub(r"<<-?\s*'?\"?(\w+)'?\"?.*?\n(.*?)\n\1(?=\n|$)",lambda m:' <<HEREDOC',c,flags=re.S)
    q=re.sub(r"'[^']*'|\"(?:\\.|[^\"\\])*\"",'Q',c)
    return [re.sub(r'^((do|then|else|time|env|sudo|nohup|xargs(\s+-\S+)*(\s+\d+)?|timeout\s+\S+|[A-Za-z_]\w*=\S*|\(|\{|\$\()\s*)+','',s.strip()) for s in re.split(r'\n|;|&&|\|\||\|(?!\|)|&(?!>)',q)]
def kinds(c):
    k=C.OrderedDict()
    for s in segs(c):
        if re.search(r'>\s*[^&\s]',s) and re.match(r'(cat|printf|echo)\b',s) and 'HEREDOC' in s: k['edit']=1;continue
        for n,r in(('mitos',re.compile(r'^(\S*/)?mitos\b')),('gopls',re.compile(r'^(\S*/)?gopls\b')),('search',SEARCH),('read',READ),('list',LIST),('history',HIST),('edit',EDIT),('script',SCRIPT),('build',BUILD),('git',GIT),('web',GH),('wait',WAIT)):
            if r.match(s): k[n]=1;break
        else:
            if not SKIP.match(s): k['other']=1
    return list(k) or ['other']
ORDER=['mitos','gopls','edit','script','build','web','search','read','history','list','git','wait','other']
def files(c): return set(re.findall(r'[\w./@-]+\.(?:lean|go|ts|tsx|js|mjs|py|md|toml|yml|yaml|json|sh|proto|txt|tsv)\b',c))
WORD=re.compile(r'[A-Za-z_][A-Za-z0-9_]{4,}')
def purpose(s):
    w=re.search(r"\.write\(|write_text|open\([^)]*['\"][wa]['\"]|writeFile",s); src=re.search(r'\.(lean|go|tsx?|js)\b',s)
    if w and re.search(r'\.replace\(|re\.sub',s): return 'edit a file by replacing text'
    if re.search(r'json\.load|JSON\.parse',s): return 'read or count JSON'
    if re.search(r'transcript|\.jsonl',s): return 'read agent logs'
    if w: return 'write or generate a file'
    if src and re.search(r're\.|split|match',s): return 'gather facts from source code'
    if re.search(r'subprocess|os\.system|execSync',s): return 'run commands many times'
    if re.search(r'csv|\.tsv|split\(.\\t',s): return 'read or count a table'
    if re.search(r're\.|split\(',s): return 'cut or count text'
    return 'other'
def load(p):
    ev=[];req=0;seen=set();ctx=0;calls={};u=C.Counter()
    for l in open(p,errors='replace'):
        try:d=json.loads(l)
        except ValueError:continue
        if d.get('subtype')=='compact_boundary': ctx+=1;continue
        m=d.get('message')
        if not isinstance(m,dict): continue
        if d.get('type')=='assistant':
            if m.get('id') not in seen:
                seen.add(m.get('id'));req+=1;x=m.get('usage') or {}
                for a,b in(('in','input_tokens'),('write','cache_creation_input_tokens'),('cached','cache_read_input_tokens'),('out','output_tokens')): u[a]+=x.get(b) or 0
            for b in m.get('content') or []:
                if not isinstance(b,dict): continue
                if b.get('type')=='tool_use':
                    e=dict(t='call',req=req,ctx=ctx,name=b['name'],inp=b.get('input') or {},res=None);calls[b['id']]=e;ev.append(e)
                elif b.get('type')=='text': ev.append(dict(t='text',req=req,ctx=ctx,s=b.get('text','')))
        elif d.get('type')=='user' and isinstance(m.get('content'),list):
            for b in m['content']:
                if isinstance(b,dict) and b.get('type')=='tool_result' and b.get('tool_use_id') in calls:
                    c=b.get('content');calls[b['tool_use_id']].update(res=c if isinstance(c,str) else '\n'.join(x.get('text','') for x in c or [] if isinstance(x,dict)),err=bool(b.get('is_error')))
    return ev,req,u
def main(label,out,ps):
    os.makedirs(out,exist_ok=True);rows=[];S=dict(label=label,transcripts=0,requests=0,usage=C.Counter());sc=open(out+'/scripts.txt','w');pat=C.Counter();patc=C.Counter();seq=C.Counter();purp=C.Counter();purt=C.Counter()
    for p in ps:
        ev,req,u=load(p);cs=[e for e in ev if e['t']=='call' and e['res'] is not None]
        if not cs: continue
        S['transcripts']+=1;S['requests']+=req;S['usage']+=u;last=C.Counter()
        for e in ev:last[e['ctx']]=max(last[e['ctx']],e['req'])
        said=[(e['req'],e['ctx'],set(WORD.findall(e['s'] if e['t']=='text' else json.dumps(e['inp'],ensure_ascii=False)))) for e in ev]
        known=set();first={}
        later=C.defaultdict(list)
        for r,x,ws in said:
            for w in ws: later[w].append((x,r))
        recent=[];spat=set()
        for i,e in enumerate(cs):
            c=e['inp'].get('command','') if e['name']=='Bash' else '';res=e['res']
            ks=kinds(c) if c else {'Read':['read'],'Grep':['search'],'Glob':['list'],'Edit':['edit'],'Write':['edit'],'Agent':['agent']}.get(e['name'],['tool'])
            k=min(ks,key=lambda x:ORDER.index(x) if x in ORDER else 99);tok=len(res)/4;itok=len(json.dumps(e['inp'],ensure_ascii=False))/4
            lines=[l for l in res.split('\n') if l.strip()];df=C.Counter(w for l in lines for w in set(WORD.findall(l)));inw=set(WORD.findall(json.dumps(e['inp'])))
            rare={w for w,n in df.items() if n<=3 and w not in inw and w not in known}
            hit={w for w in rare if any(x==e['ctx'] and r>e['req'] for x,r in later[w])}
            ul=sum(1 for l in lines if hit&set(WORD.findall(l)));lu=[l for l in lines if rare&set(WORD.findall(l))]
            known|=set(df)|inw;f=files(json.dumps(e['inp']));pt=[]
            if len(ks)>1 and len(set(ks)&{'search','read','list','history'})>1: pt.append('search and read in one call')
            if 'read' in ks and any(f&g for g,kk in recent[-3:] if 'search' in kk): pt.append('search, then read the same file')
            if 'read' in ks and any(f&g for g,kk in recent[-40:] if 'read' in kk): pt.append('read a file again')
            if 'search' in ks:
                m=re.findall(r"(?:grep|rg)\s+(?:-\S+\s+)*(?:'([^']+)'|\"([^\"]+)\"|(\S+))",c) if c else [(e['inp'].get('pattern',''),'','')]
                q={''.join(x) for x in m};
                if q&spat: pt.append('search the same words again')
                if any(x.count('|')>=2 for x in q): pt.append('search several names at once')
                if any(re.search(r'\b(def|theorem|func|function|class|structure|inductive|type|interface|const|abbrev|lemma)\b',x) for x in q): pt.append('search for a definition')
                spat|=q
            if 'script' in ks:
                ss=re.findall(r"<<-?\s*'?\"?(\w+)'?\"?[^\n]*\n(.*?)\n\1",c,re.S);body='\n'.join(x[1] for x in ss) or c;g=purpose(body);purp[g]+=1;purt[g]+=itok+tok
                sc.write(f"### {os.path.basename(p)[:12]} call {i} [{g}] in {itok:.0f} out {tok:.0f}\n{c[:6000]}\n\n")
            if re.search(r'\|\s*(head|tail|cut)\b',c): pt.append('cut the output by hand')
            if re.search(r'--include|--exclude|-g\s|grep -v|_test',c) and 'search' in ks: pt.append('leave out files by hand')
            if tok>4000: pt.append('more than 4,000 tokens back')
            carry=tok*max(0,last[e['ctx']]-e['req']);
            for x in pt: pat[x]+=1;patc[x]+=tok
            recent.append((f,ks));rows.append(dict(t=os.path.basename(p)[:12],i=i,kind=k,all='+'.join(ks),itok=itok,tok=tok,carry=carry,lines=len(lines),cand=len(lu),used=ul,err=e.get('err'),pt=';'.join(pt),cmd=(c or e['name']+' '+json.dumps(e['inp'],ensure_ascii=False))[:300].replace('\n','⏎').replace('\t',' ')))
        kk=[r['kind'] for r in rows[-len(cs):]]
        for n in(2,3):
            for i in range(len(kk)-n+1): seq[' > '.join(kk[i:i+n])]+=1
    with open(out+'/rows.tsv','w') as f:
        h=list(rows[0]);f.write('\t'.join(h)+'\n')
        for r in rows:f.write('\t'.join(f'{r[x]:.0f}' if isinstance(r[x],float) else str(r[x]) for x in h)+'\n')
    K={}
    for r in rows:
        k=K.setdefault(r['kind'],C.Counter());k['calls']+=1
        for a in('itok','tok','carry','lines','cand','used'):k[a]+=r[a]
        k['big']+=r['tok']>4000;k['err']+=bool(r['err'])
    S.update(calls=len(rows),kinds={k:{a:round(b) for a,b in v.items()} for k,v in sorted(K.items(),key=lambda x:-x[1]['tok'])},patterns={k:dict(calls=n,tok=round(patc[k])) for k,n in pat.most_common()},scripts={k:dict(n=n,tok=round(purt[k])) for k,n in purp.most_common()},sequences=dict(seq.most_common(25)),usage=dict(S['usage']))
    json.dump(S,open(out+'/summary.json','w'),indent=1);print(json.dumps(S))
main(sys.argv[1],sys.argv[2],sys.argv[3:])
