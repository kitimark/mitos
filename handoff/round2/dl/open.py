import subprocess, json, collections, sys, re
M=sys.argv[1]
names=[l.split()[0] for l in open(sys.argv[2]) if re.match(r'^(Cli|Mitos)\.[A-Z]?[\w.?!]*$',l.split()[0]) and not re.search(r'_|\bmk\b|rec|inst|match|noConf|casesOn|sizeOf|ctor|\.eq|toCtor|ofNat|repr|\.injEq|\.inj$|below|brecOn|decEq|elim|\bext', l.split()[0])]
names=sorted(set(names)); print(len(names),"names")
c=collections.Counter(); why=collections.Counter(); bad=[]
for n in names[::4]:
    p=subprocess.run([M,"uses",n,"--json"]+sys.argv[3:],capture_output=True,text=True)
    if p.returncode not in (0,3): c['error']+=1; bad.append((n,p.stderr.strip()[:90])); continue
    j=json.loads(p.stdout); c['open' if not j['complete'] else 'complete']+=1
    for w in j['open_because']: why[re.sub(r'^\S+ ','',w)]+=1
print(c); print(why.most_common(8)); print(bad[:12])
