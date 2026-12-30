# today's lines in the shape of the prototype: rel from to at hole name. Without `serves`, holes of gRPC services, groups and what a reader says it read.
import json,sys
out=set()
for l in open(sys.argv[1]):
    d=json.loads(l)
    if d.get('read') or 'group' in d or 'apart' in d or d.get('rel')=='serves' or 'in' in d: continue
    out.add('\t'.join(str(d.get(k,'')) for k in ('rel','from','to','at','hole','name')))
open(sys.argv[2],'w').write('\n'.join(sorted(out))+'\n')
