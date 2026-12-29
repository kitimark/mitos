import yaml,sys,json
class L(yaml.SafeLoader): pass
L.yaml_implicit_resolvers={k:[r for r in v if r[0]!='tag:yaml.org,2002:bool'] for k,v in L.yaml_implicit_resolvers.items()}
for f in sys.argv[1:]:
    out=[]
    def go(n,inst=False):
        if isinstance(n,yaml.MappingNode):
            for k,v in n.value:
                if k.value=='steps' and isinstance(v,yaml.SequenceNode):
                    for s in v.value:
                        if isinstance(s,yaml.MappingNode):
                            for a,b in s.value:
                                if a.value=='run': out.append(b.value)
                go(v)
        elif isinstance(n,yaml.SequenceNode):
            for v in n.value: go(v)
    go(yaml.compose(open(f).read(),Loader=L))
    print(json.dumps([f,[[ ' '.join(x.split())] for x in out]]))
