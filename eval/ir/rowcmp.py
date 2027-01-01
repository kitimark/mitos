# Which cases changed between two runs of allts.py or allgo.py: rowcmp.py <before> <after>
import sys
def read(f):
    rows=[l.rstrip('\n').split('\t') for l in open(f)]
    kind={('yes','YES'):'right yes',('no','NO'):'right no',('yes','OPEN'):'OPEN(yes)',('no','OPEN'):'OPEN(no)',('yes','NO'):'WRONG NO',('no','YES'):'too wide'}
    return {(r[1] if r[1] not in('yes','no') else r[0]):((r[0] if r[1] not in('yes','no') else kind.get((r[1],r[2]),r[2])),r[-1][:90]) for r in rows}
a,b=read(sys.argv[1]),read(sys.argv[2])
for n in sorted(b,key=lambda n:(b[n][0],n)):
    if n in a and a[n][0]!=b[n][0]: print(f'{a[n][0]} -> {b[n][0]}  {n}  {b[n][1] if "OPEN" in b[n][0] else ""}')
