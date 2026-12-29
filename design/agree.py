"""Agreement of two sorters. usage: agree.py labels-1.tsv labels-2-table.tsv labels-2-heldout.tsv"""
import sys, csv
from collections import Counter
def load(f): return {r['id']: r for r in csv.DictReader(open(f), delimiter='\t')}
a = load(sys.argv[1]); b = load(sys.argv[2]); h = load(sys.argv[3])
def show(name, ids, other):
    ids = [i for i in ids if i in other]
    print(f"\n{name}: {len(ids)} bugs")
    for f in ('class', 'proof', 'type', 'premise'):
        x = [a[i][f] for i in ids]; y = [other[i][f] for i in ids]
        po = sum(p == q for p, q in zip(x, y)) / len(ids)
        cx, cy = Counter(x), Counter(y); pe = sum(cx[k] * cy[k] for k in cx) / len(ids) ** 2
        print(f"  {f:8} same {po:.0%}  kappa {(po-pe)/(1-pe):.2f}  mine {dict(cx)}  other {dict(cy)}")
    print("  class differs:", ' '.join(f"{i}:{a[i]['class']}/{other[i]['class']}" for i in ids if a[i]['class'] != other[i]['class']))
    both = Counter(a[i]['class'] for i in ids if a[i]['class'] == other[i]['class']); print("  both say:", dict(both))
show("table", [i for i in a if i[0] != 'H'], b); show("held out", [i for i in a if i[0] == 'H'], h)
