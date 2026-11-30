from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import re
base=Path('/mnt/data/files')
mapfile=base/'GRG_Integrated_Dependency_Map_2026-11-29_v0.1.md'
ledger=base/'GRG_Construction_Recovery_Ledger_2026-11-28_v0.21.md'
register=Path('/mnt/data/GRG_Proof_Obligation_Register_2026-11-29_v0.1.md')
prior=base/'GRG_Foundational_Dependency_Audit_2026-11-29_v0.26.md'
new=Path('/mnt/data/GRG_Foundational_Dependency_Audit_2026-11-29_v0.27.md')
rows=[list(map(str.strip,l.strip('|').split('|',3))) for l in mapfile.read_text().splitlines() if l.startswith('| ') and l.count('|')>=4]
nodes={r[0]:r for r in rows if r[2] in {'role','exact','equivalence','conditional','open bridge'}}
assert len(nodes)==41
assert sum(len(r[1].split()) for r in nodes.values() if r[1]!='—')==81
open_nodes={k for k,r in nodes.items() if r[2]=='open bridge'}
obligations=re.findall(r'^\| PO\d+ \| (\w+) \|',register.read_text(),re.M)
assert len(obligations)==len(set(obligations))==5 and set(obligations)==open_nodes
# Ledger records have an uppercase letter prefix followed by 2 or 3 digits.
ids=re.findall(r'^\|\s*([A-Z]+\d{2,3})\s*\|',ledger.read_text(),re.M)
assert len(set(ids))==638, len(set(ids))
assert new.read_bytes().startswith(prior.read_bytes())
# Exact rational witness: a continuum of (k,A) share the same k^2 A.
checks=0
for theta in (F(1,10),F(1,2),F(1),F(3,2)):
    curvatures=set()
    for i in range(1,26):
        k=F(i,7); A=theta/k**2
        assert k*k*A==theta and A>0
        curvatures.add(-k*k); checks+=1
    assert len(curvatures)==25
assert len(re.findall(r'^\| F\d+ \|',register.read_text(),re.M))==8
print(f'PASS: {len(nodes)} modules, 81 edges, {len(open_nodes)} open nodes, {len(set(ids))} unique ledger IDs, 8 follow-through groups, {checks} exact transport non-identification cases; previous audit prefix intact.')
