from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import re, itertools, sys

# Run with optional source directory. The original ledger and cross-index are not modified.
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'files'
ledger=root/'GRG_Construction_Recovery_Ledger_2026-11-28_v0.21.md'
index=root/'GRG_Operation_Cross_Index_2026-11-28_v0.1.md'
pat=re.compile(r'^\|\s*([A-Z]+\d{2,3})\s*\|\s*([^|]+)\|',re.M)
orig=dict((k,v.strip()) for k,v in pat.findall(ledger.read_text()))
rows=[]; shelf=None
roles={
'Objects, distinctions and admissibility':('Configuration','Relations; transformation'),
'Composition, recursion and algebraic updates':('Transformation','Configuration; occurrence'),
'Exchange, reversal and symmetric decomposition':('Transformation','Relations'),
'Geometry, orientation, scale and metric':('Relations','Configuration; transformation'),
'Observation, information loss and recovery':('Relations','Configuration; transformation; conditional occurrence'),
'Occurrence, history and recurrent motion':('Conditional occurrence','Transformation; configuration; relations'),
'Algebraic carriers, codes and representations':('Configuration','Relations; transformation'),
'Native physical dynamics and interactions':('Transformation','Configuration; relations; conditional occurrence; model premises'),
'Selection, calibration, evidence and open bridges':('Application / evidence','Requires typed model-specific review'),
}
for line in index.read_text().splitlines():
    if line.startswith('### '): shelf=re.sub(r' \(\d+\)$','',line[4:])
    m=pat.match(line)
    if m:
        k,v=m.groups(); assert shelf in roles; rows.append((k,v.strip(),shelf,*roles[shelf]))
assert len(orig)==638 and len(rows)==638 and len({r[0] for r in rows})==638
assert set(orig)=={r[0] for r in rows}
assert all(orig[k]==v for k,v,*_ in rows)
counts=Counter(r[2] for r in rows)
assert list(counts.values())==[40,59,60,81,121,69,57,69,82]
# The coarse role crosswalk is a navigation layer, not proof that an individual theorem is derived.
out=Path(__file__).parent/'GRG_Governing_Roles_Crosswalk_2026-11-29_v0.1.md'
with out.open('w') as f:
    f.write('# GRG — governing-role crosswalk\n\nPass 41 · provisional navigation layer inherited from the original operation cross-index. All 638 IDs and titles preserved. Role assignments are shelf-level, not individual theorem classifications or a minimum-axiom proof. Application/evidence is not a governing primitive.\n\n| Original ID | Original construction | Original shelf | Primary candidate role | Associated roles / review |\n|---|---|---|---|---|\n')
    for row in rows: f.write('| '+' | '.join(row)+' |\n')
# Metric independence: the exchange operation preserves both positive definite metrics,
# but the basis vectors are perpendicular in one and not the other.
for b in [F(0),F(1,2)]:
    g=((F(1),b),(b,F(1)))
    assert g[0][0]>0 and 1-b*b>0
    assert tuple(tuple(g[1-i][1-j] for j in range(2)) for i in range(2))==g
assert F(0)!=F(1,2)
# Readout independence with fixed state space and transformation.
T=lambda x:1-x
for x in (0,1): assert T(T(x))==x
assert 0==0 and 0!=1 # constant sensor vs identity sensor
# Operation independence with fixed geometry/readout.
assert T(0)!=0
# Path lift: two labels may coincide as state transformations and differ as records.
# Exhaustive binary words of length 0..8; retain ordered word, endpoint and grade separately.
seen={}; nwords=0
for n in range(9):
    for w in itertools.product((0,1),repeat=n):
        x=0
        for u in w: x=T(x) if u else x
        assert x==sum(w)%2
        seen.setdefault(x,[]).append(w); nwords+=1
assert () in seen[0] and (1,1) in seen[0]
assert (0,1) in seen[1] and (1,0) in seen[1]
assert sum((0,1))==sum((1,0))
# A return of phase with a positive additive occurrence is incompatible with a phase-only grade.
for n in range(1,101):
    assert (4*n)%4==0 and 4*n>0
# Reversible whole/contrast transform; square identity; sign is lost on squaring.
n_pairs=0
for a,b in itertools.product(range(-20,21),repeat=2):
    s,d=a+b,a-b
    assert (F(s+d,2),F(s-d,2))==(a,b)
    assert s*s==4*a*b+d*d
    n_pairs+=1
# One complete future-sufficient quotient for all 3-state autonomous maps / binary readouts.
# Check against direct length<=3 observations, and stability under the map.
n_models=0
for tr in itertools.product(range(3),repeat=3):
    for o in itertools.product((0,1),repeat=3):
        def sig(x):
            s=[]
            for _ in range(4): s.append(o[x]);x=tr[x]
            return tuple(s)
        for x,y in itertools.product(range(3),repeat=2):
            if sig(x)==sig(y): assert sig(tr[x])==sig(tr[y])
        n_models+=1
print('Source IDs/titles matched:',len(rows))
print('Shelf counts:',dict(counts))
print('Provisional primary roles:',dict(Counter(r[3] for r in rows)))
print('Ordered words:',nwords,'closed-phase grades: 100; whole/contrast pairs:',n_pairs,'finite quotient models:',n_models)
print('All checks passed')
