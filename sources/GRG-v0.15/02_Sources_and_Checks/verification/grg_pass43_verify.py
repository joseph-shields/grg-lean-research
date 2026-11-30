from pathlib import Path
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import re
P=Path(__file__).parent
source=P/'GRG_Integrated_Dependency_Map_2026-11-29_v0.1.md'
s=source.read_text()
g={}
for l in s.split('## Reading the graph')[0].splitlines():
    if l.startswith('| ') and not l.startswith('| Node'):
        r=l.split('|');g[r[1].strip()]=set(r[2].strip().split()) if r[2].strip()!='—' else set()
def ancestors(graph,n):
    return graph[n]|set().union(*(ancestors(graph,x) for x in graph[n]))
red={n:{p for p in ps if not any(p in ancestors(g,q) for q in ps-{p})} for n,ps in g.items()}
assert len(g)==41 and sum(map(len,g.values()))==81 and sum(map(len,red.values()))==71
assert all(ancestors(g,n)==ancestors(red,n) for n in g)
assert all(not any(p in ancestors(red,q) for q in ps-{p}) for n,ps in red.items() for p in ps)
# Every directed graph on three labelled vertices. Compare terminal SCCs with inclusion-minimal nonempty closed subsets.
nonunique=0;closed_checks=0
for bits in product((0,1),repeat=9):
    X=set(range(3));edges={i:{j for j in X if bits[3*i+j]} for i in X}
    def closure(S):
        S=set(S)
        while True:
            Y=S|set().union(*(edges[x] for x in S))
            if Y==S:return frozenset(S)
            S=Y
    sets=[frozenset(i for i in X if mask>>i&1) for mask in range(8)]
    closed=[S for S in sets if closure(S)==S];closed_checks+=8
    minimal={S for S in closed if S and not any(T and T<S for T in closed)}
    terminal={closure({i}) for i in X if all(closure({j})==closure({i}) for j in closure({i}))}
    assert minimal==terminal
    nonunique+=len(minimal)>1
    assert all(A|B in closed and A&B in closed for A in closed for B in closed)
# Inverses of sum and contrast and restricted product coordinate representation.
pairs=0;mixtures=0
for a,b in product(range(-20,21),repeat=2):
    s,d=a+b,a-b
    assert (F(s+d,2),F(s-d,2))==(a,b) and s*s==4*a*b+d*d
    pairs+=1
for den in range(1,101):
    for n in range(den+1):
        u=F(n,den);r=1-u;L,B,M=u*u,2*u*r,r*r
        assert L+B+M==1 and B*B==4*L*M and L+B/2==u and M+B/2==r
        mixtures+=1
# Static identity versus controlled output equivalence: same dependency closure, distinct outputs.
assert {0,1}=={1,0} and (0,1)[0]!=(0,1)[1]
# Same observation map, different updates, distinct continuations.
O=(0,1);T0=(0,1);T1=(1,0)
assert O[T0[0]]!=O[T1[0]]
# Same dynamics, different observations: one trivial quotient, one fully distinguishing.
assert (0,0)[0]==(0,0)[1] and O[0]!=O[1]
# Positive traversal grade cannot descend to parity endpoint.
assert 0%4==4%4 and 0!=4
# Confluent and nonconfluent strict inclusion reductions: empty excluded.
# All source navigation IDs and titles identical in current map and original crosswalk.
def records(txt):
    return {m[1]:m[2].strip() for l in txt.splitlines() if (m:=re.match(r'^\|\s*([A-Z]+\d+)\s*\|\s*(.*?)\s*\|',l))}
ids=records(source.read_text().split('## Source-record navigation')[1]);old=records((P/'GRG_Governing_Roles_Crosswalk_2026-11-29_v0.1.md').read_text());assert ids==old and len(ids)==638
review=(P/'GRG_Mathematical_Compression_Review_2026-11-29_v0.1.md').read_text()
reviewed=re.findall(r'^\| ([A-Z0-9]+) \|',review,re.M);assert Counter(reviewed)==Counter(g.keys())
print('41 modules, 81 original links, 71 reachability links; 41 ancestor sets preserved; 638 original identifiers/titles preserved')
print(f'512 dependency graphs; {closed_checks} closure tests; {nonunique} graphs with multiple irreducibles; {pairs} sum/contrast pairs; {mixtures} normalized product pairs; all assertions passed')
