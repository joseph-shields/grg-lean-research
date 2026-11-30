from math import gcd, prod
from collections import defaultdict, Counter
from itertools import combinations
import sympy as sp
import networkx as nx

LIMIT=36667
factors=[[] for _ in range(LIMIT+1)]
for p in range(2,LIMIT+1):
    if not factors[p]:
        for n in range(p,LIMIT+1,p): factors[n].append(p)
mu=[0]+[(-1)**len(factors[n]) if all(n%(p*p) for p in factors[n]) else 0 for n in range(1,LIMIT+1)]
M=[0]
for v in mu[1:]: M.append(M[-1]+v)
# Exact quotient, complement, and involution, including nonunits.
ref=0
for q in range(2,401):
    for r in range(1,q):
        d,s=divmod((2*q-1)*r,q)
        assert (d,s)==(2*r-1,q-r)
        assert divmod((2*q-1)*s,q)==(2*q-2*r-1,r)
        ref+=1
# Independent divisor recursion, compared to prime-factor construction.
C=[0]*(1001); C[1]=1
for n in range(1,1001):
    for k in range(2*n,1001,n): C[k]-=C[n]
assert C[1:]==mu[1:1001]
# Half-turn denominator classification and double return, exact rationals via gcd.
half=0
for q in range(1,301):
    for r in range(q):
        if gcd(r,q)!=1: continue
        a=(2*r+q)%(2*q); g=gcd(a,2*q); s,d=a//g,2*q//g
        assert d==(2*q if q%2 else q//2 if q%4==2 else q)
        a=(2*s+d)%(2*d); g=gcd(a,2*d)
        assert (a//g,2*d//g)==(r,q)
        half+=1
# Every boundary cutoff to LIMIT, from independent Mertens prefix.
odd=[0]
for n in range(1,LIMIT+1): odd.append(odd[-1]+(mu[n] if n%2 else 0))
for N in range(1,LIMIT+1): assert M[N]==odd[N]-odd[N//2]
# Cyclotomic construction independent of mu; coefficient recurrence via Ramanujan sums.
z=sp.Symbol('z'); Q=sp.Poly(1,z); nc=0
for X in range(1,51):
    Q*=sp.Poly(1-z if X==1 else sp.cyclotomic_poly(X,z),z)
    a=list(reversed(Q.all_coeffs())); D=Q.degree()
    assert a[0]==1 and a[1]==-M[X] and a==[-v for v in reversed(a)]
    if X>=2: assert D%2==0 and a[D//2]==0
    P=[0]+[sum(d*M[X//d] for d in sp.divisors(m) if d<=X) for m in range(1,min(20,D)+1)]
    for k in range(1,len(P)):
        assert k*a[k]==-sum(P[m]*a[k-m] for m in range(1,k+1)); nc+=1
# Full graph vs compressed core flow and prefix tree vs explicit restricted matching.
def boundary(N): return [n for n in range(N//2+1,N+1) if n%2 and mu[n]]
def prefix_unmatched(B):
    counts=Counter(prod(factors[n][:-1]) for n in B); residual=dict(counts); frozen=0
    for h in sorted(counts,reverse=True):
        if h==1: continue
        p=h//factors[h][-1]; assert p in counts
        u,v=residual[h],residual[p]; k=min(u,v); frozen+=u-k; residual[p]-=k
    return frozen+residual.get(1,0)
edge_checks=0; graphs=0
for N in range(3,201):
    B=boundary(N); E={n for n in B if mu[n]==1}; O=set(B)-E
    G=nx.Graph(); G.add_nodes_from(B); H=nx.Graph(); H.add_nodes_from(B)
    cores=defaultdict(lambda:[set(),set()])
    for n in B:
        for k in (1,2):
            for ps in combinations(factors[n],k): cores[n//prod(ps)][k-1].add(n)
    edges=set()
    for h,(S,D) in cores.items():
        for x in S:
            for y in D:
                assert gcd(x,y)==h; edges.add(tuple(sorted((x,y))))
    for x in E:
        for y in O:
            a,b=set(factors[x]),set(factors[y]); valid=len(a^b)==3
            assert valid==(tuple(sorted((x,y))) in edges); edge_checks+=1
            if valid:
                G.add_edge(x,y)
                big,small=(x,y) if len(a)>len(b) else (y,x)
                if set(factors[big][:-2])==set(factors[small][:-1]): H.add_edge(x,y)
    F=nx.DiGraph(); F.add_nodes_from(['s','t'])
    for x in E:F.add_edge('s',x,capacity=1)
    for y in O:F.add_edge(y,'t',capacity=1)
    for h,(S,D) in cores.items():
        if S and D:
            for n in S|D:
                if n in E:F.add_edge(n,('c',h),capacity=1)
                else:F.add_edge(('c',h),n,capacity=1)
    match=len(nx.algorithms.bipartite.maximum_matching(G,top_nodes=E))//2
    assert match==nx.maximum_flow_value(F,'s','t')
    pm=len(nx.algorithms.bipartite.maximum_matching(H,top_nodes=E))//2
    assert len(B)-2*pm==prefix_unmatched(B)
    assert abs(M[N])<=len(B)-2*match; graphs+=1
B=boundary(36667); assert (len(B),M[36667],prefix_unmatched(B))==(7427,-1,3)
for x,y in [(18347,18361),(18399,18417),(36295,18361),(18347,18417),(18399,36651)]:
    assert x in B and y in B and mu[x]==-mu[y] and len(set(factors[x])^set(factors[y]))==3
print(f'reflections={ref}; divisor recursion=1000; half-turns={half}; cutoff identities={LIMIT}; polynomials=50; coefficient recurrence={nc}; graph comparisons={graphs}; edge comparisons={edge_checks}; prefix obstruction and augmentation edges verified')
