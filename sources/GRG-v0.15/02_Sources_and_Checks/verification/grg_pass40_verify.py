from itertools import product
from collections import Counter
# Exhaust every directed dependency graph on three labelled elements, including loops.
N=3; allsets=range(1<<N); counts=Counter()
for rows in product(allsets,repeat=N):
    def closure(s):
        while True:
            t=s
            for i in range(N):
                if s>>i&1:t|=rows[i]
            if t==s:return s
            s=t
    closed=[s for s in allsets if all(not(s>>i&1) or rows[i]&s==rows[i] for i in range(N))]
    cs=[closure(s) for s in allsets]
    for s in allsets:
        inter=7
        for c in closed:
            if c&s==s:inter&=c
        assert cs[s]==inter and cs[s]&s==s and cs[cs[s]]==cs[s]
        counts['closure_sets']+=1
        for t in allsets:
            if s&t==s:assert cs[s]&cs[t]==cs[s]
            assert cs[s|t]==cs[s]|cs[t]
            counts['closure_pairs']+=1
    for i,j in product(range(N),repeat=2):
        assert (cs[1<<i]==cs[1<<j])==bool((cs[1<<i]>>j&1) and (cs[1<<j]>>i&1))
        counts['mutual_reachability']+=1
    counts['graphs']+=1
# Deterministic controlled observation equivalence via partition refinement.
Q=1553; A=(0,1,97,388,777)
def refine(k):
    p=[k*r//Q for r in range(Q)]; sizes=[len(set(p))]
    while True:
        ids={}; nxt=[]
        for r in range(Q):
            key=(p[r],*(p[(10*r+u)%Q] for u in A))
            nxt.append(ids.setdefault(key,len(ids)))
        sizes.append(len(ids))
        if sizes[-1]==sizes[-2]:return sizes
        p=nxt
for k in (2,10):
    sizes=refine(k); assert sizes[-1]==Q; print('controlled partition',k,sizes)
# Independent reproduction of the interacting-memory intervention.
def step(r,h,interacting=True):
    v=10*r%Q
    u=A[(h[r]+(h[v] if interacting else 0))%5]
    h[r]=(h[r]+1)%5
    return (v+u)%Q,u
r=221; h=[0]*Q
for _ in range(50000):r,_=step(r,h)
assert r==1241 and h[1]==2 and h[0]==0
ra=rb=r; ha=h.copy(); hb=h.copy(); hb[1]=0
for i in range(2316):
    ra,ua=step(ra,ha); rb,ub=step(rb,hb); assert (ra,ua)==(rb,ub)
assert ra==rb==466
ra,ua=step(ra,ha); rb,ub=step(rb,hb)
assert (ra,ua,rb,ub)==(778,777,98,97)
assert 2*ra//Q==1 and 2*rb//Q==0
ra=rb=r; ha=h.copy(); hb=h.copy(); hb[0]=0
for _ in range(10000):
    ra,ua=step(ra,ha);rb,ub=step(rb,hb);assert (ra,ua)==(rb,ub)
# Rotor full-state return and edge traversal at archived cycle entry.
r=221;h=[0]*Q
for _ in range(1502):r,_=step(r,h,False)
initial=(r,h.copy()); edges=set()
for _ in range(7765):
    old=r;r,u=step(r,h,False);edges.add((old,u))
assert (r,h)==initial and len(edges)==7765
print(dict(counts)); print('memory intervention, negative control and rotor tour passed')
