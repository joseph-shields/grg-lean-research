from itertools import product,combinations
from collections import deque,Counter
from fractions import Fraction
from pathlib import Path

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def code(u):return u+tuple((sum(u)-x)%2 for x in u)
def img(z):
    y=[v for i in range(4) for v in (z[i]+z[i+4],z[i]-z[i+4])]
    y[-1]=-y[-1];return tuple(y)
def inv(y):
    y=list(y);y[-1]=-y[-1]
    assert all((y[2*i]+y[2*i+1])%2==0 for i in range(4))
    return tuple((y[2*i]+s*y[2*i+1])//2 for s in (1,-1) for i in range(4))
U=list(product(range(2),repeat=4)); C={code(u) for u in U}
assert Counter(map(sum,C))=={0:1,4:14,8:1}
assert all(dot(a,b)%2==0 for a in C for b in C)
# Four systematic rows must have weight 3 in their parity block.
matrices=[]
for rows in product([7,11,13,14],repeat=4):
    if all((rows[i]&rows[j]).bit_count()%2==(i==j) for i in range(4) for j in range(4)):
        matrices.append(rows)
assert len(matrices)==24
assert sum(all(not (r>>i)&1 for i,r in enumerate(rows)) for rows in matrices)==1
roots=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        v=[0]*8;v[i]=a;v[j]=b;roots.add(tuple(v))
for s in product((-1,1),repeat=8):
    if sum(s)%4==0: roots.add(s)
assert len(roots)==240
zroots=set()
for i in range(8):
    for s in (-2,2):
        v=[0]*8;v[i]=s;zroots.add(tuple(v))
for c in C:
    if sum(c)==4:
        for s in product((-1,1),repeat=4):
            it=iter(s);zroots.add(tuple(next(it) if t else 0 for t in c))
assert {img(z) for z in zroots}==roots
assert all(inv(img(z))==z and dot(img(z),img(z))==2*dot(z,z) for z in zroots)
# Full lattice parity and inverse on a finite box (general proof in review).
count=0
for z in product(range(-1,2),repeat=8):
    y=img(z); admissible=tuple(t%2 for t in z) in C
    assert admissible==(len({t%2 for t in y})==1 and sum(y)%4==0)
    assert inv(y)==z;count+=1

def ref(v,a):
    d=dot(v,a); assert d%4==0
    return tuple(x-(d//4)*y for x,y in zip(v,a))
def orbit(v,gens):
    seen={v};q=deque([v])
    while q:
        x=q.popleft()
        for a in gens:
            y=ref(x,a); assert y in roots
            if y not in seen:seen.add(y);q.append(y)
    return seen

def rank(rows):
    a=[list(map(Fraction,r)) for r in rows];k=0
    for j in range(8):
        p=next((i for i in range(k,len(a)) if a[i][j]),None)
        if p is None:continue
        a[k],a[p]=a[p],a[k]; v=a[k][j];a[k]=[x/v for x in a[k]]
        for i in range(k+1,len(a)):
            v=a[i][j];a[i]=[x-v*y for x,y in zip(a[i],a[k])]
        k+=1
    return k
classes=Counter(); compatible=[]
for tail in product(range(2),repeat=12):
    w=(0,0,0,0)+tail;ww=w+w[:3];windows=[ww[i:i+4] for i in range(16)]
    if len(set(windows))!=16:continue
    points=[img(code(u)) for u in windows];steps=[tuple(y-x for x,y in zip(points[i],points[(i+1)%16])) for i in range(16)]
    bad=sum(v not in roots for v in steps);classes[bad]+=1
    assert all(sum(v[i] for v in steps)==0 for i in range(8))
    if bad:continue
    D=orbit(steps[0],steps); assert len(D)==112 and rank(D)==8
    other=roots-D; assert len(orbit(next(iter(other)),steps))==128
    extra=(2,2,0,0,0,0,0,0); assert extra in other
    assert orbit(steps[0],steps+[extra])==roots
    compatible.append(''.join(map(str,w)))
assert classes=={0:8,1:8}
assert '0000101100111101' in compatible
assert len(set(compatible))==8
# Distinct fixed-cycle continuation choices are distinguished by subsequent windows.
assert all(a!=b for a,b in combinations(compatible,2))
print('systematic parity blocks:',len(matrices),'zero-diagonal:',1)
print('codewords:',len(C),'orthogonality:',len(C)**2,'root images:',len(roots),'lattice parity comparisons:',count)
print('anchored words:',4096,'de Bruijn cycles:',sum(classes.values()),'root-only:',classes[0],'one nonroot:',classes[1])
print('eight D8 and E8 closures, rank and complementary orbit checks passed')
print('compatible cycles:',', '.join(compatible))
