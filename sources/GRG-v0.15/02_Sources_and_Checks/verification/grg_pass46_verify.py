from itertools import combinations, product
from collections import Counter, deque
from fractions import Fraction as F
from math import comb

# Doubled coordinates: actual root is v/2, squared norm 2.
def dot(v,w): return sum(a*b for a,b in zip(v,w))
def refl(v,a):
    k, rem = divmod(dot(v,a),4)
    assert rem==0
    return tuple(x-k*y for x,y in zip(v,a))
def diag(i,j,s=1,t=-1):
    return tuple(2*s if k==i else 2*t if k==j else 0 for k in range(8))
def orbit(seed,gens):
    d={seed:0}; q=deque([seed])
    while q:
        v=q.popleft()
        for g in gens:
            w=refl(v,g)
            if w not in d: d[w]=d[v]+1; q.append(w)
    return d
def det(a):
    a=[list(map(F,r)) for r in a]; ans=F(1)
    for i in range(len(a)):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None:return F(0)
        if k!=i:a[i],a[k]=a[k],a[i];ans=-ans
        p=a[i][i];ans*=p
        for k in range(i+1,len(a)):
            c=a[k][i]/p
            for j in range(i,len(a)):a[k][j]-=c*a[i][j]
    return ans
h=(1,)*8
D={diag(i,j,s,t) for i,j in combinations(range(8),2) for s,t in product((-1,1),repeat=2)}
H=orbit(h,D)
assert Counter(H.values())=={k:comb(8,2*k) for k in range(5)}
R=D|set(H);assert len(D)==112 and len(H)==128 and len(R)==240
for v in R:
    assert dot(v,v)==8
    assert Counter(dot(v,a) for a in R)=={-8:1,-4:56,0:126,4:56,8:1}
    for a in R: assert refl(v,a) in R
G9=[diag(i,i+1) for i in range(7)]+[diag(6,7,1,1),(-1,)*8]
assert set(orbit(h,G9))==R and max(orbit(h,G9).values())==15
removals=[len(orbit(h,G9[:i]+G9[i+1:])) for i in range(9)]
assert [i for i,n in enumerate(removals) if n==240]==[0]
G=G9[1:];O=orbit(h,G);assert set(O)==R and max(O.values())==29
assert [sum(n<=k for n in O.values()) for k in (0,4,9,14,21,29)]==[1,19,112,180,222,240]
Gm=[[F(dot(a,b),4) for b in G] for a in G];assert det(Gm)==1
assert all(Gm[i][j] in (-1,0) for i in range(8) for j in range(8) if i!=j)
adj=[[j for j in range(8) if Gm[i][j]==-1] for i in range(8)]
center=next(i for i in range(8) if len(adj[i])==3)
arms=[]
for j in adj[center]:
    prev,cur,n=center,j,1
    while len(adj[cur])>1:
        prev,cur=cur,next(k for k in adj[cur] if k!=prev);n+=1
    arms.append(n)
assert sorted(arms)==[1,2,4]
# Binary construction, independent shortest vector enumeration.
C={(u+tuple((sum(u)-b)%2 for b in u)) for u in product((0,1),repeat=4)}
Z={tuple(s*2 if i==j else 0 for i in range(8)) for j in range(8) for s in (-1,1)}
for c in C:
    if sum(c)==4:
        for sig in product((-1,1),repeat=4):
            it=iter(sig);Z.add(tuple(next(it) if b else 0 for b in c))
def image(z):
    y=tuple(v for i in range(4) for v in (z[i]+z[i+4],z[i]-z[i+4]))
    return y[:-1]+(-y[-1],)
def inverse(y):
    y=y[:-1]+(-y[-1],)
    a=[];b=[]
    for i in range(0,8,2):
        assert (y[i]+y[i+1])%2==0 and (y[i]-y[i+1])%2==0
        a.append((y[i]+y[i+1])//2);b.append((y[i]-y[i+1])//2)
    return tuple(a+b)
assert len(Z)==240 and {image(z) for z in Z}==R
for z in Z:
    assert inverse(image(z))==z
    for w in Z:assert dot(image(z),image(w))==2*dot(z,w)
# Full lattice inverse on representative finite boxes (not a proof by enumeration).
nz=ny=0
for z in product(range(-2,3),repeat=8):
    if tuple(x%2 for x in z) in C:
        y=image(z);assert len({v%2 for v in y})==1 and sum(y)%4==0
        assert inverse(y)==z;nz+=1
for y in product(range(-2,3),repeat=8):
    if len({v%2 for v in y})==1 and sum(y)%4==0:
        z=inverse(y);assert tuple(v%2 for v in z) in C and image(z)==y;ny+=1
print('midpoint levels',sorted(Counter(H.values()).items()))
print('nine generator deletions',removals)
print('eight-generator depth',max(O.values()),'Gram determinant',det(Gm),'arms',sorted(arms))
print('root correspondence 240; reflection closure 57600; inner product checks 57600; lattice box checks',nz,ny)
