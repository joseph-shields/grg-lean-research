"""Pass 45: exact golden projective conjugacy, polar factors and root counterturn."""
from itertools import combinations, product
from fractions import Fraction
import sympy as s

x=s.symbols('x', positive=True)
phi=(1+s.sqrt(5))/2
alpha=1/phi
D=alpha**2
r=alpha/2
u=1-r
f=lambda z:1/(1+z)
c=lambda z:(z-alpha)/(z+phi)
inv=lambda y:(alpha+phi*y)/(1-y)

def eq(a,b):
    assert s.simplify(a-b)==0, (a,b)
for a,b in [(u-r,4*r*r),(u-r,D),(4*u*r+(u-r)**2,1),(c(f(x)),-D*c(x)),(inv(c(x)),x),(c(inv(x)),x),(c(0),-D),(s.diff(c(x),x),(phi+alpha)/(x+phi)**2),(s.diff(f(x),x).subs(x,alpha),-D)]:eq(a,b)
U=s.Matrix([[0,1],[1,1]])
R=s.Matrix([[-1,2],[2,1]])/s.sqrt(5)
B=s.Matrix([[2,1],[1,3]])/s.sqrt(5)
K=s.Matrix([[r,u],[u,r]])
for A,C in [(R*R,s.eye(2)),(R*B,U),(B*R,U),(U*U,B*B),(K*s.Matrix([1,1]),s.Matrix([1,1])),(K*s.Matrix([1,-1]),-D*s.Matrix([1,-1]))]:
    for a,b in zip(A,C):eq(a,b)
# Exact rational samples: f positive and alternates around alpha; work with
# x^2+x-1 sign, so no floating point or algebraic approximation is needed.
def sign(v):return (v>0)-(v<0)
num=0
for a,b in product(range(1,51),repeat=2):
    z=Fraction(a,b)
    z1=f(z)
    assert z1>0
    assert sign(z*z+z-1)==-sign(z1*z1+z1-1)
    num+=1
# Doubled coordinates for standard E8 roots.
roots=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        v=[0]*8;v[i]=a;v[j]=b;roots.add(tuple(v))
for v in product((-1,1),repeat=8):
    if v.count(-1)%2==0:roots.add(v)
assert len(roots)==240
S=lambda v:tuple(z for i in range(0,8,2) for z in (v[i+1],v[i]))
J=lambda v:tuple(z for i in range(0,8,2) for z in (-v[i+1],v[i]))
Jinv=lambda v:tuple(z for i in range(0,8,2) for z in (v[i+1],-v[i]))
seen=set();cycles=0
for v in roots:
    assert S(v) in roots and J(v) in roots
    assert S(S(v))==v and J(J(v))==tuple(-z for z in v)
    assert S(J(S(v)))==Jinv(v)
    w=v;orbit=set()
    for k in range(4):
        orbit.add(w);w1=J(w)
        assert sum((a-b)**2 for a,b in zip(w,w1))==16 # true squared distance 4
        w=w1
    assert w==v and len(orbit)==4
    if v not in seen:cycles+=1;seen.update(orbit)
assert cycles==60 and seen==roots
print('Exact symbolic golden identities, conjugacy, polar factors and normalized exchange: PASS')
print(f'{num} positive rational alternating-error checks: PASS')
print(f'{len(roots)} roots, {cycles} four-step cycles, {4*len(roots)} edge-distance checks: PASS')
