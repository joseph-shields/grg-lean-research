"""Pass 47: independent exact checks; no physical time calibration."""
from itertools import combinations, product
from collections import Counter
import sympy as s

def ck(ok, name):
    if not ok: raise AssertionError(name)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def J(a,sign=1): return tuple(t for i in range(0,8,2) for t in (-sign*a[i+1],sign*a[i]))
roots=set()
for i,j in combinations(range(8),2):
    for u,v in product((-2,2),repeat=2):
        a=[0]*8;a[i]=u;a[j]=v;roots.add(tuple(a))
roots.update(a for a in product((-1,1),repeat=8) if a.count(-1)%2==0)
ck(len(roots)==240,'root enumeration')
# Integer coordinates are doubled. Both signs of quarter-turn give squared physical step length 4.
for a in roots:
    for sign in (-1,1):
        b=J(a,sign)
        ck(b in roots and sum((x-y)**2 for x,y in zip(a,b))==16,'quarter turn step')
    counts=Counter()
    for word in product((-1,1),repeat=4):
        b=a
        for sign in word:b=J(b,sign)
        counts[b]+=1
        # An ordered record read by successive shifts recovers all four inputs.
        record=list(word); read=[]
        while record:read.append(record.pop(0))
        ck(tuple(read)==word,'ordered record inverse')
    ck(counts==Counter({a:8,tuple(-v for v in a):8}),'history fibres')
# Eight original generator normals (doubled coordinates).
e=s.eye(8)
g=[2*(e[:,i]-e[:,i+1]) for i in range(1,7)]+[2*(e[:,6]+e[:,7]),-s.ones(8,1)]
B=s.Matrix.hstack(*g); G=B.T*B/4
ck(G.det()==1,'finite Gram')
# Find dominant root for this basis and determine its coefficients exactly.
dom=[s.Matrix(a) for a in roots if all(v>=0 for v in B.T*s.Matrix(a))]
ck(len(dom)==1,'unique dominant root')
theta=dom[0]; m=B.inv()*theta
ck(all(v.is_Integer and v>0 for v in m),'highest root coefficients')
A=s.Matrix.hstack(-theta,B); H=A.T*A/4
marks=s.Matrix([1,*m]);ck(H.rank()==8 and H*marks==s.zeros(9,1),'affine null relation')
ck(all(H[i,j] in (0,-1) for i in range(9) for j in range(9) if i!=j),'affine Cartan')
U=s.Matrix([[0,1],[1,0]]); L=s.diag(G,U)
ck(L.det()==-1 and L.rank()==10,'dual null reader completion')
# Helix arclength: squared speed and identity on unrolled cylinder.
R,b,t=s.symbols('R b t',real=True); gamma=s.Matrix([R*s.cos(t),R*s.sin(t),b*t]); v=gamma.diff(t)
ck(s.trigsimp(v.dot(v))==R**2+b**2,'helix speed')
p=s.symbols('p',real=True);ck(s.simplify(4*s.pi**2*(R**2+(p/(2*s.pi))**2)-(p**2+4*s.pi**2*R**2))==0,'helix length')
# For every binary word of fixed length <=12, count endpoint vs fully retained word.
word_count=0
for n in range(1,13):
    c=Counter(sum(w)%4 for w in product((-1,1),repeat=n)); word_count+=2**n
    ck(len(c)==2 and set(c.values())=={2**(n-1)},'general fibre count')
print('240 roots; 480 root steps; 3840 four-step histories; '+str(word_count)+' word checks; finite Gram determinant 1; affine rank 8; marks',list(marks),'; dual completion determinant -1; helix identities PASS')
