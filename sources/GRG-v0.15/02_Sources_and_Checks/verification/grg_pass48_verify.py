"""Pass 48: exact algebra, illustrative metric and probe comparison.
No measurement or physical source law is inferred from these checks.
"""
import sympy as s
import math
from itertools import product
J=s.Matrix([[0,-1],[1,0]])
I=s.eye(2); Z=s.zeros(2)
a=s.symbols('alpha', real=True)
rot=lambda t:s.cos(t)*I+s.sin(t)*J
T=lambda t:s.diag(rot(t),rot(-t))
S=Z.row_join(I).col_join(I.row_join(Z))
assert s.simplify(S*T(a)*S*T(-a)-T(-2*a))==s.zeros(4)
assert T(-s.pi)==-s.eye(4)
assert s.simplify(T(-2*a).diff(a).subs(a,0)+2*s.diag(J,-J))==s.zeros(4)
# Levi-Civita connection and Gaussian curvature, coordinates x,y.
x,y,k=s.symbols('x y k', real=True)
f=s.exp(k*x); g=s.diag(1,f**2); gi=g.inv(); coords=[x,y]
Gamma=[[[s.simplify(sum(gi[i,l]*(s.diff(g[l,j],coords[m])+s.diff(g[l,m],coords[j])-s.diff(g[j,m],coords[l]))/2 for l in range(2))) for m in range(2)] for j in range(2)] for i in range(2)]
assert Gamma[0][1][1]==-k*f**2 and Gamma[1][0][1]==k and Gamma[1][1][0]==k
Rxyxy=s.simplify(g[0,0]*(s.diff(Gamma[0][1][1],x)-s.diff(Gamma[0][0][1],y)+sum(Gamma[0][0][l]*Gamma[l][1][1]-Gamma[0][1][l]*Gamma[l][0][1] for l in range(2))))
assert s.simplify(Rxyxy/f**2)==-k**2
# Exact area/connection integral including symbolic nonzero k; k=0 separately.
l,r,h,kn=s.symbols('l r h kn',real=True,nonzero=True)
area=h*(s.exp(kn*r)-s.exp(kn*l))/kn
omega=h*kn*(s.exp(kn*r)-s.exp(kn*l))
assert s.simplify(omega-kn**2*area)==0
count=0
for kval,left,width,height in product([-2,-1,0,1,2],[-1,0,1],[.1,.2,.4],[.1,.3,.5]):
    right=left+width
    A=height*width if kval==0 else height*math.exp(kval*left)*math.expm1(kval*width)/kval
    W=height*kval*(math.exp(kval*right)-math.exp(kval*left))
    assert math.isclose(W,kval*kval*A,rel_tol=1e-12,abs_tol=1e-12)
    count+=1
# Probe example: first coordinate common, second mismatch, third invisible.
R1=s.Matrix([[1,1,0]]); R2=s.Matrix([[1,-1,0]])
M=(R1-R2).T*(R1-R2)
assert M==s.diag(0,4,0)
assert s.Matrix.vstack(R1,R2).nullspace()==[s.Matrix([0,0,1])]
P=s.diag(1,0,0)
assert P*P==P and P.T==P and (R1-R2)*P==s.zeros(1,3)
# Coherent controlled loop, probe e1; reduced relationship spectrum.
v=s.Matrix([1,0]); w=rot(-2*a)*v
rho=s.Matrix([[1,(v.T*w)[0]],[(w.T*v)[0],1]])/2
assert s.simplify(rho.det()-s.sin(2*a)**2/4)==0
assert rho.subs(a,s.pi/4)==I/2
assert rho.subs(a,s.pi/2)==s.Matrix([[1,-1],[-1,1]])/2
# A coherent versus incoherent preparation of the relationship is distinguished at pi/2.
X=s.Matrix([[0,1],[1,0]])
assert s.trace(X*rho.subs(a,s.pi/2))==-1 and s.trace(X*I/2)==0
print('Symbolic commutator, metric curvature, exact area/transport identity, probe projector and controlled-loop density matrix passed.')
print(f'{count} rectangle parameter checks passed (including flat and reversed k cases).')
