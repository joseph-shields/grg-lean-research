"""Scoped checks of new explanatory calculations, not physical model verification."""
from fractions import Fraction as F
from itertools import product
import math
import numpy as np
counts={}
count=0
for b,z in product([0.1,1,2,10,100],[0.1,1,5,10,100,1000]):
    theta=2*math.atan(b/(2*z))
    assert math.isclose(b/(2*math.tan(theta/2)),z,rel_tol=1e-12)
    count+=1
counts['parallax inversion']=count
count=0
for k in range(-10,11):
    A=np.array([[1,k],[0,1]],dtype=np.int64)
    assert round(np.linalg.det(A))==1
    G=A.T@A
    assert G.tolist()==[[1,k],[k,1+k*k]]
    s=np.linalg.svd(A,compute_uv=False)
    assert math.isclose(s.prod(),1,rel_tol=1e-12)
    count+=1
counts['shear / Gram / area']=count
for eps in [0,1e-3,0.01,0.1,0.5,1.0]:
    A=np.diag([1.,1.,eps]); assert np.linalg.matrix_rank(A)==(2 if eps==0 else 3)
    assert np.allclose(np.linalg.svd(A,compute_uv=False),[1,1,eps])
counts['compression']=6
count=0
for r,phi in product([0.1,1,2,3,5,8,100],[math.pi/6,math.pi/2,math.pi,2*math.pi]):
    assert math.isclose((1/r)**2*phi*r*r/2,phi/2,rel_tol=1e-12); count+=1
counts['sector curvature-area']=count
count=0
for k in [-2,-1,-.5,0,.5,1,2]:
    for l,r,h in [(0,1,1),(-1,2,.5),(1,1.5,2)]:
        area=h*(r-l) if k==0 else h*(math.exp(k*r)-math.exp(k*l))/k
        loop=-h*k*(math.exp(k*r)-math.exp(k*l))
        assert math.isclose(loop,-k*k*area,rel_tol=1e-12,abs_tol=1e-12); count+=1
counts['area holonomy']=count
rng=np.random.default_rng(59); count=0
for _ in range(100):
    X=rng.integers(-5,6,(3,3)).astype(float); V=rng.integers(-5,6,(3,3)).astype(float)
    if abs(np.linalg.det(X))<1e-9: continue
    G=X.T@X; D=X.T@V+V.T@X; W=X.T@V-V.T@X
    assert np.allclose(X@np.linalg.solve(G,(D+W)/2),V,atol=1e-8); count+=1
counts['tidal reconstruction identity']=count
count=0
for phase in np.linspace(0,2*np.pi,33):
    f=np.array([1.,2.,3.]); g=np.exp(1j*phase)*f
    C=abs(np.vdot(f,g))/(np.linalg.norm(f)*np.linalg.norm(g)); assert math.isclose(C,1,rel_tol=1e-12)
    assert math.isclose(np.linalg.norm(f+g)**2,np.linalg.norm(f)**2+np.linalg.norm(g)**2+2*np.vdot(f,g).real,abs_tol=1e-10); count+=1
counts['spectral comparison']=count
count=0
for _ in range(30):
    M=rng.integers(-9,10,(5,5)); J=M-M.T; S=rng.integers(-3,4,5); d=J.sum(axis=0)+S
    for mask in range(1,32):
        U=[i for i in range(5) if mask>>i&1]; O=[j for j in range(5) if not (mask>>j&1)]
        assert d[U].sum()==J[np.ix_(O,U)].sum()+S[U].sum(); count+=1
counts['reciprocal flux']=count
print(counts); print('Total scoped checks:',sum(counts.values()))
