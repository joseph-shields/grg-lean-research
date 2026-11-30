"""Exact preparation design and static response for an E8-indexed Abelian model.

The geometry and projector table are reconstructed from integer root coordinates.
The model is not a claim of an E8 Lie gauge symmetry or a realized apparatus.
No external data are fetched and no prior package is imported.
"""
from __future__ import annotations
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import math
import numpy as np

F = Fraction
LEVELS = (0, 28, 48, 58, 60)
RELATIONS = (2, 1, 0, -1, -2)
N = 240

@lru_cache(maxsize=1)
def geometry():
    roots = []
    for i, j in combinations(range(8), 2):
        for u, v in product((-2, 2), repeat=2):
            x = [0]*8; x[i] = u; x[j] = v; roots.append(x)
    for x in product((-1, 1), repeat=8):
        if sum(t == -1 for t in x) % 2 == 0: roots.append(x)
    roots = np.array(roots, dtype=np.int64)
    dots = roots @ roots.T
    if roots.shape != (N,8) or np.any(dots % 4):
        raise ArithmeticError('Root construction failed its exact type check.')
    relation = dots // 4
    counts = tuple(int(np.sum(relation[0] == s)) for s in RELATIONS)
    eye = np.eye(N, dtype=np.int64)
    L = counts[1]*eye - (relation == 1).astype(np.int64)
    scaled = []
    for level in LEVELS:
        num = eye.copy(); den = 1
        for other in LEVELS:
            if other != level:
                num = num @ (L-other*eye); den *= level-other
        numerator = N*num
        if np.any(numerator % den): raise ArithmeticError('Nonintegral scaled projector.')
        scaled.append(numerator//den)
    dims = tuple(int(np.trace(p)//N) for p in scaled)
    table = tuple(tuple(int(p[0, np.flatnonzero(relation[0] == s)[0]])
                        for s in RELATIONS) for p in scaled)
    for a in [roots,relation,L,*scaled]: a.setflags(write=False)
    return roots, relation, L, tuple(scaled), counts, dims, table

def mode_index(level: int) -> int:
    if isinstance(level,bool) or level not in LEVELS[1:]:
        raise ValueError('Choose one screened level: 28, 48, 58 or 60.')
    return LEVELS.index(level)

def coefficients(level: int):
    j = mode_index(level); counts,dims,C = geometry()[4:]
    return tuple(F(n*c,N*dims[j]) for n,c in zip(counts,C[j]))

def balanced_pair(level: int):
    j = mode_index(level); counts,dims,C = geometry()[4:]
    plus = tuple(F(n*(dims[j]+c),N*dims[j]) for n,c in zip(counts,C[j]))
    minus = tuple(F(n*(dims[j]-c),N*dims[j]) for n,c in zip(counts,C[j]))
    return plus,minus,F(2)

def optimal_pair(level: int):
    a = coefficients(level)
    positive = sum((max(x,F(0)) for x in a),F(0))
    if positive <= 0: raise ArithmeticError('No nonconstant contrast.')
    return (tuple(max(x,F(0))/positive for x in a),
            tuple(max(-x,F(0))/positive for x in a),1/positive)

def pure_mode_interval(level: int):
    j=mode_index(level); C=geometry()[6][j];d=geometry()[5][j]
    return -F(d,max(C)), -F(d,min(C))

def validate_probability(p):
    p = np.asarray(p,dtype=float)
    if p.shape != (5,) or not np.all(np.isfinite(p)) or np.any(p < 0):
        raise ValueError('Five finite nonnegative class probabilities required.')
    if not math.isclose(float(p.sum()),1,rel_tol=0,abs_tol=2e-13):
        raise ValueError('Class probabilities must sum to one.')
    return p

def pair_matrix(p):
    p=validate_probability(p); relation=geometry()[1]; counts=geometry()[4]
    out=np.zeros((N,N))
    for prob,s,n in zip(p,RELATIONS,counts): out[relation==s]=prob/(N*n)
    return out

def inverse_transform():
    counts,dims,C=geometry()[4:]
    return np.array([[float(F(n*c,N*d)) for n,c in zip(counts,row)]
                     for d,row in zip(dims,C)])

def orthogonal_transform():
    counts,dims,C=geometry()[4:]
    return np.asarray(C,float)*np.sqrt(np.asarray(counts)[None,:]/(N*np.asarray(dims)[:,None]))

def pinning(a):
    a=F(a)
    if a<=0:raise ValueError('Pinning depth must be positive.')
    counts,dims,C=geometry()[4:]
    perclass=tuple(sum((F(C[j][s],N)/(a+l) for j,l in enumerate(LEVELS)),F(0))
                   for s in range(5))
    D=sum((F(d,N)/(a+l)**2 for d,l in zip(dims,LEVELS)),F(0))
    prob=tuple(g*g/D for g in perclass)
    h=tuple(sum((F(n*c,d)*v for n,c,v in zip(counts,row,prob)),F(0))
            for row,d in zip(C,dims))
    return {'probabilities_per_vertex':prob,'attenuation':h,
            'defect_strength':1/perclass[0]}

def profile_matrix(a):
    values=pinning(a)['probabilities_per_vertex'];rel=geometry()[1]
    out=np.zeros((N,N))
    for s,v in zip(RELATIONS,values):out[rel==s]=float(v)
    return out

def rates(mu:float,eta:float,zeta:float=0):
    vals=np.array([mu,eta,zeta],float)
    if not np.all(np.isfinite(vals)) or mu<=0 or eta<0 or zeta<0:
        raise ValueError('Require finite mu>0 and eta,zeta>=0.')
    levels=np.array(LEVELS[1:],float)
    return mu*np.sqrt(levels/(1+eta*levels+zeta*levels**2))

def ball_factor(x):
    x=np.asarray(x,dtype=float)
    if np.any(x<0) or not np.all(np.isfinite(x)) or np.any(x>600):
        raise ValueError('Require finite 0<=kappa*radius<=600 in this float implementation.')
    # Stable analytic power series near zero; no physical approximation to the theorem.
    y=x*x; small=x<.1; out=np.empty_like(x)
    out[small]=1+y[small]/10+y[small]**2/280+y[small]**3/15120+y[small]**4/1330560
    z=x[~small];out[~small]=3*(z*np.cosh(z)-np.sinh(z))/z**3
    return out

def responses(R, mu=1., eta=.05, a=None, b=None, radius_a=0., radius_b=0., zeta=0.):
    R=np.asarray(R,float)
    if not np.all(np.isfinite([radius_a,radius_b])) or min(radius_a,radius_b)<0:
        raise ValueError('Finite nonnegative source radii required.')
    if not np.all(np.isfinite(R)) or np.any(R<=radius_a+radius_b):
        raise ValueError('Sources must be strictly separated: R>radius_a+radius_b.')
    k=rates(mu,eta,zeta);levels=np.array(LEVELS[1:],float)
    amplitude=1/(1+eta*levels+zeta*levels**2)
    for depth in (a,b):
        if depth is not None:amplitude*=np.array([float(v) for v in pinning(depth)['attenuation'][1:]])
    with np.errstate(over='ignore', invalid='ignore'):
        amplitude*=ball_factor(k*radius_a)*ball_factor(k*radius_b)
    if not np.all(np.isfinite(amplitude)):
        raise ValueError('Finite-source amplitude exceeds this floating-point implementation range.')
    return np.exp(-R[...,None]*k)*amplitude

def class_means(R,**kwargs):
    f=responses(R,**kwargs)
    return 1+f@np.array(geometry()[6][1:],float)

def paired_signal(level,R,design='optimal',**kwargs):
    if design not in ('optimal','balanced'):raise ValueError('Unknown preparation design.')
    pp,pm,D=optimal_pair(level) if design=='optimal' else balanced_pair(level)
    Y=class_means(R,**kwargs)
    yp=Y@np.array(pp,float);ym=Y@np.array(pm,float)
    return (yp-ym)/float(D)

def paired_variance(level,R,design='optimal',sigma=0.,**kwargs):
    if design not in ('optimal','balanced'):raise ValueError('Unknown preparation design.')
    if not math.isfinite(sigma) or sigma<0:raise ValueError('Nonnegative instrumental standard deviation required.')
    pp,pm,D=optimal_pair(level) if design=='optimal' else balanced_pair(level)
    Y=class_means(float(R),**kwargs); v=[]
    for p in (pp,pm):
        p=np.array(p,float); m=float(p@Y);v.append(float(p@((Y-m)**2))+sigma*sigma)
    # This coefficient divided by TOTAL trial count gives variance for equal sign counts.
    return 2*sum(v)/float(D)**2

def rate_from_pair(R1,R2,signal1,signal2):
    vals=np.array([R1,R2,signal1,signal2],float)
    if not np.all(np.isfinite(vals)) or R2<=R1 or min(signal1,signal2)<=0:
        raise ValueError('Ordered distances and positive finite signals required.')
    return (math.log(signal1)-math.log(signal2))/(R2-R1)

def rate_error_bound(R1,R2,eps1,eps2):
    if not np.all(np.isfinite([R1,R2,eps1,eps2])) or R2<=R1 or not 0<=eps1<1 or not 0<=eps2<1:
        raise ValueError('Require ordered distances and relative bounds in [0,1).')
    return max(math.log1p(eps2)-math.log1p(-eps1),
               math.log1p(eps1)-math.log1p(-eps2))/(R2-R1)

def optimal_allocation(level,sigma):
    sigma=np.asarray(sigma,float)
    if sigma.shape!=(5,) or np.any(sigma<=0) or not np.all(np.isfinite(sigma)):
        raise ValueError('Five strictly positive standard deviations required.')
    v=np.abs(np.array(coefficients(level),float))*sigma
    total=float(v.sum())
    return v/total,total**2

def range_residuals(k):
    k=np.asarray(k,float)
    if k.shape!=(4,) or np.any(k<=0) or not np.all(np.isfinite(k)):
        raise ValueError('Four finite positive assigned inverse ranges required.')
    return np.array([[7,-36,29,0],[0,4,-29,25]],float)@(1/k**2)

def source_parameters(k1,k2,level1=28,level2=48):
    mode_index(level1);mode_index(level2)
    if level1==level2 or min(k1,k2)<=0 or not np.all(np.isfinite([k1,k2])):
        raise ValueError('Distinct levels and finite positive rates required.')
    x=np.array([1/level1,1/level2]);y=np.array([1/k1**2,1/k2**2])
    slope=(y[0]-y[1])/(x[0]-x[1]);intercept=y[0]-slope*x[0]
    if slope<=0 or intercept < -1e-12*max(1.,abs(slope)):
        raise ValueError('No admitted positive-scale, nonnegative-eta model fits these rates.')
    return math.sqrt(1/slope),max(0.,intercept/slope)
