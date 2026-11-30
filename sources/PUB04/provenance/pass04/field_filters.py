"""Positive source-pair filters for the specified E8-indexed quadratic response.

No measured data or fitted physical particle assignments are supplied. Distances
are in one declared model length unit; mu is its inverse. This module does not
import code from the historical packages.
"""
from __future__ import annotations
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, product
import numpy as np

N = 240
LEVELS = (0,28,48,58,60)
DIMS = (1,8,35,112,84)
RELATIONS = (2,1,0,-1,-2)
COUNTS = (1,56,126,56,1)
# c[mode,relation] = 240 times the corresponding spectral-projector entry.
C_CELLS = ((1,1,1,1,1),(8,4,0,-4,-8),(35,5,-5,5,35),
           (112,-4,0,4,-112),(84,-6,4,-6,84))

@lru_cache(maxsize=1)
def geometry():
    roots=[]
    for i,j in combinations(range(8),2):
        for si,sj in product((-2,2),repeat=2):
            v=[0]*8;v[i]=si;v[j]=sj;roots.append(v)
    for signs in product((-1,1),repeat=8):
        if signs.count(-1)%2==0:roots.append(list(signs))
    roots=np.asarray(roots,dtype=np.int64)
    gram4=roots@roots.T
    if np.any(gram4%4):raise ArithmeticError('Unexpected nonintegral root inner product.')
    rel=gram4//4
    L=56*np.eye(N,dtype=np.int64)-(rel==1).astype(np.int64)
    cs=[]
    for row in C_CELLS:
        C=np.zeros((N,N),dtype=np.int64)
        for s,val in zip(RELATIONS,row):C[rel==s]=val
        cs.append(C)
    return roots,rel,L,tuple(cs)

def mode_index(level:int)->int:
    if level not in LEVELS[1:]:raise ValueError('Select one of 28,48,58,60.')
    return LEVELS.index(level)

def class_probabilities(level:int,sign:int):
    """Exact probabilities of five relative-root classes, after i is uniform."""
    j=mode_index(level)
    if sign not in (-1,1):raise ValueError('sign must be -1 or +1.')
    d=DIMS[j]
    return tuple(F(n*(d+sign*c),N*d) for n,c in zip(COUNTS,C_CELLS[j]))

def pair_distribution(level:int,sign:int):
    j=mode_index(level)
    if sign not in (-1,1):raise ValueError('sign must be -1 or +1.')
    return (DIMS[j]+sign*geometry()[3][j])/(N*N*DIMS[j])

def rates(mu:float,eta:float,zeta:float=0.):
    if not (np.isfinite(mu) and mu>0 and np.isfinite(eta) and eta>=0
            and np.isfinite(zeta) and zeta>=0):
        raise ValueError('Require finite mu>0, eta>=0, zeta>=0.')
    lam=np.asarray(LEVELS[1:],dtype=float)
    z=1+eta*lam+zeta*lam**2
    return mu*np.sqrt(lam/z)

def ball_factor(x):
    x=np.asarray(x,dtype=float)
    if np.any(x<0) or not np.all(np.isfinite(x)):raise ValueError('Require finite x>=0.')
    y=x*x
    small=x<1e-3
    out=np.empty_like(x)
    out[small]=1+y[small]/10+y[small]**2/280+y[small]**3/15120
    xx=x[~small]
    out[~small]=3*(xx*np.cosh(xx)-np.sinh(xx))/xx**3
    return out

def exact_pinning(a:F):
    """Five per-vertex probabilities and five eigenvalues of the defect profile map."""
    a=F(a)
    if a<=0:raise ValueError('Require positive rational a.')
    g=tuple(sum((F(C_CELLS[j][s],N)/(a+lam) for j,lam in enumerate(LEVELS)),F(0)) for s in range(5))
    norm2=sum((F(d,N)/(a+lam)**2 for d,lam in zip(DIMS,LEVELS)),F(0))
    q=tuple(x*x/norm2 for x in g)
    h=tuple(sum((F(n*c,d)*v for n,c,v in zip(COUNTS,row,q)),F(0)) for d,row in zip(DIMS,C_CELLS))
    defect=F(N)/sum((F(d)/(a+lam) for d,lam in zip(DIMS,LEVELS)),F(0))
    return {'a':a,'probabilities_per_vertex':q,'mode_attenuation':h,'defect_over_hopping':defect,
            'vertex_probability':q[0],'same_source_residues':tuple(F(d)*v*v for d,v in zip(DIMS,h))}

def profile_matrix(a:F):
    obj=exact_pinning(a); rel=geometry()[1]
    out=np.zeros((N,N),dtype=float)
    for s,v in zip(RELATIONS,obj['probabilities_per_vertex']):out[rel==s]=float(v)
    return out

def response_modes(R,mu:float,eta:float,a:F|None=None,b:F|None=None,
                   radius_a:float=0.,radius_b:float=0.,zeta:float=0.):
    R=np.asarray(R,dtype=float)
    if min(radius_a,radius_b)<0 or np.any(R<=radius_a+radius_b):
        raise ValueError('Separated spherical sources require R>radius_a+radius_b.')
    lam=np.asarray(LEVELS[1:],float);k=rates(mu,eta,zeta)
    H=np.ones(4)
    if a is not None:H*=np.array([float(x) for x in exact_pinning(a)['mode_attenuation'][1:]])
    if b is not None:H*=np.array([float(x) for x in exact_pinning(b)['mode_attenuation'][1:]])
    H*=ball_factor(k*radius_a)*ball_factor(k*radius_b)/(1+eta*lam+zeta*lam**2)
    return H*np.exp(-R[...,None]*k)

def five_class_observable(R,**kwargs):
    f=response_modes(R,**kwargs)
    return 1+np.asarray(C_CELLS[1:],float).T@f

def paired_moments(level:int,R:float,**kwargs):
    y=five_class_observable(R,**kwargs)
    means=[];variances=[]
    for sign in (1,-1):
        p=np.array([float(v) for v in class_probabilities(level,sign)])
        mean=float(p@y); var=float(p@((y-mean)**2))
        means.append(mean);variances.append(var)
    return {'mean_plus':means[0],'mean_minus':means[1],
            'half_difference':(means[0]-means[1])/2,
            'variance_plus':variances[0],'variance_minus':variances[1],
            'variance_half_difference_times_n':sum(variances)/4}

def rate_from_two_readings(R1:float,R2:float,d1:float,d2:float):
    """d_i are half-differences of R_i*V_i divided by common charge factor."""
    if not R2>R1 or not d1>0 or not d2>0:raise ValueError('Need R2>R1 and positive paired signals.')
    return -np.log(d2/d1)/(R2-R1)

def range_nulls(k):
    k=np.asarray(k,dtype=float)
    if k.shape!=(4,) or np.any(k<=0):raise ValueError('Four positive assigned rates required.')
    A=np.array([[7,-36,29,0],[0,4,-29,25]],float)
    return A@(1/k**2)

def reconstruct_parameters(k1:float,k2:float,level1:int=28,level2:int=48):
    if min(k1,k2)<=0 or level1==level2:raise ValueError('Need distinct assigned levels and positive rates.')
    mu2=(1/level1-1/level2)/(1/k1**2-1/k2**2)
    if mu2<=0:raise ValueError('No positive mu squared is supported.')
    eta=mu2/k1**2-1/level1
    return {'mu':float(np.sqrt(mu2)),'eta':float(eta)}

def class_mode_transform():
    """Rows recover common coefficient and four screened coefficients from five class means."""
    C=np.asarray(C_CELLS,float)
    return C*np.asarray(COUNTS)[None,:]/(N*np.asarray(DIMS)[:,None])

def weighted_orthogonal_transform():
    """Orthogonal map from population-weighted class means to sqrt(d)*mode coefficients."""
    return np.asarray(C_CELLS,float)*np.sqrt(np.asarray(COUNTS)[None,:]/(N*np.asarray(DIMS)[:,None]))
