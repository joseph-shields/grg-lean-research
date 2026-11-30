"""Finite secular quadrupole readout and reconstruction.

Model: Phi = -mu/r - 3 x.T Q x/(2 r**5), Q real symmetric trace-free.
Only already-separated leading secular measurements are used. No astronomical
observations, source choices, or inferred ephemerides are provided by this module.
"""
from __future__ import annotations
from dataclasses import dataclass
import numpy as np
from numpy.typing import ArrayLike, NDArray

FloatArray = NDArray[np.float64]


def unit(x: ArrayLike) -> FloatArray:
    a = np.asarray(x, dtype=float)
    if a.shape != (3,) or not np.isfinite(a).all() or np.linalg.norm(a) == 0:
        raise ValueError('A finite nonzero three-vector is required.')
    return a / np.linalg.norm(a)


def normals(x: ArrayLike) -> FloatArray:
    a = np.asarray(x, dtype=float)
    if a.ndim != 2 or a.shape[1] != 3 or len(a) == 0:
        raise ValueError('A nonempty N by 3 array of directions is required.')
    return np.array([unit(n) for n in a])


def basis() -> FloatArray:
    bs = [np.diag([1., -1., 0.])/np.sqrt(2),
          np.diag([1., 1., -2.])/np.sqrt(6)]
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        b = np.zeros((3, 3)); b[i, j] = b[j, i] = 1/np.sqrt(2)
        bs.append(b)
    return np.array(bs)


def tensor(v: ArrayLike) -> FloatArray:
    a = np.asarray(v, dtype=float)
    if a.shape != (5,) or not np.isfinite(a).all():
        raise ValueError('Five finite tensor coordinates are required.')
    return np.einsum('a,aij->ij', a, basis())


def coefficients(q: ArrayLike) -> FloatArray:
    q = np.asarray(q, dtype=float)
    if q.shape != (3, 3) or not np.isfinite(q).all():
        raise ValueError('A finite 3 by 3 tensor is required.')
    tol = 1e-11 * max(1., np.linalg.norm(q))
    if np.linalg.norm(q-q.T) > tol or abs(np.trace(q)) > tol:
        raise ValueError('Tensor must be symmetric and trace-free.')
    return np.einsum('aij,ij->a', basis(), q)


def tangent_basis(n: ArrayLike) -> FloatArray:
    n = unit(n)
    seed = np.eye(3)[np.argmin(abs(n))]
    u = unit(seed - n*(seed@n))
    return np.stack([u, np.cross(n, u)], axis=1)


def plane_readout(q: ArrayLike, n: ArrayLike) -> FloatArray:
    coefficients(q); n = unit(n); q = np.asarray(q, dtype=float)
    return q@n - n*(n@q@n)


def apsidal_readout(q: ArrayLike, n: ArrayLike) -> float:
    coefficients(q); n = unit(n)
    return float(n@np.asarray(q)@n)


def design(ns: ArrayLike, *, full: bool = False, tangent: bool = True) -> FloatArray:
    ns = normals(ns); blocks = []
    for n in ns:
        b = np.stack([e@n if full else plane_readout(e, n) for e in basis()], axis=1)
        if tangent and not full:
            b = tangent_basis(n).T@b
        blocks.append(b)
    return np.vstack(blocks)


def icosahedron() -> FloatArray:
    p = (1+np.sqrt(5))/2
    return normals([[0,1,p],[0,1,-p],[1,p,0],[1,-p,0],[p,0,1],[p,0,-1]])


def balanced_inverse(ns: ArrayLike, readings: ArrayLike) -> FloatArray:
    ns = normals(ns); y = np.asarray(readings, dtype=float)
    if ns.shape != (6,3) or y.shape != (6,3) or not np.isfinite(y).all():
        raise ValueError('Six normals and six Cartesian tangent readings are required.')
    d = design(ns)
    if not np.allclose(d.T@d, 1.2*np.eye(5), atol=1e-10, rtol=1e-10):
        raise ValueError('The declared balanced design identity does not hold.')
    # Projection implements the proper adjoint even if input errors have a normal component.
    y = y-np.einsum('ij,ij->i', y, ns)[:,None]*ns
    return (5/12)*sum((np.outer(v,n)+np.outer(n,v) for v,n in zip(y,ns)),np.zeros((3,3)))


def full_pair_spectrum(c: float) -> FloatArray:
    if not np.isfinite(c) or not 0 <= c <= 1:
        raise ValueError('Use absolute cosine in [0,1].')
    s = np.sqrt(1+3*c*c)
    return np.sort([1., (1+c)/2, (1-c)/2, (2+s)/3, (2-s)/3])


def recover_two_full(ns: ArrayLike, values: ArrayLike, tol: float=1e-10) -> FloatArray:
    ns = normals(ns); v = np.asarray(values, dtype=float)
    if ns.shape != (2,3) or v.shape != (2,3) or not np.isfinite(v).all():
        raise ValueError('Two unit normals and their full Qn readings are required.')
    c = float(ns[0]@ns[1]); sine = np.sqrt(max(0.,1-c*c))
    if sine < 1e-10:
        raise ValueError('Parallel normals do not recover a general quadrupole.')
    e1=ns[0]; e2=(ns[1]-c*e1)/sine; e3=np.cross(e1,e2)
    frame=np.stack([e1,e2,e3],axis=1)
    p=frame.T@v[0]; z=frame.T@((v[1]-c*v[0])/sine)
    if abs(p[1]-z[0])>tol*max(1.,np.linalg.norm(v)):
        raise ValueError('Readings violate the symmetric-tensor consistency condition.')
    q=np.array([[p[0],p[1],p[2]],[p[1],z[1],z[2]],[p[2],z[2],-p[0]-z[1]]])
    return frame@q@frame.T


@dataclass
class Fit:
    coefficients: FloatArray
    covariance: FloatArray
    residual: FloatArray
    information: FloatArray
    singular_values: FloatArray
    residual_dof: int


def fit(d: ArrayLike, values: ArrayLike, covariance: ArrayLike | None = None,
        nuisance: ArrayLike | None = None) -> Fit:
    """Known-covariance least squares after profiling a supplied nuisance subspace.

    A positive singular-value threshold is a numerical diagnostic, not an exact
    proof of structural rank. Raises on unresolved quadrupole directions.
    """
    d=np.asarray(d,dtype=float); y=np.asarray(values,dtype=float)
    if d.ndim!=2 or d.shape[1]!=5 or y.shape!=(d.shape[0],) or not np.isfinite(d).all() or not np.isfinite(y).all():
        raise ValueError('Require a finite M by 5 design and M-vector of readings.')
    m=len(y)
    cov=np.eye(m) if covariance is None else np.asarray(covariance,dtype=float)
    if cov.shape!=(m,m) or not np.isfinite(cov).all() or not np.allclose(cov,cov.T):
        raise ValueError('Covariance must be finite symmetric M by M.')
    try: ch=np.linalg.cholesky(cov)
    except np.linalg.LinAlgError as ex: raise ValueError('Covariance must be positive definite.') from ex
    a=np.linalg.solve(ch,d); z=np.linalg.solve(ch,y)
    b=np.empty((m,0)) if nuisance is None else np.asarray(nuisance,dtype=float)
    if b.ndim!=2 or b.shape[0]!=m or not np.isfinite(b).all():
        raise ValueError('Nuisance columns must be finite and match the observation count.')
    if b.shape[1]:
        b=np.linalg.solve(ch,b)
        u,s,_=np.linalg.svd(b,full_matrices=False)
        rb=int(np.sum(s>1e-12*max(1.,s[0])))
        proj=np.eye(m)-u[:,:rb]@u[:,:rb].T
    else: rb=0;proj=np.eye(m)
    a=proj@a;z=proj@z
    u,s,vt=np.linalg.svd(a,full_matrices=False)
    rank=int(np.sum(s>1e-12*max(1.,s[0])))
    if rank<5: raise ValueError(f'Task is not identifiable: {rank} of 5 directions survive.')
    inv=(vt.T/s)@u.T
    q=inv@z; inf=a.T@a
    return Fit(q,inv@inv.T,z-a@q,inf,s,m-rb-5)


def secular_rates(q: ArrayLike, n: ArrayLike, mu: float, a: float, e: float):
    coefficients(q);n=unit(n)
    if not np.isfinite([mu,a,e]).all() or mu<=0 or a<=0 or not 0<=e<1:
        raise ValueError('Require finite mu,a>0 and 0<=e<1.')
    h=np.sqrt(mu*a*(1-e*e)); C=3/(4*a**3*(1-e*e)**1.5)
    nodal=-2*C/h*np.cross(n,np.asarray(q)@n)
    # At e=0 the scalar is only a formal limit; it is not an observed periapsis.
    apsidal=None if e==0 else -3*C/h*apsidal_readout(q,n)
    return nodal,apsidal


def acceleration(x: ArrayLike, mu: float, q: ArrayLike) -> FloatArray:
    coefficients(q);x=np.asarray(x,dtype=float)
    if x.shape!=(3,) or not np.isfinite(x).all() or np.linalg.norm(x)==0 or not np.isfinite(mu) or mu<=0:
        raise ValueError('Require an exterior nonzero position and positive finite mu.')
    r=np.linalg.norm(x);q=np.asarray(q)
    return -mu*x/r**3+3*q@x/r**5-7.5*(x@q@x)*x/r**7


def reversal_data(q: ArrayLike, ns: ArrayLike, omega: ArrayLike, scales: ArrayLike):
    ns=normals(ns);omega=np.asarray(omega,dtype=float);b=np.asarray(scales,dtype=float)
    if omega.shape!=(3,) or b.shape!=(len(ns),) or not np.isfinite(omega).all() or not np.isfinite(b).all() or np.any(b<=0):
        raise ValueError('Require a rotation-rate vector and positive matching scales.')
    plus=[];minus=[]
    for n,k in zip(ns,b):
        v=plane_readout(q,n);drift=k*(omega-n*(n@omega))
        plus.append(v+drift);minus.append(-v+drift)
    return np.array(plus),np.array(minus)


def recover_common_rotation(ns: ArrayLike, even: ArrayLike, scales: ArrayLike) -> FloatArray:
    ns=normals(ns);v=np.asarray(even,dtype=float);b=np.asarray(scales,dtype=float)
    if v.shape!=ns.shape or b.shape!=(len(ns),) or np.any(b<=0) or not np.isfinite(v).all() or not np.isfinite(b).all():
        raise ValueError('Mismatched common-rotation inputs.')
    a=np.vstack([k*(np.eye(3)-np.outer(n,n)) for n,k in zip(ns,b)])
    ans,_,rank,_=np.linalg.lstsq(a,v.ravel(),rcond=1e-12)
    if rank<3: raise ValueError('The rotation vector is not identifiable.')
    return ans


def normal_design_bound(perturbations: ArrayLike, gain_errors: ArrayLike | None=None)->float:
    ds=np.asarray(perturbations,dtype=float)
    gs=np.zeros_like(ds) if gain_errors is None else np.asarray(gain_errors,dtype=float)
    if ds.ndim!=1 or gs.shape!=ds.shape or np.any(ds<0) or not np.isfinite(ds).all() or not np.isfinite(gs).all():
        raise ValueError('Require nonnegative direction errors and matching finite gains.')
    return float(np.linalg.norm(2*ds+abs(gs)/np.sqrt(2)))
