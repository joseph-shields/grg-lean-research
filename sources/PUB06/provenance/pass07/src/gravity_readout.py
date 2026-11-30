"""Exact finite gravitational readout constructions for Continuance Pass 07.

Native models: leading secular STF mass quadrupole; axisymmetric Newtonian
small oscillations; first-order weak-field PPN delay/bending. No observations
or cosmological constants are inferred by importing this module.
"""
from __future__ import annotations
import numpy as np
from numpy.typing import ArrayLike, NDArray


def unit(v: ArrayLike) -> NDArray[np.float64]:
    a = np.asarray(v, dtype=float)
    if a.shape != (3,) or not np.all(np.isfinite(a)) or np.linalg.norm(a) == 0:
        raise ValueError('A finite nonzero three-vector is required.')
    return a / np.linalg.norm(a)


def stf_basis() -> NDArray[np.float64]:
    """Frobenius-orthonormal basis for real symmetric trace-free 3x3 tensors."""
    out = [np.diag([1.,-1.,0.])/np.sqrt(2), np.diag([1.,1.,-2.])/np.sqrt(6)]
    for i,j in [(0,1),(0,2),(1,2)]:
        b = np.zeros((3,3)); b[i,j] = b[j,i] = 1/np.sqrt(2); out.append(b)
    return np.array(out)


def stf(coefficients: ArrayLike) -> NDArray[np.float64]:
    c = np.asarray(coefficients,dtype=float)
    if c.shape != (5,) or not np.all(np.isfinite(c)):
        raise ValueError('Five finite STF coefficients are required.')
    return np.einsum('a,aij->ij',c,stf_basis())


def coefficients(q: ArrayLike) -> NDArray[np.float64]:
    q = np.asarray(q,dtype=float)
    if q.shape != (3,3) or not np.all(np.isfinite(q)):
        raise ValueError('A finite 3x3 tensor is required.')
    if not np.allclose(q,q.T,atol=1e-12) or abs(np.trace(q))>1e-11:
        raise ValueError('The tensor must be symmetric and trace-free.')
    return np.einsum('aij,ij->a',stf_basis(),q)


def nodal(q: ArrayLike, normal: ArrayLike) -> NDArray[np.float64]:
    """Normalized plane-turn reading (I-ll^T) Q l; rank two per plane."""
    l=unit(normal); return (np.eye(3)-np.outer(l,l)) @ np.asarray(q) @ l


def measurement_matrix(normals: ArrayLike, full: bool=False,
                       apsidal_indices: tuple[int,...]=()) -> NDArray[np.float64]:
    ns=np.asarray(normals,dtype=float)
    if ns.ndim!=2 or ns.shape[1]!=3 or len(ns)==0: raise ValueError('Normals must have shape (N,3).')
    rows=[]; bs=stf_basis()
    for i, n in enumerate(ns):
        l=unit(n)
        block=np.stack([b@l if full else nodal(b,l) for b in bs],axis=1)
        rows.extend(block)
        if not full and i in apsidal_indices: rows.append([l@b@l for b in bs])
    return np.array(rows)


def recover_tensor(normals: ArrayLike, readings: ArrayLike, full: bool=False,
                   apsidal_indices: tuple[int,...]=(), rcond: float=1e-12):
    d=measurement_matrix(normals,full,apsidal_indices)
    y=np.asarray(readings,dtype=float).reshape(-1)
    if y.shape != (d.shape[0],) or not np.all(np.isfinite(y)): raise ValueError('Reading dimensions do not match.')
    c,_,rank,s=np.linalg.lstsq(d,y,rcond=rcond)
    if rank<5: raise ValueError(f'Incomplete task: only {rank} of 5 tensor coefficients are readable.')
    return stf(c), {'rank':int(rank),'condition':float(s[0]/s[-1]),
                   'residual_norm':float(np.linalg.norm(d@c-y))}


def icosahedral_normals() -> NDArray[np.float64]:
    p=(1+np.sqrt(5.))/2
    ns=np.array([[0,1,p],[0,1,-p],[1,p,0],[1,-p,0],[p,0,1],[p,0,-1.]])
    return ns / np.linalg.norm(ns,axis=1)[:,None]


def kernel_dimension(normals: ArrayLike, tol: float=1e-10) -> int:
    """C + s(s+1)/2 - 1; exact theorem, numerical rank/connectivity here.

    Near-parallel/near-orthogonal noisy directions need singular-value analysis,
    not interpreting the tolerance graph as an exact physical classification.
    """
    ns=np.array([unit(n) for n in normals]); n=len(ns)
    if n==0: return 5
    seen=set(); components=0
    for i in range(n):
        if i in seen: continue
        components+=1; stack=[i];seen.add(i)
        while stack:
            j=stack.pop()
            for k in range(n):
                if k not in seen and abs(ns[j]@ns[k])>tol:seen.add(k);stack.append(k)
    rank=np.linalg.matrix_rank(ns,tol=tol); missing=3-rank
    return int(components+missing*(missing+1)//2-1)


def secular_rates(q: ArrayLike, normal: ArrayLike, mu: float, a: float, e: float):
    """Leading orbit average for Phi_Q=-3 x^T Q x/(2 |x|^5).

    Q includes G and has units L^5/T^2. apsidal is the intrinsic in-plane
    periapsis rate, excluding the coordinate node-rotation contribution.
    """
    if mu<=0 or a<=0 or not 0<=e<1: raise ValueError('Require mu,a>0 and 0<=e<1.')
    l=unit(normal);q=np.asarray(q,dtype=float)
    h=np.sqrt(mu*a*(1-e*e)); k=3/(4*a**3*(1-e*e)**1.5)
    return -2*k/h*np.cross(l,q@l), float(-3*k/h*(l@q@l))


def decode_secular(normal: ArrayLike, ldot: ArrayLike, apsidal: float,
                   mu: float, a: float, e: float):
    l=unit(normal);h=np.sqrt(mu*a*(1-e*e)); k=3/(4*a**3*(1-e*e)**1.5)
    return h/(2*k)*np.cross(l,ldot)-h/(3*k)*apsidal*l


def quadrupole_acceleration(x: ArrayLike, mu: float, q: ArrayLike):
    x=np.asarray(x,dtype=float);q=np.asarray(q,dtype=float);r=np.linalg.norm(x)
    if r==0:raise ValueError('Outside-source formula cannot be evaluated at r=0.')
    return -mu*x/r**3+3*q@x/r**5-7.5*(x@q@x)*x/r**7


def epicyclic_squared(radius: float, mu: float, q2: float, lam: float=0., q4: float=0.):
    """Omega^2, radial^2, vertical^2 for monopole+J2+J4+uniform term.

    Phi=-mu/r+q2 P2(z/r)/r^3+q4 P4(z/r)/r^5-lam r^2/2.
    lam=Lambda*c^2/3 only in the stated weak-field Lambda realization.
    """
    if radius<=0 or mu<=0:raise ValueError('radius and mu must be positive.')
    x=mu/radius**3;y=q2/radius**5;z=q4/radius**7
    return np.array([x+1.5*y-lam-15*z/8,
                     x-1.5*y-4*lam+45*z/8,
                     x+4.5*y-lam-75*z/8])


def invert_epicyclic(radius: float, squared: ArrayLike):
    o,k,v=np.asarray(squared,dtype=float)
    if radius<=0:raise ValueError('radius must be positive.')
    lam=(2*o-k-v)/3; y=(v-o)/3;x=o-1.5*y+lam
    return {'mu_inferred':float(radius**3*x),'q2_inferred':float(radius**5*y),'lam':float(lam)}


def recover_j4(radii: ArrayLike, readings: ArrayLike):
    r1,r2=np.asarray(radii,dtype=float)
    if r1<=0 or r2<=0 or abs(r1-r2)<1e-12:raise ValueError('Two distinct positive radii are required.')
    a,b=[invert_epicyclic(r,y) for r,y in zip([r1,r2],readings)]
    q4=-2/5*(a['q2_inferred']-b['q2_inferred'])/(r1**-2-r2**-2)
    return {'mu':a['mu_inferred']-15*q4/(8*r1**4),
            'q2':a['q2_inferred']+2.5*q4/r1**2,'q4':q4,'lam':a['lam'],
            'source_closure':a['mu_inferred']-b['mu_inferred']+0.75*(r1**-2+r2**-2)*(a['q2_inferred']-b['q2_inferred']),
            'uniform_closure':a['lam']-b['lam']}


def ppn_readouts(mu: float,gamma: float,b: float,log_geometry: float,c: float=299792458.):
    if mu<=0 or b<=0 or log_geometry<=0 or c<=0:raise ValueError('Positive scales required.')
    return (1+gamma)*mu*log_geometry/c**3,2*(1+gamma)*mu/(b*c**2)


def photon_baryon_slip(photon_heat_flux: ArrayLike,baryon_velocity: ArrayLike):
    return .75*np.asarray(photon_heat_flux)-np.asarray(baryon_velocity)


def density_mismatch(photon_density: ArrayLike,baryon_density: ArrayLike):
    return np.asarray(photon_density)-4/3*np.asarray(baryon_density)
