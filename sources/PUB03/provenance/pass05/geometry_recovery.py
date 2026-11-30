"""Exact-model recovery interfaces for Continuance Geometry Pass 05.

Tidal matrices here multiply separations in d^2 X / dt^2 = -T X. If t is
seconds, T has units s^-2. Orthonormal curvature in m^-2 is T/c^2.
These routines do not infer global spacetime or source matter from one cloud.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from math import exp, pi, lcm, log, sqrt
from typing import Sequence
import numpy as np
from numpy.typing import ArrayLike, NDArray
from scipy.linalg import eigh

FloatMatrix = NDArray[np.float64]


def _square(a: ArrayLike, name: str) -> FloatMatrix:
    out = np.asarray(a, dtype=float)
    if out.ndim != 2 or out.shape[0] != out.shape[1] or not np.isfinite(out).all():
        raise ValueError(f'{name} must be a finite square matrix.')
    return out


def _symmetric(a: FloatMatrix, name: str) -> None:
    if not np.allclose(a, a.T, rtol=1e-10, atol=1e-12):
        raise ValueError(f'{name} must be symmetric.')


def shape_record(x: ArrayLike, velocity: ArrayLike, tidal: ArrayLike):
    """Return G, Gdot, Gddot, W for one infinitesimal Jacobi state."""
    x, v, tidal = [_square(a, n) for a,n in
                    [(x,'X'),(velocity,'velocity'),(tidal,'tidal')]]
    if not x.shape == v.shape == tidal.shape:
        raise ValueError('All matrix shapes must agree.')
    _symmetric(tidal, 'tidal')
    acceleration = -tidal @ x
    g = x.T @ x
    gd = v.T @ x + x.T @ v
    gdd = acceleration.T @ x + 2*v.T@v + x.T @ acceleration
    w = x.T @ v - v.T @ x
    return g,gd,gdd,w


def material_rate(g: ArrayLike, gd: ArrayLike, w: ArrayLike) -> FloatMatrix:
    """A(t) for Xdot=X A; requires a positive-definite shape record."""
    g, gd, w = [_square(a,n) for a,n in [(g,'G'),(gd,'Gdot'),(w,'W')]]
    if not g.shape == gd.shape == w.shape:
        raise ValueError('All matrix shapes must agree.')
    _symmetric(g,'G'); _symmetric(gd,'Gdot')
    np.linalg.cholesky(g)
    if not np.allclose(w,-w.T,rtol=1e-10,atol=1e-12):
        raise ValueError('W must be skew-symmetric.')
    return 0.5*np.linalg.solve(g, gd+w)


def tidal_material_form(g: ArrayLike, gd: ArrayLike, gdd: ArrayLike,
                        w: ArrayLike) -> FloatMatrix:
    """B=X^T T X; eigenvalues of (B,G) are the physical tidal eigenvalues."""
    g,gd,gdd,w=[_square(a,n) for a,n in
               [(g,'G'),(gd,'Gdot'),(gdd,'Gddot'),(w,'W')]]
    material_rate(g,gd,w)
    if gdd.shape != g.shape:
        raise ValueError('Gddot has a different shape.')
    _symmetric(gdd,'Gddot')
    b=0.25*(gd-w)@np.linalg.solve(g,gd+w)-0.5*gdd
    return (b+b.T)/2


def tidal_eigenvalues(g: ArrayLike, gd: ArrayLike, gdd: ArrayLike,
                     w: ArrayLike) -> NDArray[np.float64]:
    return eigh(tidal_material_form(g,gd,gdd,w),np.asarray(g,float),eigvals_only=True)


def wronskian_error_bound(g: ArrayLike, gd: ArrayLike, w: ArrayLike,
                         perturbation_norm: float) -> float:
    """Eigenvalue error bound when only W is perturbed and G,Gdot,Gddot fixed."""
    if not np.isfinite(perturbation_norm) or perturbation_norm < 0:
        raise ValueError('The norm bound must be finite and nonnegative.')
    g,gd,w=[_square(a,n) for a,n in [(g,'G'),(gd,'Gdot'),(w,'W')]]
    material_rate(g,gd,w)  # Validates common shape, symmetry and definiteness.
    invnorm=1/float(np.linalg.eigvalsh(g).min())
    return invnorm**2/4*(2*(np.linalg.norm(gd,2)+np.linalg.norm(w,2))*
                          perturbation_norm+perturbation_norm**2)


@dataclass(frozen=True)
class RadiationState:
    """Rates squared: L=Lambda/3, R=m/(3a^4), C=k/a^2, with c=1."""
    L: float
    R: float
    C: float
    discriminant: float
    branch_ratio: float


def radiation_discriminant(h: float, hd: float, hdd: float) -> float:
    return h*hdd-hd*hd+2*h*h*hd


def radiation_state(h: float, hd: float, hdd: float) -> RadiationState:
    if not np.isfinite([h,hd,hdd]).all() or h == 0:
        raise ValueError('Finite H,Hdot,Hddot with H != 0 are required.')
    L=h*h+1.5*hd+hdd/(4*h)
    R=0.5*hd+hdd/(4*h)
    C=2*hd+hdd/(2*h)
    if min(L,R,C) <= 0:
        raise ValueError('Readouts are outside the positive radiation/Lambda/curvature class.')
    d=radiation_discriminant(h,hd,hdd)
    return RadiationState(L,R,C,d,4*L*R/(C*C))


def radiation_at_turn(hd: float, hthird: float) -> RadiationState:
    if not np.isfinite([hd,hthird]).all() or hd == 0:
        raise ValueError('A nonstatic turning point needs Hdot != 0.')
    L=hthird/(4*hd)+1.5*hd
    R=L-hd; C=2*L-hd
    if min(L,R,C) <= 0:
        raise ValueError('Turning data are outside the specified positive class.')
    return RadiationState(L,R,C,-hd*hd,4*L*R/(C*C))


def alias_modulus(samples: Sequence[Fraction]) -> int:
    """Rational sample times distinguish winding index only modulo this LCM."""
    result=1
    for t in samples:
        result=lcm(result,t.denominator)
    return result


def branches_alias(j: int, k: int, samples: Sequence[Fraction]) -> bool:
    return all(((j-k)*t).denominator == 1 for t in samples)


def clock_readout(s: float, branch: int, initial: complex = 0.6+0j) -> complex:
    if s < 0 or not np.isfinite(s):
        raise ValueError('Progress must be finite and nonnegative.')
    damping=2*log((1+sqrt(5))/2)
    return initial*np.exp((-damping+1j*(2*branch+1)*pi)*s)


def decode_clock(readout: complex, s: float, branches: Sequence[int],
                 initial: complex = 0.6+0j) -> int:
    if initial == 0 or not branches:
        raise ValueError('A nonzero calibrated initial coherence and candidate list are required.')
    distances=[abs(readout-clock_readout(s,j,initial)) for j in branches]
    return branches[int(np.argmin(distances))]


def dust_radiation_state(h: float, hd: float, hdd: float, hthird: float) -> dict[str,float]:
    """Recover the four supplied FLRW components from one ideal proper-time jet.

    Assumes only constant Lambda, separately conserved dust and radiation,
    and constant spatial curvature. This is not model-independent inference.
    """
    if h == 0 or not np.isfinite([h,hd,hdd,hthird]).all():
        raise ValueError('Finite derivatives and nonzero H are required.')
    D=radiation_discriminant(h,hd,hdd)
    Dd=h*hthird-hd*hdd+4*h*hd**2+2*h*h*hdd
    dust=2*(Dd+4*h*D)/(3*h**3)
    return dict(L=h*h+1.5*hd+hdd/(4*h)+dust/8,
                R=hd/2+hdd/(4*h)-3*dust/8,
                C=2*hd+hdd/(2*h)+3*dust/4,
                dust=dust)
