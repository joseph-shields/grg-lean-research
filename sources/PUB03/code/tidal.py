"""Inverse Jacobi-cloud geometry in a parallel frame and a common clock.

The functions reconstruct the tidal operator of the declared infinitesimal model.
They neither differentiate raw measurements nor verify the physical preparation.
Matrices use columns for fixed labelled connecting vectors; T satisfies X''=-T X.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Callable
import numpy as np
from numpy.typing import ArrayLike, NDArray
from scipy.integrate import solve_ivp
from scipy.linalg import eigh

Matrix = NDArray[np.float64]


def matrix(value: ArrayLike, name: str) -> Matrix:
    a = np.asarray(value, dtype=float)
    if a.ndim != 2 or a.shape[0] != a.shape[1] or a.shape[0] == 0:
        raise ValueError(f'{name} must be a nonempty square matrix.')
    if not np.isfinite(a).all():
        raise ValueError(f'{name} must contain finite real entries.')
    return a


def _symmetric(a: Matrix, name: str, skew: bool = False) -> None:
    target = -a.T if skew else a.T
    if not np.allclose(a, target, rtol=1e-11, atol=1e-12):
        raise ValueError(f'{name} must be {"skew-" if skew else ""}symmetric.')


def validate(g: ArrayLike, gd: ArrayLike, w: ArrayLike,
             gdd: ArrayLike | None = None):
    g, gd, w = (matrix(v, n) for v, n in ((g, 'G'), (gd, 'Gdot'), (w, 'W')))
    if not (g.shape == gd.shape == w.shape):
        raise ValueError('The data matrices must have the same shape.')
    _symmetric(g, 'G'); _symmetric(gd, 'Gdot'); _symmetric(w, 'W', skew=True)
    np.linalg.cholesky(g)  # Raises LinAlgError at a non-positive-definite record.
    if gdd is None:
        return g, gd, w
    gdd = matrix(gdd, 'Gddot')
    if gdd.shape != g.shape:
        raise ValueError('Gddot has the wrong shape.')
    _symmetric(gdd, 'Gddot')
    return g, gd, gdd, w


def shape_record(x: ArrayLike, velocity: ArrayLike, tide: ArrayLike):
    """Return G, Gdot, Gddot and W from one full Jacobi state."""
    x, v, t = (matrix(a, n) for a, n in ((x, 'X'), (velocity, 'velocity'), (tide, 'tide')))
    if not x.shape == v.shape == t.shape:
        raise ValueError('Full-state matrices must have the same shape.')
    _symmetric(t, 'tide')
    acc = -t @ x
    return x.T @ x, v.T @ x + x.T @ v, acc.T @ x + 2*v.T @ v + x.T @ acc, x.T @ v - v.T @ x


def gram_from_points(points: ArrayLike) -> Matrix:
    """Polarization using d+1 labelled Euclidean tangent-space points in R^d.

    The first point is the reference. This is not a finite curved-space ranging
    correction; converting observations to these tangent-space data is upstream.
    """
    p = np.asarray(points, float)
    if p.ndim != 2 or p.shape[0] != p.shape[1]+1 or not np.isfinite(p).all():
        raise ValueError('Expected d+1 finite points in d coordinates.')
    dsq = np.sum((p[:, None, :] - p[None, :, :])**2, axis=2)
    return (dsq[0, 1:, None] + dsq[0, None, 1:] - dsq[1:, 1:])/2


def material_rate(g: ArrayLike, gd: ArrayLike, w: ArrayLike) -> Matrix:
    g, gd, w = validate(g, gd, w)
    return np.linalg.solve(g, gd+w)/2


def material_tide(g: ArrayLike, gd: ArrayLike, gdd: ArrayLike, w: ArrayLike) -> Matrix:
    """Return B=X.T @ T @ X; the frame-free tide is the symmetric pencil (B,G)."""
    g, gd, gdd, w = validate(g, gd, w, gdd)
    m = gd+w
    b = m.T @ np.linalg.solve(g, m)/4 - gdd/2
    return (b+b.T)/2  # Removes round-off skew, not a nonconstant-W correction.


def spectrum(g: ArrayLike, gd: ArrayLike, gdd: ArrayLike, w: ArrayLike) -> NDArray:
    b = material_tide(g, gd, gdd, w)
    return eigh(b, np.asarray(g, float), eigvals_only=True)


def inverse_root(g: ArrayLike) -> Matrix:
    g = matrix(g, 'G'); _symmetric(g, 'G')
    vals, vecs = eigh(g)
    if vals[0] <= 0:
        raise np.linalg.LinAlgError('G is not positive definite.')
    return (vecs*(1/np.sqrt(vals))) @ vecs.T


def trace_excess(g: ArrayLike, w: ArrayLike) -> float:
    g = matrix(g, 'G'); w = matrix(w, 'W')
    validate(g, np.zeros_like(g), w)
    j = inverse_root(g)
    return float(np.linalg.norm(j @ w @ j, 'fro')**2/4)


def lift(g_fn: Callable[[float], ArrayLike], gd_fn: Callable[[float], ArrayLike],
         w: ArrayLike, x0: ArrayLike, times: ArrayLike, *,
         rtol: float = 2e-11, atol: float = 2e-13, max_step: float = 0.03) -> NDArray:
    """Solve X'=X A on strictly increasing times, with the supplied initial factor.

    Callbacks must give the actual differentiable shape and its derivative. This
    interface does not infer a smooth record from a finite data table.
    """
    x0 = matrix(x0, 'X0'); ts = np.asarray(times, float)
    if ts.ndim != 1 or len(ts) < 2 or not np.isfinite(ts).all() or np.any(np.diff(ts) <= 0):
        raise ValueError('times must be a finite strictly increasing vector of length >=2.')
    g0, gd0, w = validate(g_fn(float(ts[0])), gd_fn(float(ts[0])), w)
    if x0.shape != g0.shape or not np.allclose(x0.T@x0, g0, rtol=1e-9, atol=1e-11):
        raise ValueError('X0 must factor the initial Gram matrix.')
    d = x0.shape[0]
    def rhs(t, y):
        return (y.reshape(d,d) @ material_rate(g_fn(t), gd_fn(t), w)).ravel()
    sol = solve_ivp(rhs, (float(ts[0]), float(ts[-1])), x0.ravel(), t_eval=ts,
                    method='DOP853', rtol=rtol, atol=atol, max_step=max_step)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.y.T.reshape(-1, d, d)


@dataclass(frozen=True)
class ErrorBound:
    min_gram_eigenvalue: float
    perturbed_lower_bound: float
    material_form_error: float
    inverse_root_error: float
    eigenvalue_error: float


def joint_error_bound(g: ArrayLike, gd: ArrayLike, gdd: ArrayLike, w: ArrayLike,
                      eps_g: float, eps_gd: float, eps_gdd: float, eps_w: float) -> ErrorBound:
    """Uniform ordered-eigenvalue error bound for simultaneous spectral-norm errors.

    Requires eps_g < lambda_min(G). It is a deterministic exact-arithmetic bound,
    evaluated numerically here, not an interval-arithmetic or instrument certificate.
    """
    g, gd, gdd, w = validate(g, gd, w, gdd)
    eps = np.asarray([eps_g, eps_gd, eps_gdd, eps_w], float)
    if not np.isfinite(eps).all() or np.any(eps < 0):
        raise ValueError('Error budgets must be finite and nonnegative.')
    mu = float(eigh(g, eigvals_only=True)[0]); nu = mu-eps_g
    if nu <= 0:
        raise ValueError('The Gram-error budget must be smaller than lambda_min(G).')
    a = float(np.linalg.norm(gd+w, 2)); eta = eps_gd+eps_w
    db = ((2*a*eta+eta**2)/nu + a*a*eps_g/(mu*nu))/4 + eps_gdd/2
    dj = eps_g/(np.sqrt(mu)*np.sqrt(nu)*(np.sqrt(mu)+np.sqrt(nu)))
    bnorm = float(np.linalg.norm(material_tide(g, gd, gdd, w), 2))
    bound = db/nu + bnorm*dj*(1/np.sqrt(mu)+1/np.sqrt(nu))
    return ErrorBound(mu, nu, float(db), float(dj), float(bound))
