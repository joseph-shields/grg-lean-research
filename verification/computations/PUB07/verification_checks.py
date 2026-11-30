#!/usr/bin/env python3
"""Exact, scoped checks for Reciprocal Radiation Consistency v1.4.

Run with Python 3 and SymPy installed. These tests verify explicit algebra,
not the truth of physical premises or a generic CCC existence theorem.
"""
from __future__ import annotations
import json
from pathlib import Path
import sympy as S

OUT = Path(__file__).resolve().parent
results: list[dict[str, object]] = []

def check(name: str, *residuals: S.Expr) -> None:
    rs = [S.simplify(S.expand_trig(r)) for r in residuals]
    ok = all(r == 0 for r in rs)
    results.append({"name": name, "passed": ok, "residuals": [str(r) for r in rs]})
    if not ok:
        raise AssertionError(f"{name}: {rs}")

a,y,b,m,lam,k = S.symbols('a y b m Lambda k', positive=True)
t,u = S.symbols('t u', real=True)
H = S.sqrt(lam/3)
xE = 3*k/(2*lam)
F = m/3-k*a**2+lam*a**4/3
mp,lp = b*b*lam, m/b**2
beq=3*k/(2*lam)
mp_eq,lp_eq = S.simplify(mp.subs(b,beq)), S.simplify(lp.subs(b,beq))
r=4*m*lam/(9*k*k)

check('physical scalar curvature of radiation FLRW',
      6*((lam/3-m/(3*a**4))+(lam/3-k/a**2+m/(3*a**4))+k/a**2)-4*lam)
check('reciprocal Friedmann polynomial',
      S.expand((b*b/a**4*F).subs(a,b/y))-(mp/3-k*y*y+lp*y**4/3))
check('equal-curvature bridge normalization', 6*k/beq-4*lam)
check('equal-curvature parameter map', mp_eq-9*k*k/(4*lam), lp_eq-4*m*lam*lam/(9*k*k))
check('invariant radiation-cosmological product', mp_eq*lp_eq-m*lam)
check('geometric-sequence recurrence multipliers', lp_eq-r*lam, mp_eq-m/r)
check('preserved positive Lambda selects the fixed point',
      (lp_eq-lam)-lam*(r-1), lp_eq.subs(m,9*k*k/(4*lam))-lam)
check('complete square and minimum',
      F-(lam/3*(a*a-xE)**2+m/3-3*k*k/(4*lam)),
      F.subs(a,S.sqrt(xE))-(m/3-3*k*k/(4*lam)))
check('critical double-root factorization',
      F.subs(m,9*k*k/(4*lam))-lam/3*(a*a-xE)**2)

def residual_x(x: S.Expr, rad: S.Expr) -> tuple[S.Expr,S.Expr]:
    # a_dot^2 = x_dot^2/(4x); multiply Friedmann by x.
    first = S.diff(x,t)**2/4 - (rad/3-k*x+lam*x*x/3)
    # a_ddot/a = x_ddot/(2x)-x_dot^2/(4x^2); multiply by x^2.
    second = x*S.diff(x,t,2)/2-S.diff(x,t)**2/4-(lam*x*x/3-rad/3)
    return first,second

critm=9*k*k/(4*lam)
xlow=xE*(1-S.exp(-2*H*t))
check('lower critical branch in both field equations', *residual_x(xlow,critm))
C=S.symbols('C',positive=True)
xhigh=xE+C*S.exp(2*H*t)
check('upper critical branch in both field equations', *residual_x(xhigh,critm))
R=S.symbols('r',positive=True)
xgen=xE*(1-S.cosh(2*H*t)+S.sqrt(R)*S.sinh(2*H*t))
check('general bang family in both field equations',*residual_x(xgen,9*k*k*R/(4*lam)))
check('general family reduces to lower critical branch',xgen.subs(R,1).rewrite(S.exp)-xlow)
check('supercritical derivative has positive-coefficient form',
      S.diff(1-S.cosh(u)+S.sqrt(R)*S.sinh(u),u).rewrite(S.exp)
      -((S.sqrt(R)-1)*S.exp(u)+(S.sqrt(R)+1)*S.exp(-u))/2)

btod=S.sqrt(m/lam)
check('Tod normalization preserves both physical parameters',mp.subs(b,btod)-m,lp.subs(b,btod)-lam)
check('Tod bridge-curvature ratio',6*k/btod/(4*lam)-1/S.sqrt(r))
s=S.symbols('s',real=True)
check('inverse-scale equation and nonzero squared boundary slope',
      S.expand((F/a**4).subs(a,1/s))-(lam/3-k*s*s+m*s**4/3),
      (lam/3-k*s*s+m*s**4/3).subs(s,0)-lam/3)
d=S.symbols('d_m',positive=True)
Fd=F+d*a/3
check('positive dust inversion',
      S.expand((b*b/a**4*Fd).subs(a,b/y))-(b*b*lam/3-k*y*y+d*y**3/(3*b)+m*y**4/(3*b*b)))
check('signed dust inversion',
      S.expand((b*b/a**4*Fd).subs(a,-b/y))-(b*b*lam/3-k*y*y-d*y**3/(3*b)+m*y**4/(3*b*b)))
w=S.symbols('w',real=True)
wplus=-S.Rational(2,3)-w
check('equation-of-state inversion and involution',
      (1-3*wplus)-(4-(1-3*w)), -S.Rational(2,3)-wplus-w, wplus.subs(w,0)+S.Rational(2,3))
subs={k:1,lam:3,m:3}
check('explicit supercritical alternative parameters',
      r.subs(subs)-4,btod.subs(subs)-1,
      (6*k/btod).subs(subs)-6, (4*lam).subs(subs)-12)


# New v1.4 checks: the critical branch exchange and source equation comparison.
eta = S.symbols('eta', real=True)
alpha = H*S.sqrt(xE)
z = alpha*eta
sinv = -S.tanh(z)/S.sqrt(xE)
aplus = S.sqrt(xE)*S.tanh(z)  # physical on eta > 0
aminus = -S.sqrt(xE)/S.tanh(z)  # physical on eta < 0
plus_time = S.log(S.cosh(z))/H  # t_+ - t_B
minus_time = -S.log(-S.sinh(z))/H  # t_- - t_0, eta < 0
check('equal-curvature self-dual squared radius is polynomial minimum',
      beq-xE, S.diff(F,a).subs(a,S.sqrt(xE)))
X=S.symbols('X',positive=True)
invx=xE**2/X
check('critical squared-radius inversion is involutive',
      invx.subs(X,invx)-X, invx.subs(X,xE)-xE)
check('critical signed inverse-scale solution',
      S.diff(sinv,eta)+H*(1-xE*sinv**2))
check('critical signed solution in squared inverse Friedmann equation',
      S.diff(sinv,eta)**2-(lam/3-k*sinv**2+critm*sinv**4/3))
check('critical crossover is a simple zero',
      sinv.subs(eta,0), S.diff(sinv,eta).subs(eta,0)+H)
check('critical next-side scale and proper-time relation',
      aplus+beq*sinv, S.diff(plus_time,eta)-aplus)
check('critical next-side proper time gives lower bang branch',
      aplus**2-xlow.subs(t,plus_time))
check('critical old-side proper-time differential',
      S.diff(minus_time,eta)-aminus)
check('critical old-side chart gives upper expanding branch',
      aminus**2-(xE+xE*S.exp(2*H*minus_time)))
check('critical signed scale-factor reciprocal product',
      (aminus/S.sqrt(xE))*(aplus/S.sqrt(xE))+1,
      aplus**2*aminus**2-xE**2)
Om,om=S.symbols('Omega omega',nonzero=True,real=True)
lf,rhof,rf=S.symbols('lambda_F rho_star R_h',positive=True)
Qf=lf/3-rf*Om**2/6+rhof*Om**4/3
Qswap=lf*om**4/3-rf*om**2/6+rhof/3
check('Friedrich equation 1.7 coefficient swap',
      S.expand((Qf/Om**4).subs(Om,-1/om))-Qswap)
check('Friedrich reciprocal zero and supercritical discriminant',
      Qswap.subs(om,0)-rhof/3,
      (rf**2-16*rhof*lf)-(rf**2-16*lf*rhof))
check('printed post-equation-15 factor does not solve recurrence fixed point',
      lp_eq.subs(m,4*k*k/(9*lam))-S.Rational(16,81)*lam)

output={
    "paper":"Reciprocal_Radiation_Consistency_v1_4",
    "sympy_version":S.__version__,
    "total":len(results),
    "passed":sum(x["passed"] for x in results),
    "scope":"Exact algebra checks. Endpoint existence is proved analytically in the paper. No empirical fit, full formal certification, or generic CCC uniqueness test.",
    "checks":results,
}
(OUT/'verification_results.json').write_text(json.dumps(output,indent=2)+"\n",encoding='utf-8')
print(f'{output["passed"]}/{output["total"]} scoped checks passed.')
