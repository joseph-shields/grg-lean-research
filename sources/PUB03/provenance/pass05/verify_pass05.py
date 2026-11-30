#!/usr/bin/env python3
"""Reproduce Pass05 without network access. Use --output for a separate report.
Assertions use explicit exceptions and remain active under python -O.
"""
from __future__ import annotations
import argparse, csv, hashlib, itertools, json, math, platform, sys, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import scipy
from scipy.integrate import solve_ivp
from scipy.linalg import eigh
import sympy as sp
from geometry_recovery import (shape_record,material_rate,tidal_material_form,
    tidal_eigenvalues,wronskian_error_bound,radiation_discriminant,
    radiation_state,radiation_at_turn,alias_modulus,branches_alias,clock_readout,decode_clock)
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data';DATA.mkdir(exist_ok=True)
TESTS=[]

def test(name):
    def reg(fn):TESTS.append((name,fn));return fn
    return reg

def require(condition, message='Requirement failed'):
    if not bool(condition):raise AssertionError(message)

def near(a,b,tol=1e-10):
    err=float(np.max(np.abs(np.asarray(a)-np.asarray(b))))
    require(err<=tol,f'error {err} exceeds {tol}')
    return err

def exact(a):
    if isinstance(a,sp.MatrixBase):
        require(all(sp.simplify(x)==0 for x in a),str(a))
    else:require(sp.simplify(a)==0,str(a))

def save_csv(name, header,rows):
    with (DATA/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)

@test('Exact Gram, conserved Wronskian and tidal identities')
def exact_gram():
    rng=np.random.default_rng(2026101005);count=0
    for d in (2,3,4):
        for _ in range(36):
            X=sp.Matrix(np.triu(rng.integers(-2,3,(d,d)))+np.diag(rng.integers(3,6,d)))
            V=sp.Matrix(rng.integers(-3,4,(d,d)))
            K0=sp.Matrix(rng.integers(-2,3,(d,d))); K=(K0+K0.T)/2
            XX=-K*X; G=X.T*X; Gd=V.T*X+X.T*V
            Gdd=XX.T*X+2*V.T*V+X.T*XX; W=X.T*V-V.T*X
            exact(X.T*XX-XX.T*X)
            B=(Gd-W)*G.inv()*(Gd+W)/4-Gdd/2
            exact(B-X.T*K*X)
            exact(X*G.inv()*(Gd+W)/2-V)
            count+=1
    return {'exact_states':count,'dimensions':[2,3,4]}

@test('Generalized tidal spectrum and material-label covariance')
def spectrum_basis():
    rng=np.random.default_rng(3505);worst=0.
    for _ in range(120):
        X=np.eye(3)+rng.normal(0,.1,(3,3));V=rng.normal(0,.2,(3,3))
        A=rng.normal(0,.2,(3,3));K=(A+A.T)/2
        g,gd,gdd,w=shape_record(X,V,K)
        vals=tidal_eigenvalues(g,gd,gdd,w)
        worst=max(worst,near(vals,np.linalg.eigvalsh(K),1e-11))
        S=np.eye(3)+rng.normal(0,.15,(3,3))
        transformed=[S.T@a@S for a in (g,gd,gdd,w)]
        worst=max(worst,near(tidal_eigenvalues(*transformed),vals,1e-11))
    return {'states':120,'maximum_absolute_eigenvalue_error':worst}

@test('Constructive right-evolution preserves the supplied Gram matrix')
def right_evolution():
    rng=np.random.default_rng(2205)
    for _ in range(48):
        M=sp.Matrix(rng.integers(-2,3,(3,3)));G=M.T*M+sp.eye(3)
        B=sp.Matrix(rng.integers(-2,3,(3,3)));Gd=B+B.T
        C=sp.Matrix(rng.integers(-2,3,(3,3)));W=C-C.T
        A=G.inv()*(Gd+W)/2
        exact(A.T*G+G*A-Gd)
        exact(G*A-A.T*G-W)
    return {'exact_states':48,'identity':'A^T G + G A = Gdot; G A-A^T G=W'}

@test('Independent recovery of an evolving 3D Jacobi cloud')
def numerical_reconstruction():
    def K(t):
        return np.array([[-.12+.02*np.sin(t),.01*np.cos(t),.02],
                         [.01*np.cos(t),.05+.01*np.cos(2*t),-.015*np.sin(t)],
                         [.02,-.015*np.sin(t),-.08+.01*np.sin(t/2)]])
    X0=np.array([[1,.2,0],[0,1.2,.1],[.1,0,.9]])
    V0=np.array([[.04,-.05,.02],[.03,.06,-.04],[.01,.02,.01]])
    W0=X0.T@V0-V0.T@X0
    def original(t,y):
        X=y[:9].reshape(3,3);V=y[9:].reshape(3,3)
        return np.r_[V.ravel(),(-K(t)@X).ravel()]
    sol=solve_ivp(original,(0,3),np.r_[X0.ravel(),V0.ravel()],method='DOP853',
                  rtol=2e-12,atol=2e-14,max_step=.06,dense_output=True)
    require(sol.success)
    def rec(t,y):
        raw=sol.sol(t);X=raw[:9].reshape(3,3);V=raw[9:].reshape(3,3)
        G,Gd,_,_=shape_record(X,V,K(t))
        return (y.reshape(3,3)@material_rate(G,Gd,W0)).ravel()
    res=solve_ivp(rec,(0,3),X0.ravel(),method='DOP853',rtol=2e-12,atol=2e-14,
                  max_step=.07,dense_output=True)
    require(res.success)
    worstX=worstT=worstW=0.;min_eig=math.inf;rows=[]
    for t in np.linspace(0,3,513):
        raw=sol.sol(t);X=raw[:9].reshape(3,3);V=raw[9:].reshape(3,3)
        xr=res.sol(t).reshape(3,3);g,gd,gdd,w=shape_record(X,V,K(t))
        B=tidal_material_form(g,gd,gdd,W0)
        tr=np.linalg.solve(xr.T,B)@np.linalg.inv(xr)
        worstX=max(worstX,near(xr,X,2e-10));worstT=max(worstT,near(tr,K(t),2e-10))
        worstW=max(worstW,near(w,W0,1e-10));min_eig=min(min_eig,np.linalg.eigvalsh(g).min())
        rows.append([t,np.linalg.det(g),np.linalg.norm(xr-X),*np.linalg.eigvalsh(tr),*np.linalg.eigvalsh(K(t))])
    save_csv('jacobi_reconstruction.csv',['time','det_G','X_error','recovered_e1','recovered_e2','recovered_e3','true_e1','true_e2','true_e3'],rows)
    return {'sample_times':513,'max_X_error':worstX,'max_tidal_error':worstT,'max_W_drift':worstW,'min_G_eigenvalue':min_eig}

@test('Identical expanding distance histories permit distinct tidal fields')
def identical_shapes():
    t,alpha,omega=sp.symbols('t alpha omega',real=True)
    s=1+alpha*t;theta=omega*t/s
    O=sp.Matrix([[sp.cos(theta),-sp.sin(theta),0],[sp.sin(theta),sp.cos(theta),0],[0,0,1]])
    X=s*O;V=X.diff(t);W=sp.Matrix([[0,-2*omega,0],[2*omega,0,0],[0,0,0]])
    exact(sp.trigsimp(X.T*X-s*s*sp.eye(3)))
    exact(sp.trigsimp(X.T*V-V.T*X-W))
    exact(sp.trigsimp(X.diff(t,2)+sp.diag(omega**2/s**4,omega**2/s**4,0)*X))
    rows=[]
    for tn in np.linspace(0,5,201):
        sn=1+.2*tn;rows.append([tn,sn,0,.2**2/sn**4,.5**2/sn**4])
    save_csv('same_shape_different_tide.csv',['time','relative_radius','tidal_omega0','tidal_omega02','tidal_omega05'],rows)
    return {'exact_family':'X=(1+alpha*t) R[omega*t/(1+alpha*t)]','shape':'G=(1+alpha*t)^2 I','curvature':'diag(omega^2,omega^2,0)/(1+alpha*t)^4'}

@test('Local Lorentzian metric realizes a symmetric central tidal operator')
def metric_realization():
    x,y,z=sp.symbols('x y z',real=True);v=sp.Matrix([x,y,z])
    ks=sp.symbols('k11 k22 k33 k12 k13 k23',real=True)
    K=sp.Matrix([[ks[0],ks[3],ks[4]],[ks[3],ks[1],ks[5]],[ks[4],ks[5],ks[2]]])
    lapse_squared=1+(v.T*K*v)[0]
    Gamma=sp.Matrix([sp.diff(lapse_squared,q)/2 for q in (x,y,z)])
    # On the reference line all first metric derivatives vanish. The other
    # connection-product terms vanish there; R^i_{0j0}=partial_j Gamma^i_{00}.
    exact(Gamma.jacobian([x,y,z])-K)
    require(Gamma.subs({x:0,y:0,z:0})==sp.zeros(3,1))
    return {'metric':'ds^2=-(1+x^T K(t)x)dt^2+dx^T dx, c=1','scope':'central geodesic and infinitesimal deviation; no prescribed Einstein matter sector'}

@test('Unknown constant length scale cancels from the tidal spectrum')
def ruler_invariance():
    X=np.array([[1.,.2,0],[0,1.1,.1],[0,0,.9]]);V=np.array([[.2,.1,0],[-.1,.2,.1],[0,-.1,.3]])
    K=np.diag([-.15,.07,.11]);record=shape_record(X,V,K);vals=tidal_eigenvalues(*record)
    worst=0
    for scale in [.001,.01,.1,2,10,100,1000]:
        worst=max(worst,near(tidal_eigenvalues(*[scale**2*a for a in record]),vals,1e-11))
    return {'scales':7,'max_eigenvalue_error':worst}

@test('Affine clock calibration changes rates with the correct powers')
def time_units():
    G=np.eye(3);Gd=np.diag([.1,.2,.3]);W=np.array([[0,.1,0],[-.1,0,.2],[0,-.2,0]]);Gdd=np.diag([.05,.03,.02])
    eig=tidal_eigenvalues(G,Gd,Gdd,W)
    for alpha in [.1,.5,2,10]:
        near(tidal_eigenvalues(G,Gd/alpha,Gdd/alpha**2,W/alpha),eig/alpha**2,1e-11)
        near(radiation_discriminant(1/alpha,1/alpha**2,0),radiation_discriminant(1,1,0)/alpha**4,1e-9)
    return {'clock_scalings':4,'tidal_power':-2,'radiation_discriminant_power':-4}

@test('Certified norm bound for error in the carried motion record')
def W_noise():
    rng=np.random.default_rng(7805);maxratio=0
    for _ in range(100):
        X=np.eye(3)+rng.normal(0,.1,(3,3));V=rng.normal(0,.1,(3,3));A=rng.normal(0,.1,(3,3));K=(A+A.T)/2
        g,gd,gdd,w=shape_record(X,V,K)
        E=rng.normal(0,.001,(3,3));E=E-E.T
        err=np.max(abs(tidal_eigenvalues(g,gd,gdd,w+E)-tidal_eigenvalues(g,gd,gdd,w)))
        bound=wronskian_error_bound(g,gd,w,np.linalg.norm(E,2))
        require(err<=bound+1e-12);maxratio=max(maxratio,err/bound)
    return {'cases':100,'largest_error_to_bound_ratio':maxratio}

@test('Second-distance-derivative error bound')
def Gdd_noise():
    rng=np.random.default_rng(8205);maxratio=0
    for _ in range(100):
        X=np.eye(3)+rng.normal(0,.1,(3,3));V=rng.normal(0,.1,(3,3));K=np.diag([.1,-.03,.02]);g,gd,gdd,w=shape_record(X,V,K)
        E=rng.normal(0,.001,(3,3));E=(E+E.T)/2
        err=np.max(abs(tidal_eigenvalues(g,gd,gdd+E,w)-tidal_eigenvalues(g,gd,gdd,w)))
        bound=.5/np.linalg.eigvalsh(g).min()*np.linalg.norm(E,2)
        require(err<=bound+1e-12);maxratio=max(maxratio,err/bound)
    return {'cases':100,'largest_error_to_bound_ratio':maxratio}

@test('A flat caustic loses sample rank, not ambient dimension')
def caustic():
    t=sp.symbols('t',real=True);X=sp.diag(1-t,1,1);G=X.T*X
    B=G.diff(t)*G.inv()*G.diff(t)/4-G.diff(t,2)/2
    exact(B);require(G.subs(t,1).rank()==2)
    exact(X.diff(t,2))
    try:tidal_eigenvalues(np.diag([0.,1.,1.]),np.zeros((3,3)),np.zeros((3,3)),np.zeros((3,3)))
    except np.linalg.LinAlgError:pass
    else:raise AssertionError('Singular Gram matrix was accepted.')
    return {'tidal':'zero away from t=1','rank_at_caustic':2,'ambient_dimension':3}

@test('Rotating camera derivatives do not create physical curvature')
def camera():
    t=sp.symbols('t',real=True);Q=sp.Matrix([[sp.cos(t),-sp.sin(t),0],[sp.sin(t),sp.cos(t),0],[0,0,1]])
    Omega=sp.trigsimp(Q.diff(t)*Q.T)
    exact(sp.trigsimp(Q.diff(t)-Omega*Q))
    D2=Q.diff(t,2)-Omega.diff(t)*Q-2*Omega*Q.diff(t)+Omega*Omega*Q
    exact(sp.trigsimp(D2));exact(sp.trigsimp(-Q.diff(t,2)*Q.T-sp.diag(1,1,0)))
    return {'covariant_acceleration':'zero','naive_tidal':'diag(1,1,0)'}

@test('Time-dependent ruler normalization can erase expansion')
def drifting_ruler():
    t,h=sp.symbols('t h',real=True);g=sp.exp(2*h*t)*sp.eye(3)
    theta=sp.trace(g.inv()*g.diff(t))/2
    exact(theta-3*h);exact(sp.exp(-2*h*t)*g-sp.eye(3))
    return {'true_expansion':'3h','separately_normalized_record':'I at every time'}

@test('Nine independent tangent null constraints fix a 4D conformal ray')
def finite_cone():
    entries=sp.symbols('h00 h01 h02 h03 h11 h12 h13 h22 h23 h33')
    H=sp.Matrix([[entries[0],entries[1],entries[2],entries[3]],
                 [entries[1],entries[4],entries[5],entries[6]],
                 [entries[2],entries[5],entries[7],entries[8]],
                 [entries[3],entries[6],entries[8],entries[9]]])
    e=[sp.eye(4)[:,j] for j in range(4)]
    rays=[e[0]+sign*e[i] for i in range(1,4) for sign in [-1,1]]
    rays += [e[0]+(e[i]+e[j])/sp.sqrt(2) for i,j in itertools.combinations(range(1,4),2)]
    eq=[(v.T*H*v)[0] for v in rays];A,_=sp.linear_eq_to_matrix(eq,entries)
    require(A.rank()==9)
    sol=sp.solve(eq+[entries[0]+1],entries)
    require(H.subs(sol)==sp.diag(-1,1,1,1))
    return {'null_constraints':9,'linear_rank':9,'anchor':'h00=-1','scope':'declared tangent basis, no finite global metric inference'}

@test('Rational intermediate samples classify every exact winding alias')
def rational_alias():
    candidates=[F(1,2),F(2,3),F(3,5),F(5,7),F(2,9),F(7,10)]
    schedules=[]
    for size in [1,2,3]:schedules += list(itertools.combinations(candidates,size))
    n=0
    for samples in schedules:
        L=alias_modulus(samples)
        for j in range(-15,16):
            for k in range(-15,16):
                require(branches_alias(j,k,samples)==((j-k)%L==0));n+=1
    require(alias_modulus([F(1,2),F(1,3)])==6)
    return {'sample_schedules':len(schedules),'branch_pair_tests':n}

@test('Bounded winding recovery survives a declared amplitude-error ball')
def branch_decode():
    B=17;s=1/B;initial=.6+0j;branches=list(range(B));q=2*math.log((1+math.sqrt(5))/2)
    delta=2*abs(initial)*math.exp(-q/B)*math.sin(math.pi/B)
    vals=[clock_readout(s,j,initial) for j in branches]
    minimum=min(abs(a-b) for i,a in enumerate(vals) for b in vals[i+1:])
    near(minimum,delta,1e-12);epsilon=.4*delta;count=0
    for j in branches:
        for ang in np.linspace(0,2*math.pi,16,endpoint=False):
            r=vals[j]+epsilon*np.exp(1j*ang)
            require(decode_clock(r,s,branches,initial)==j);count+=1
    rows=[[j,vals[j].real,vals[j].imag] for j in branches]
    save_csv('clock_branch_samples.csv',['branch','real','imaginary'],rows)
    return {'branch_count':B,'noisy_samples':count,'sample_progress':s,'minimum_signal_separation':delta,'noise_radius':epsilon}

@test('Endpoint agreement does not establish homogeneous clock composition')
def warp():
    h=lambda s:s+.1*np.sin(2*np.pi*s)
    for n in range(9):near(h(n),n,1e-12)
    require(1-.2*np.pi>0)
    require(abs(h(.2)+h(.3)-h(.5))>.1)
    return {'integer_endpoints_checked':9,'minimum_derivative':1-.2*np.pi,'nonadditivity':float(h(.2)+h(.3)-h(.5))}

@test('Zero coherence contains no winding information')
def no_coherence():
    for j in range(20):require(clock_readout(.37,j,0)==0)
    try:decode_clock(0,.37,list(range(20)),0)
    except ValueError:pass
    else:raise AssertionError('Zero reference accepted.')
    return {'indistinguishable_branches':20}

@test('Radiation local-derivative inverse and discriminant are exact')
def radiation_symbolic():
    H,R,C=sp.symbols('H R C',positive=True);L=H**2-R+C
    hd=-2*R+C;hdd=8*H*R-2*H*C
    exact(H**2+sp.Rational(3,2)*hd+hdd/(4*H)-L)
    exact(hd/2+hdd/(4*H)-R)
    exact(2*hd+hdd/(2*H)-C)
    exact(H*hdd-hd**2+2*H**2*hd-(4*L*R-C**2))
    return {'identities':4,'variables':'L=Lambda/3,R=m/(3a^4),C=k/a^2'}

@test('Positive radiation states recover from 240 chosen exact inputs')
def radiation_finite():
    worst=0;count=0
    for h in [F(1,2),F(1),F(2)]:
        for r in [F(n,20) for n in range(1,9)]:
            for c in [F(n,10) for n in range(5,15)]:
                L=h*h-r+c
                if L<=0:continue
                d=-2*r+c;e=8*h*r-2*h*c
                out=radiation_state(float(h),float(d),float(e))
                worst=max(worst,near([out.L,out.R,out.C],[float(L),float(r),float(c)],1e-11));count+=1
    return {'states':count,'max_recovery_error':worst}

@test('Branch discriminant transports with one exact fourth-power weight')
def invariant():
    h,L,R,C=sp.symbols('h L R C',real=True)
    D=4*L*R-C*C
    derivative=sp.diff(D,R)*(-4*h*R)+sp.diff(D,C)*(-2*h*C)
    exact(derivative+4*h*D)
    m,lam,k,a=sp.symbols('m Lambda k a',positive=True)
    exact(D.subs({L:lam/3,R:m/(3*a**4),C:k/a**2})-(4*m*lam/9-k*k)/a**4)
    return {'identities':2,'transport':'Ddot=-4 H D'}

@test('Same H and Hdot, three different global radiation branch classes')
def matched_jets():
    rows=[]
    for r,expected in [(F(1,8),'subcritical'),(F(1,4),'critical'),(F(1,2),'supercritical')]:
        h=F(1);hd=F(1);c=1+2*r;L=2+r;hdd=4*r-2
        d=h*hdd-hd*hd+2*h*h*hd;rho=4*L*r/(c*c)
        label='critical' if d==0 else ('supercritical' if d>0 else 'subcritical')
        require(label==expected)
        rows.append([str(r),str(L),str(c),str(h),str(hd),str(hdd),str(d),str(rho),label])
    save_csv('matched_expansion_jets.csv',['radiation_R','Lambda_L','curvature_C','H','Hdot','Hddot','D','rho','class'],rows)
    return {'rows':rows}

@test('Critical lower and upper branches have identical zero discriminant')
def critical_branches():
    t=sp.symbols('t',positive=True);xE=sp.Rational(1,2)
    xlow=xE*(1-sp.exp(-2*t));xhigh=xE+sp.exp(2*t)/4
    for x in (xlow,xhigh):
        h=x.diff(t)/(2*x);d=h.diff(t);e=d.diff(t)
        exact(h*e-d*d+2*h*h*d)
        exact(h*h+sp.Rational(3,2)*d+e/(4*h)-1)
    return {'critical_branches':2,'Lambda_over_3':1,'past_and_future_endpoints':'different; not inferred from D alone at equality'}

@test('Radiation branch profiles match an independent second-order integration')
def radiation_profiles():
    worst=0;rows=[]
    params=[(.125,2.125,1.25),(.25,2.25,1.5),(.5,2.5,2.)]
    for idx,(r,L,c) in enumerate(params):
        x0=1/c;v0=2*x0;xE=1/(2*L);b=2*math.sqrt(L)
        def formula(t):return xE+(x0-xE)*np.cosh(b*t)+v0/b*np.sinh(b*t)
        def rhs(t,y):return [y[1],4*L*y[0]-2]
        for end in [-2.,.8]:
            sol=solve_ivp(rhs,(0,end),[x0,v0],rtol=2e-12,atol=2e-14,method='DOP853',dense_output=True,max_step=.05)
            require(sol.success)
            tt=np.linspace(min(end,0),max(end,0),141)
            worst=max(worst,near(sol.sol(tt)[0],formula(tt),2e-9))
        for t in np.linspace(-2,.8,281):
            x=float(formula(t));rows.append([idx,t,x,math.sqrt(x/x0) if x>0 else ''])
    save_csv('matched_jet_histories.csv',['case','time','squared_scale','relative_scale'],rows)
    return {'histories':3,'forward_and_backward_integrations':6,'max_squared_scale_error':worst}

@test('Nonstatic turning-point recovery uses the third derivative of H')
def turning():
    worst=0;count=0
    for L in [.2,.5,1.,2.]:
        for R in [.1,.3,.7,1.5]:
            d=L-R
            if abs(d)<1e-10:continue
            h3=4*L*d-6*d*d
            q=radiation_at_turn(d,h3)
            worst=max(worst,near([q.L,q.R,q.C],[L,R,L+R],1e-11));count+=1
    return {'turning_states':count,'max_error':worst}

# Small interval operations with exact rational endpoints.
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def mul(a,b):
    vals=[x*y for x in a for y in b];return min(vals),max(vals)
def sq(a):
    return (F(0) if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def D_interval(h,d,e):return add(add(mul(h,e),neg(sq(d))),mul((F(2),F(2)),mul(sq(h),d)))

@test('Finite error bars do not mislabel the critical boundary')
def intervals():
    h=(F(999,1000),F(1001,1000));d=h;out={}
    for name,centre in [('subcritical',F(-3,2)),('critical',F(-1)),('supercritical',F(0))]:
        e=(centre-F(1,1000),centre+F(1,1000));lo,hi=D_interval(h,d,e)
        if name=='subcritical':require(hi<0)
        elif name=='supercritical':require(lo>0)
        else:require(lo<0<hi)
        out[name]=[str(lo),str(hi)]
    return {'exact_interval_results':out,'critical_label':'unresolved within stated error bars'}

@test('Adding dust generally violates the radiation-only consistency identity')
def dust_control():
    H,R,M,C=sp.symbols('H R M C',real=True);L=H**2-R-M+C
    hd=-2*R-sp.Rational(3,2)*M+C
    hdd=8*H*R+sp.Rational(9,2)*H*M-2*H*C
    D=sp.expand(H*hdd-hd**2+2*H*H*hd)
    deriv=sp.diff(D,H)*hd+sp.diff(D,R)*(-4*H*R)+sp.diff(D,M)*(-3*H*M)+sp.diff(D,C)*(-2*H*C)
    residual=sp.factor(deriv+4*H*D)
    require(residual!=0)
    exact(residual.subs(M,0))
    testval=residual.subs({H:1,R:sp.Rational(1,3),M:sp.Rational(1,5),C:sp.Rational(1,4)})
    require(testval!=0)
    return {'radiation_consistency_residual':str(residual),'nonzero_exact_control':str(testval)}

@test('Reciprocal parameter and endpoint prescriptions remain distinct')
def reciprocal():
    m,Lam,k=sp.symbols('m Lambda k',positive=True)
    b=3*k/(2*Lam);mp=b*b*Lam;lp=m/(b*b);rho=4*m*Lam/(9*k*k)
    exact(lp/Lam-rho);exact(mp*lp-m*Lam)
    bt=sp.sqrt(m/Lam);exact(bt*bt*Lam-m);exact(m/(bt*bt)-Lam)
    exact(6*k/bt/(4*Lam)-1/sp.sqrt(rho))
    return {'identities':5,'equal_curvature_and_preserved_Lambda':'rho=1','Tod_with_full_radiation_history':'rho>1, bridge ratio=rho^-1/2'}

@test('Weyl scale holonomy distinguishes local and global calibration')
def holonomy():
    # beta=b dtheta on a circle: locally exact, period 2*pi*b.
    b=sp.symbols('b',real=True);theta=sp.symbols('theta',real=True)
    exact(sp.integrate(b,(theta,0,2*sp.pi))-2*sp.pi*b)
    x,y=sp.symbols('x y',real=True);sigma=x*x+x*y+y*y
    exact(sp.diff(sp.diff(sigma,x),y)-sp.diff(sp.diff(sigma,y),x))
    require(sp.exp(-2*sp.pi)!=1)
    return {'period_for_beta_dtheta':'2*pi*b','local_closedness':'does not remove a nonzero global period'}


@test('Distance-only tidal trace is the exact lower bound over missing circulation')
def trace_lower_bound():
    rng=np.random.default_rng(31005);worst=0
    for _ in range(120):
        X=np.eye(3)+rng.normal(0,.13,(3,3));V=rng.normal(0,.2,(3,3));M=rng.normal(0,.2,(3,3));T=(M+M.T)/2
        G,Gd,Gdd,W=shape_record(X,V,T)
        B=tidal_material_form(G,Gd,Gdd,W)
        B0=tidal_material_form(G,Gd,Gdd,np.zeros((3,3)))
        gap=np.trace(np.linalg.solve(G,B-B0))
        ev,Q=np.linalg.eigh(G);invsqrt=(Q*(1/np.sqrt(ev)))@Q.T
        target=np.linalg.norm(invsqrt@W@invsqrt,'fro')**2/4
        worst=max(worst,near(gap,target,1e-11));require(gap>=-1e-12)
    return {'states':120,'max_identity_error':worst,'trace_difference':'one quarter squared Frobenius norm of G^-1/2 W G^-1/2'}


@test('The next expansion derivative exactly identifies dust in the enlarged model')
def dust_inverse():
    from geometry_recovery import dust_radiation_state
    H,R,M,C=sp.symbols('H R M C',positive=True);L=H**2-R-M+C
    hd=-2*R-sp.Rational(3,2)*M+C
    hdd=8*H*R+sp.Rational(9,2)*H*M-2*H*C
    h3=sp.diff(hdd,H)*hd+sp.diff(hdd,R)*(-4*H*R)+sp.diff(hdd,M)*(-3*H*M)+sp.diff(hdd,C)*(-2*H*C)
    D=H*hdd-hd**2+2*H*H*hd
    Dd=H*h3-hd*hdd+4*H*hd**2+2*H*H*hdd
    Mr=2*(Dd+4*H*D)/(3*H**3)
    exact(Mr-M)
    exact(H*H+sp.Rational(3,2)*hd+hdd/(4*H)+Mr/8-L)
    exact(hd/2+hdd/(4*H)-3*Mr/8-R)
    exact(2*hd+hdd/(2*H)+3*Mr/4-C)
    worst=0
    for i in range(1,121):
        values={H:sp.Rational(10+i%11,10),R:sp.Rational(1+i%7,20),M:sp.Rational(1+i%9,30),C:sp.Rational(10+i%13,10)}
        got=dust_radiation_state(float(values[H]),float(hd.subs(values)),float(hdd.subs(values)),float(h3.subs(values)))
        truth={'L':float(L.subs(values)),'R':float(values[R]),'dust':float(values[M]),'C':float(values[C])}
        worst=max(worst,near(list(got.values()),[truth[k] for k in got],1e-10))
    return {'exact_inverse_identities':4,'numerical_mixtures':120,'max_component_error':worst,'scope':'fixed dust+radiation+Lambda+curvature family'}

@test('Distinct expansion powers have a full-rank local reconstruction map')
def expansion_vandermonde():
    powers=[0,2,3,4]
    A=sp.Matrix([[(-n)**j for n in powers] for j in range(4)])
    require(A.det()==48)
    z=sp.Matrix(sp.symbols('Lambda_term curvature_term dust_term radiation_term'))
    exact(A.inv()*(A*z)-z)
    require(A[:3,:].rank()==3)
    return {'powers':powers,'four_by_four_determinant':48,'first_three_rows_rank':3,'derivative':'d/d ln(a)'}


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',type=Path,default=ROOT/'audit'/'execution_normal.json');args=parser.parse_args()
    results=[]
    for name,fn in TESTS:
        start=time.monotonic()
        try:
            detail=fn();results.append(dict(name=name,passed=True,seconds=time.monotonic()-start,detail=detail));print('PASS',name,flush=True)
        except Exception as exc:
            results.append(dict(name=name,passed=False,seconds=time.monotonic()-start,error=repr(exc)));print('FAIL',name,repr(exc),flush=True)
    report=dict(pass_id='05',scope='Exact identities, finite checks and declared theoretical models; no empirical dataset.',python=sys.version,optimize=sys.flags.optimize,platform=platform.platform(),numpy=np.__version__,scipy=scipy.__version__,sympy=sp.__version__,total=len(results),passed=sum(r['passed'] for r in results),code_hashes={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in Path(__file__).parent.glob('*.py')},results=results)
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(f"{report['passed']}/{report['total']} named methods passed; {args.output}")
    if report['passed']!=report['total']:sys.exit(1)
if __name__=='__main__':main()
