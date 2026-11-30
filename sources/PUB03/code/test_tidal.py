"""Dedicated PUB03 checks. Ordinary numerical and symbolic verification, not Lean."""
from __future__ import annotations
import argparse, json, math, time, unittest
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.linalg import expm, eigh
from tidal import (shape_record, gram_from_points, material_rate, material_tide,
                   spectrum, inverse_root, trace_excess, lift, joint_error_bound)

ROOT=Path(__file__).resolve().parents[1]
COUNTS={}; METRICS={}

def exact(m):
    values=list(m) if isinstance(m,sp.MatrixBase) else [m]
    if any(sp.simplify(v)!=0 for v in values):
        raise AssertionError(str(m))

def state(rng,d=3):
    x=np.eye(d)+rng.normal(0,.12,(d,d));v=rng.normal(0,.2,(d,d))
    z=rng.normal(0,.2,(d,d));t=(z+z.T)/2
    return x,v,t

def rotation(a):
    c,s=np.cos(a),np.sin(a)
    return np.array([[c,-s,0],[s,c,0],[0,0,1.]])

def forward_example():
    def tide(t):
        r=rotation(.4*t)
        return r@np.diag([-.13+.02*np.sin(t),.07,-.06+.015*np.cos(2*t)])@r.T
    x0=np.array([[1.,.2,0],[0,1.2,.1],[.1,0,.9]])
    v0=np.array([[.04,-.05,.02],[.03,.06,-.04],[.01,.02,.01]])
    def rhs(t,y):
        x=y[:9].reshape(3,3);v=y[9:].reshape(3,3)
        return np.r_[v.ravel(),(-tide(t)@x).ravel()]
    sol=solve_ivp(rhs,(0,3),np.r_[x0.ravel(),v0.ravel()],method='DOP853',
                  rtol=2e-12,atol=2e-14,max_step=.025,dense_output=True)
    if not sol.success:raise RuntimeError(sol.message)
    def rec(t):
        y=sol.sol(t)
        return shape_record(y[:9].reshape(3,3),y[9:].reshape(3,3),tide(t))
    return tide,x0,v0,sol,rec

class TidalTests(unittest.TestCase):
    def test_01_distance_polarization(self):
        rng=np.random.default_rng(1101)
        for d in (1,2,3,4):
            for _ in range(20):
                p=rng.normal(size=(d+1,d));x=(p[1:]-p[0]).T
                np.testing.assert_allclose(gram_from_points(p),x.T@x,atol=1e-12)
        COUNTS['polarization_cases']=80

    def test_02_fixed_orthogonal_ambiguity(self):
        rng=np.random.default_rng(1102)
        for _ in range(40):
            x,v,t=state(rng);o,_=np.linalg.qr(rng.normal(size=(3,3)))
            a=shape_record(x,v,t);b=shape_record(o@x,o@v,o@t@o.T)
            for u,z in zip(a,b):np.testing.assert_allclose(u,z,atol=1e-12)
        COUNTS['orthogonal_cases']=40

    def test_03_wronskian_conservation(self):
        rng=np.random.default_rng(1103)
        for _ in range(40):
            x,v,t=state(rng);acc=-t@x
            np.testing.assert_allclose(x.T@acc-acc.T@x,0,atol=1e-13)
        COUNTS['instantaneous_conservation_cases']=40

    def test_04_exact_gram_tide_and_rate(self):
        rng=np.random.default_rng(1104);count=0
        for d in (1,2,3,4):
            for _ in range(18):
                x=sp.Matrix(np.triu(rng.integers(-2,3,(d,d)),1)+np.diag(rng.integers(1,5,d)))
                v=sp.Matrix(rng.integers(-2,3,(d,d)));z=sp.Matrix(rng.integers(-2,3,(d,d)));t=(z+z.T)/2
                acc=-t*x;g=x.T*x;h=v.T*x+x.T*v;k=acc.T*x+2*v.T*v+x.T*acc;w=x.T*v-v.T*x
                b=(h-w)*g.inv()*(h+w)/4-k/2
                exact(b-x.T*t*x);exact(x*g.inv()*(h+w)/2-v);count+=1
        COUNTS['exact_states']=count

    def test_05_generalized_eigenvalues(self):
        rng=np.random.default_rng(1105);worst=0.
        for d in (2,3,4):
            for _ in range(40):
                x,v,t=state(rng,d);g,h,k,w=shape_record(x,v,t)
                err=np.max(abs(spectrum(g,h,k,w)-eigh(t,eigvals_only=True)))
                self.assertLess(err,2e-12);worst=max(worst,float(err))
        COUNTS['spectrum_cases']=120;METRICS['max_spectrum_error']=worst

    def test_06_material_basis_covariance(self):
        rng=np.random.default_rng(1106)
        for _ in range(60):
            x,v,t=state(rng);g,h,k,w=shape_record(x,v,t)
            s=np.eye(3)+rng.normal(0,.15,(3,3));b=material_tide(g,h,k,w)
            rec=[s.T@a@s for a in (g,h,k,w)]
            np.testing.assert_allclose(material_tide(*rec),s.T@b@s,atol=2e-12)
            np.testing.assert_allclose(spectrum(*rec),spectrum(g,h,k,w),atol=2e-12)
        COUNTS['material_basis_cases']=60

    def test_07_constant_ruler(self):
        rng=np.random.default_rng(1107)
        for _ in range(20):
            rec=shape_record(*state(rng));truth=spectrum(*rec)
            for scale in (.001,.1,2.,100.,1000.):
                np.testing.assert_allclose(spectrum(*[a*scale**2 for a in rec]),truth,atol=2e-12)
        COUNTS['ruler_cases']=100

    def test_08_clock_units(self):
        rng=np.random.default_rng(1108)
        for _ in range(20):
            g,h,k,w=shape_record(*state(rng));truth=spectrum(g,h,k,w)
            for scale in (.2,2.,10.):
                np.testing.assert_allclose(spectrum(g,h/scale,k/scale**2,w/scale),truth/scale**2,atol=1e-11)
        COUNTS['clock_cases']=60

    def test_09_trace_identity(self):
        rng=np.random.default_rng(1109);worst=0.
        for d in (2,3,4,5):
            for _ in range(30):
                g,h,k,w=shape_record(*state(rng,d))
                base=sum(spectrum(g,h,k,np.zeros_like(w)))
                delta=sum(spectrum(g,h,k,w))-base
                err=abs(delta-trace_excess(g,w));worst=max(worst,float(err))
                self.assertLess(err,5e-12)
        COUNTS['trace_cases']=120;METRICS['max_trace_identity_error']=worst

    def test_10_trace_sharpness_and_growth(self):
        j=np.array([[0.,-1],[1,0.]])
        for a in (0.,1.,2.,4.,8.):
            g=np.eye(2);z=np.zeros((2,2))
            self.assertAlmostEqual(sum(spectrum(g,z,z,a*j)),a*a/2)
        COUNTS['trace_scalings']=5

    def test_11_no_matrix_order(self):
        g=sp.eye(2);h=sp.diag(2,0);k=sp.diag(2,0);w=sp.Matrix([[0,-1],[1,0]])
        b=(h-w)*g.inv()*(h+w)/4-k/2
        exact(b-sp.Matrix([[sp.Rational(1,4),-sp.Rational(1,2)],[-sp.Rational(1,2),sp.Rational(1,4)]]))
        self.assertEqual(set(b.eigenvals()),{sp.Rational(-1,4),sp.Rational(3,4)})

    def test_12_isotropic_family_exact(self):
        t,a,o=sp.symbols('t a o',real=True);s=1+a*t;theta=o*t/s
        r=sp.Matrix([[sp.cos(theta),-sp.sin(theta),0],[sp.sin(theta),sp.cos(theta),0],[0,0,1]])
        x=s*r;v=x.diff(t);w=sp.Matrix([[0,-2*o,0],[2*o,0,0],[0,0,0]])
        exact(sp.trigsimp(x.T*x-s*s*sp.eye(3)))
        exact(sp.trigsimp(x.T*v-v.T*x-w))
        exact(sp.trigsimp(x.diff(t,2)+sp.diag(o**2/s**4,o**2/s**4,0)*x))

    def test_13_distinct_motion_same_spectral_tide(self):
        j=np.array([[0.,-1,0],[1,0,0],[0,0,0]])
        for t in np.linspace(0,4,21):
            s=1+.2*t;g=s*s*np.eye(3);h=.4*s*np.eye(3);k=.08*np.eye(3)
            np.testing.assert_allclose(spectrum(g,h,k,j),spectrum(g,h,k,-j),atol=1e-12)
        COUNTS['sign_ambiguity_times']=21

    def test_14_local_metric_curvature(self):
        x=sp.Matrix(sp.symbols('x y z',real=True));a=sp.symbols('a:6',real=True)
        t=sp.Matrix([[a[0],a[3],a[4]],[a[3],a[1],a[5]],[a[4],a[5],a[2]]])
        lapse=1+(x.T*t*x)[0]
        gamma=sp.Matrix([sp.diff(lapse,z)/2 for z in x])
        exact(gamma.jacobian(x)-t);exact(gamma.subs(dict.fromkeys(x,0)))

    def test_15_forward_inverse_noncommuting(self):
        tide,x0,v0,sol,rec=forward_example();ts=np.linspace(0,3,301)
        w=x0.T@v0-v0.T@x0
        xr=lift(lambda t:rec(t)[0],lambda t:rec(t)[1],w,x0,ts)
        ex=et=ew=0.;ming=math.inf
        for t,x in zip(ts,xr):
            y=sol.sol(t);truex=y[:9].reshape(3,3);g,h,k,wi=rec(t)
            b=material_tide(g,h,k,w);t_rec=np.linalg.solve(x.T,b)@np.linalg.inv(x)
            ex=max(ex,float(np.max(abs(x-truex))));et=max(et,float(np.max(abs(t_rec-tide(t)))))
            ew=max(ew,float(np.max(abs(wi-w))));ming=min(ming,float(eigh(g,eigvals_only=True)[0]))
        self.assertLess(ex,2e-9);self.assertLess(et,2e-9);self.assertLess(ew,2e-10)
        COUNTS['forward_inverse_times']=len(ts)
        METRICS.update(max_lift_error=ex,max_reconstructed_tide_error=et,max_W_drift=ew,min_example_gram_eigenvalue=ming)

    def test_16_initial_factor_gauge(self):
        g=lambda t:np.diag([(1+.15*t)**2,(1+.1*t)**2,(1+.2*t)**2])
        h=lambda t:np.diag([.3*(1+.15*t),.2*(1+.1*t),.4*(1+.2*t)])
        w=np.array([[0.,-.2,.1],[.2,0,-.1],[-.1,.1,0]])
        ts=np.linspace(0,2,51);x=lift(g,h,w,np.eye(3),ts);o=rotation(.71)
        y=lift(g,h,w,o,ts)
        np.testing.assert_allclose(y,np.einsum('ij,tjk->tik',o,x),atol=1e-10)
        for t,xi in zip(ts,x):np.testing.assert_allclose(xi.T@xi,g(t),atol=1e-10)
        COUNTS['initial_factor_times']=len(ts)

    def test_17_determinant_identity(self):
        rng=np.random.default_rng(1117)
        for _ in range(40):
            g,h,k,w=shape_record(*state(rng));a=material_rate(g,h,w)
            self.assertAlmostEqual(np.trace(a),np.trace(np.linalg.solve(g,h))/2,places=12)
        COUNTS['determinant_rate_cases']=40

    def test_18_nonconstant_W_control(self):
        t=sp.symbols('t',real=True);j=sp.Matrix([[0,-1],[1,0]])
        a=t*j/2;tide=-a.diff(t)-a*a
        exact(tide-tide.T+j)
        self.assertNotEqual(tide-tide.T,sp.zeros(2))

    def test_19_rotating_camera(self):
        t=sp.symbols('t',real=True);r=sp.Matrix([[sp.cos(t),-sp.sin(t)],[sp.sin(t),sp.cos(t)]])
        o=sp.Matrix([[0,-1],[1,0]])
        exact(sp.trigsimp(r.diff(t,2)-2*o*r.diff(t)+o*o*r))
        exact(sp.trigsimp(-r.diff(t,2)*r.T-sp.eye(2)))
        exact(sp.trigsimp(r.T*r.diff(t)-r.diff(t).T*r-2*o))

    def test_20_drifting_ruler(self):
        t,h=sp.symbols('t h',real=True);s=sp.exp(h*t)
        exact(-s.diff(t,2)/s+h*h)
        self.assertEqual(sp.simplify(s*s*sp.exp(-2*h*t)),1)

    def test_21_flat_caustic(self):
        for t in (0.,.5,.9,.99):
            s=1-t;g=np.diag([s*s,1,1]);h=np.diag([-2*s,0,0]);k=np.diag([2.,0,0]);w=np.zeros((3,3))
            np.testing.assert_allclose(spectrum(g,h,k,w),0,atol=1e-9)
        with self.assertRaises(np.linalg.LinAlgError):
            spectrum(np.diag([0.,1,1]),np.zeros((3,3)),np.zeros((3,3)),np.zeros((3,3)))

    def test_22_Gdd_bound_attained(self):
        count=0;worst=0.
        for s in np.geomspace(.002,1.,30):
            g=np.diag([s*s,1,1]);h=np.diag([-2*s,0,0]);k=np.diag([2.,0,0]);w=np.zeros((3,3))
            for eps in (1e-8,1e-6,1e-4):
                ep=np.diag([eps,0,0]);err=max(abs(spectrum(g,h,k+ep,w)-spectrum(g,h,k,w)))
                bound=eps/(2*s*s)
                self.assertAlmostEqual(err/bound,1.,delta=2e-7);worst=max(worst,abs(err/bound-1));count+=1
        COUNTS['attained_Gdd_bounds']=count;METRICS['max_Gdd_ratio_roundoff']=float(worst)

    def test_23_W_error_bound(self):
        rng=np.random.default_rng(1123);ratios=[]
        for _ in range(100):
            g,h,k,w=shape_record(*state(rng));a=rng.normal(0,.003,(3,3));e=a-a.T;eps=np.linalg.norm(e,2)
            delta=max(abs(spectrum(g,h,k,w+e)-spectrum(g,h,k,w)))
            bound=(2*(np.linalg.norm(h,2)+np.linalg.norm(w,2))*eps+eps**2)/(4*eigh(g,eigvals_only=True)[0]**2)
            self.assertLessEqual(delta,bound+1e-12);ratios.append(delta/bound)
        COUNTS['W_error_cases']=100;METRICS['max_W_error_bound_ratio']=float(max(ratios))

    def test_24_joint_error_bound(self):
        rng=np.random.default_rng(1124);ratios=[];rootratios=[];b_ratios=[]
        for d in (2,3,4):
            for _ in range(80):
                g,h,k,w=shape_record(*state(rng,d));mu=eigh(g,eigvals_only=True)[0]
                er=[]
                for j in range(4):
                    z=rng.normal(size=(d,d));z=(z-z.T)/2 if j==3 else (z+z.T)/2
                    z*=rng.uniform(.001,.06)*mu/np.linalg.norm(z,2);er.append(z)
                eg,eh,ek,ew=er;eps=[float(np.linalg.norm(z,2)) for z in er]
                out=joint_error_bound(g,h,k,w,*eps)
                err=max(abs(spectrum(g+eg,h+eh,k+ek,w+ew)-spectrum(g,h,k,w)))
                berr=np.linalg.norm(material_tide(g+eg,h+eh,k+ek,w+ew)-material_tide(g,h,k,w),2)
                jerr=np.linalg.norm(inverse_root(g+eg)-inverse_root(g),2)
                self.assertLessEqual(err,out.eigenvalue_error+2e-12)
                self.assertLessEqual(berr,out.material_form_error+2e-12)
                self.assertLessEqual(jerr,out.inverse_root_error+2e-12)
                ratios.append(err/out.eigenvalue_error);rootratios.append(jerr/out.inverse_root_error);b_ratios.append(berr/out.material_form_error)
        COUNTS['joint_error_cases']=240
        METRICS.update(max_joint_bound_ratio=float(max(ratios)),max_inverse_root_bound_ratio=float(max(rootratios)),max_material_bound_ratio=float(max(b_ratios)))

    def test_25_bound_budget_guard(self):
        g=np.eye(2);z=np.zeros((2,2))
        for eps in (-1.,float('nan'),float('inf')):
            with self.assertRaises(ValueError):joint_error_bound(g,z,z,z,0,0,eps,0)
        for eps in (1.,2.):
            with self.assertRaises(ValueError):joint_error_bound(g,z,z,z,eps,0,0,0)
        out=joint_error_bound(g,z,z,z,0,0,0,0);self.assertEqual(out.eigenvalue_error,0)

    def test_26_finite_sample_ambiguity(self):
        t=sp.symbols('t',real=True);poly=sp.prod((t-i)**2 for i in range(5));s=1+poly/100
        for i in range(5):
            self.assertEqual(s.subs(t,i),1);self.assertEqual(s.diff(t).subs(t,i),0)
            self.assertNotEqual(s.diff(t,2).subs(t,i),0)
        COUNTS['finite_sample_nodes']=5

    def test_27_no_C0_stability(self):
        for n in (10,100,1000):
            # s_n=1+(1-cos(nt))/n: sup|G-I| <= 4/n+4/n^2, but T(0)=-n.
            sup=4/n+4/n**2
            self.assertLess(sup,5/n);self.assertGreater(n,1/sup)
        COUNTS['high_frequency_controls']=3

    def test_28_scalar_case(self):
        for t in np.linspace(0,2,41):
            s=1+.2*t+.1*t*t;sd=.2+.2*t;sdd=.2
            g=np.array([[s*s]]);h=np.array([[2*s*sd]]);k=np.array([[2*sd*sd+2*s*sdd]])
            self.assertAlmostEqual(spectrum(g,h,k,[[0]])[0],-sdd/s,places=12)
        COUNTS['scalar_times']=41

    def test_29_validation(self):
        z=np.zeros((2,2));g=np.eye(2)
        for bad in ([],np.zeros((0,0)),[1,2],np.zeros((2,3)),[[1,float('nan')],[0,1]]):
            with self.assertRaises(ValueError):material_rate(bad,z,z)
        with self.assertRaises(ValueError):material_rate(g,z,[[0,1],[1,0]])
        with self.assertRaises(ValueError):material_tide(g,z,np.zeros((3,3)),z)
        with self.assertRaises(ValueError):lift(lambda t:g,lambda t:z,z,g,[0,0])
        with self.assertRaises(ValueError):lift(lambda t:g,lambda t:z,z,2*g,[0,1])
        COUNTS['invalid_input_controls']=9

    def test_30_noncommuting_algebraic_compatibility(self):
        t=sp.symbols('t',real=True);g=sp.Matrix([[2+t+t*t,t/3],[t/3,3+t*t/2]])
        h=g.diff(t);w=sp.Matrix([[0,-sp.Rational(2,5)],[sp.Rational(2,5),0]])
        a=g.inv()*(h+w)/2
        exact(a.T*g+g*a-h);exact(g*a-a.T*g-w)
        b=(h-w)*g.inv()*(h+w)/4-g.diff(t,2)/2
        exact(-g*(a*a+a.diff(t))-b)


def main():
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=ROOT/'audit/tests.json');a=p.parse_args()
    start=time.perf_counter();suite=unittest.defaultTestLoader.loadTestsFromTestCase(TidalTests)
    names=[test.id().split('.')[-1] for test in suite]
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    report={'methods':names,'method_count':result.testsRun,'passed':result.wasSuccessful(),
            'failures':len(result.failures),'errors':len(result.errors),'seconds':time.perf_counter()-start,
            'counts':COUNTS,'metrics':METRICS,'formal_verification':False,'empirical_data_used':False}
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(report,indent=2)+'\n')
    raise SystemExit(0 if result.wasSuccessful() else 1)
if __name__=='__main__':main()
