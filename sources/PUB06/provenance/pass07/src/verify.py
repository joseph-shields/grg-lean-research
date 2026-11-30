"""Reproduce Pass07 finite checks. Tests never rely on removable bare assert."""
from __future__ import annotations
import unittest, json, time, sys, platform, hashlib, itertools, importlib.util
from pathlib import Path
import numpy as np
import scipy, scipy.integrate as si
import sympy as sp
from gravity_readout import *

ROOT=Path(__file__).resolve().parents[1]
SCOPES={}
RNG=np.random.default_rng(20261010)
def record(name,**values):SCOPES[name]=values

def symbasis():
    return [sp.diag(1,-1,0),sp.diag(1,1,-2),sp.Matrix([[0,1,0],[1,0,0],[0,0,0]]),sp.Matrix([[0,0,1],[0,0,0],[1,0,0]]),sp.Matrix([[0,0,0],[0,0,1],[0,1,0]])]

def design_exact(ns,full=False,aps=()):
    blocks=[]
    for i,l in enumerate(ns):
        p=sp.eye(3)-l*l.T
        blocks.append(sp.Matrix.hstack(*[(b*l if full else p*b*l) for b in symbasis()]))
        if i in aps:blocks.append(sp.Matrix([[(l.T*b*l)[0] for b in symbasis()]]))
    return sp.Matrix.vstack(*blocks)

class Checks(unittest.TestCase):
    def close(self,a,b,tol=1e-11):self.assertTrue(np.allclose(a,b,rtol=tol,atol=tol),f'{a} != {b}')
    def test_01_stf_basis(self):
        bs=stf_basis();self.close(np.einsum('aij,bij->ab',bs,bs),np.eye(5));self.close(np.trace(bs,axis1=1,axis2=2),0)
    def test_02_orbit_average_tensor(self):
        # Independent integration in true anomaly, exact time-weight normalization.
        errors=[]
        for e in [0,.2,.7,.95]:
            a=2.;mu=3.;h=np.sqrt(mu*a*(1-e*e));period=2*np.pi*np.sqrt(a**3/mu)
            got=np.zeros((3,3))
            for i in range(2):
                for j in range(2):
                    def f(u):
                        n=np.array([np.cos(u),np.sin(u)]);r=a*(1-e*e)/(1+e*np.cos(u))
                        return n[i]*n[j]/(h*r*period)
                    got[i,j]=si.quad(f,0,2*np.pi,epsabs=1e-12)[0]
            want=np.diag([1,1,0])/(2*a**3*(1-e*e)**1.5)
            errors.append(np.linalg.norm(got-want));self.close(got,want)
        record('orbit_average',eccentricities=4,max_error=max(errors))
    def test_03_secular_torque_and_apsis(self):
        errors=[]
        for e in [.15,.5,.8]:
            mu=2.;a=3.;h=np.sqrt(mu*a*(1-e*e));period=2*np.pi*np.sqrt(a**3/mu)
            q=stf([.07,-.02,.04,.01,-.05]);l=np.array([0.,0.,1.]); ev=np.array([e,0.,0.])
            def integrand(f):
                r=a*(1-e*e)/(1+e*np.cos(f));x=r*np.array([np.cos(f),np.sin(f),0.]);v=mu/h*np.array([-np.sin(f),e+np.cos(f),0.])
                acc=quadrupole_acceleration(x,mu,q)+mu*x/r**3
                torque=np.cross(x,acc)
                edot=(np.cross(acc,[0,0,h])+np.cross(v,torque))/mu
                aps=l@np.cross(ev,edot)/(e*e)
                return np.r_[torque/h,aps]*r*r/(h*period)
            got=si.quad_vec(integrand,0,2*np.pi,epsabs=1e-12)[0]
            ld,ap=secular_rates(q,l,mu,a,e);want=np.r_[ld,ap]
            errors.append(np.max(abs(got-want)));self.close(got,want)
        record('secular_averaging',eccentricities=3,max_error=max(errors))
    def test_04_secular_decode(self):
        for _ in range(100):
            q=stf(RNG.normal(size=5));l=unit(RNG.normal(size=3));a=RNG.uniform(1,8);e=RNG.uniform(0,.95)
            ld,ap=secular_rates(q,l,3.,a,e);self.close(decode_secular(l,ld,ap,3.,a,e),q@l)
        record('secular_decode',states=100)
    def test_05_single_plane_rank(self):
        e=sp.Matrix([0,0,1]);self.assertEqual(design_exact([e]).rank(),2);self.assertEqual(design_exact([e],True).rank(),3)
    def test_06_orthogonal_blindness(self):
        ns=np.eye(3);q=np.diag([1.,2.,-3.]);self.close(measurement_matrix(ns)@coefficients(q),0)
        self.assertEqual(np.linalg.matrix_rank(measurement_matrix(ns)),3)
    def test_07_two_nodal_oblique_and_axial(self):
        z=sp.Matrix([0,0,1]);l=sp.Matrix([sp.Rational(3,5),0,sp.Rational(4,5)])
        self.assertEqual(design_exact([z,l]).rank(),4);self.assertEqual(design_exact([z,l],aps=(0,)).rank(),5)
        self.assertEqual(design_exact([z,sp.Matrix([1,0,0])],aps=(0,)).rank(),4)
    def test_08_two_full_nonparallel(self):
        ns=[sp.Matrix([0,0,1]),sp.Matrix([1,0,0])]
        self.assertEqual(design_exact(ns,True).rank(),5)
        self.assertEqual(design_exact(ns[:1]*2,True).rank(),3)
    def test_09_kernel_classification(self):
        candidates=np.array([[1,0,0],[0,1,0],[0,0,1],[3/5,4/5,0],[0,3/5,4/5],[4/5,0,3/5],[1/3,2/3,2/3]])
        n=0
        for mask in range(1,1<<len(candidates)):
            ns=candidates[[bool(mask&(1<<i)) for i in range(len(candidates))]]
            rank=np.linalg.matrix_rank(measurement_matrix(ns),tol=1e-9)
            self.assertEqual(rank,5-kernel_dimension(ns));n+=1
        record('plane_families',subsets=n)
    def test_10_coplanar_control(self):
        ns=np.array([[1,0,0],[.6,.8,0],[.8,-.6,0]])
        self.assertEqual(np.linalg.matrix_rank(measurement_matrix(ns)),4)
    def test_11_three_connected_planes(self):
        ns=np.array([[0,0,1],[.6,0,.8],[0,.6,.8]])
        self.assertEqual(np.linalg.matrix_rank(measurement_matrix(ns)),5)
    def test_12_icosahedral_isotropy_exact(self):
        p=(1+sp.sqrt(5))/2;norm=sp.sqrt(1+p*p)
        ns=[sp.Matrix(v)/norm for v in [(0,1,p),(0,1,-p),(1,p,0),(1,-p,0),(p,0,1),(p,0,-1)]]
        d=design_exact(ns);g=d.T*d;want=sp.diag(2,6,2,2,2)*sp.Rational(6,5)
        self.assertEqual(g.applyfunc(sp.simplify),want)
        self.close(measurement_matrix(icosahedral_normals()).T@measurement_matrix(icosahedral_normals()),1.2*np.eye(5))
    def test_13_each_normal_information_trace(self):
        for _ in range(100):
            d=measurement_matrix([RNG.normal(size=3)]);self.assertAlmostEqual(np.trace(d.T@d),1.,places=12)
    def test_14_isotropic_upper_bound(self):
        maxval=0.
        for _ in range(120):
            ns=RNG.normal(size=(6,3));d=measurement_matrix(ns);mn=np.linalg.eigvalsh(d.T@d)[0]
            maxval=max(maxval,mn);self.assertLessEqual(mn,1.2+1e-12)
        record('isotropic_design',random_six_plane_controls=120,max_random_minimum_eigenvalue=maxval,exact_optimum=1.2)
    def test_15_tensor_recovery(self):
        ns=icosahedral_normals();d=measurement_matrix(ns);maxerr=0.
        for _ in range(200):
            c=RNG.normal(size=5);q,info=recover_tensor(ns,d@c);err=np.linalg.norm(q-stf(c));maxerr=max(maxerr,err);self.close(q,stf(c));self.assertAlmostEqual(info['condition'],1.,places=12)
        record('tensor_recovery',states=200,max_frobenius_error=maxerr)
    def test_16_two_full_recovery(self):
        ns=np.array([[0,0,1],[.6,0,.8]]);d=measurement_matrix(ns,full=True)
        for _ in range(80):
            c=RNG.normal(size=5);q,_=recover_tensor(ns,d@c,full=True);self.close(q,stf(c))
    def test_17_closed_form_inverse(self):
        ns=icosahedral_normals()
        for _ in range(40):
            q=stf(RNG.normal(size=5));a=np.zeros((3,3))
            for l in ns:
                y=nodal(q,l);a+=(np.outer(y,l)+np.outer(l,y))/2
            self.close(5/6*a,q)
    def test_18_noise_bound(self):
        ns=icosahedral_normals();d=measurement_matrix(ns);errors=[]
        for _ in range(120):
            c=RNG.normal(size=5);noise=RNG.normal(size=d.shape[0])*1e-4
            q,_=recover_tensor(ns,d@c+noise);err=np.linalg.norm(q-stf(c));errors.append(err)
            self.assertLessEqual(err,np.linalg.norm(noise)/np.sqrt(1.2)+1e-12)
        record('noise',perturbations=120,max_error=max(errors))
    def test_19_rotation_covariance(self):
        for _ in range(30):
            rot,_=np.linalg.qr(RNG.normal(size=(3,3)));q=stf(RNG.normal(size=5));l=unit(RNG.normal(size=3))
            self.close(nodal(rot@q@rot.T,rot@l),rot@nodal(q,l))
    def test_20_incomplete_rejected(self):
        with self.assertRaises(ValueError):recover_tensor([[0,0,1]],[0,0,0])
        with self.assertRaises(ValueError):unit([0,0,0])
    def test_21_poisson_epicycle_identity(self):
        r=sp.symbols('r',positive=True);z=sp.symbols('z');f=sp.Function('Phi')(r,z)
        o=sp.diff(f,r)/r;k=sp.diff(f,r,2)+3*o;v=sp.diff(f,z,2)
        self.assertEqual(sp.simplify(k+v-2*o-(sp.diff(f,r,2)+sp.diff(f,r)/r+sp.diff(f,z,2))),0)
    def test_22_explicit_multipole_frequencies(self):
        r=sp.symbols('r',positive=True);z=sp.symbols('z');m,q,h,lam=sp.symbols('m q h lam');rr=sp.sqrt(r*r+z*z)
        f=-m/rr+q*sp.legendre(2,z/rr)/rr**3+h*sp.legendre(4,z/rr)/rr**5-lam*rr**2/2
        calc=[sp.diff(f,r)/r,sp.diff(f,r,2)+3*sp.diff(f,r)/r,sp.diff(f,z,2)]
        want=[m/r**3+sp.Rational(3,2)*q/r**5-lam-sp.Rational(15,8)*h/r**7,m/r**3-sp.Rational(3,2)*q/r**5-4*lam+sp.Rational(45,8)*h/r**7,m/r**3+sp.Rational(9,2)*q/r**5-lam-sp.Rational(75,8)*h/r**7]
        for a,b in zip(calc,want):self.assertEqual(sp.simplify(a.subs(z,0)-b),0)
    def test_23_epicyclic_inverse(self):
        mx=0.
        for _ in range(200):
            r=RNG.uniform(1.5,4);mu=RNG.uniform(1,3);q=RNG.uniform(-.1,.1);lam=RNG.uniform(-.001,.001)
            rec=invert_epicyclic(r,epicyclic_squared(r,mu,q,lam));err=max(abs(rec['mu_inferred']-mu),abs(rec['q2_inferred']-q),abs(rec['lam']-lam));mx=max(mx,err);self.assertLess(err,1e-11)
        record('planetary_inverse',states=200,max_absolute_error=mx)
    def test_24_same_circle_different_shape(self):
        r=3.;q1=.02;q2=.12;m1=1.;m2=m1-1.5*(q2-q1)/r**2
        f1=epicyclic_squared(r,m1,q1);f2=epicyclic_squared(r,m2,q2)
        self.assertAlmostEqual(f1[0],f2[0],places=14);self.assertGreater(abs(f1[1]-f2[1]),1e-4);self.assertGreater(abs(f1[2]-f2[2]),1e-4)
    def test_25_two_radius_source_closure(self):
        for _ in range(60):
            mu=RNG.uniform(1,3);q=RNG.uniform(-.1,.1);lam=RNG.uniform(-.001,.001)
            vals=[invert_epicyclic(r,epicyclic_squared(r,mu,q,lam)) for r in [2.,3.]]
            self.close(list(vals[0].values()),list(vals[1].values()))
    def test_26_higher_multipole_repair(self):
        mx=0.
        for _ in range(100):
            m=RNG.uniform(1,3);q=RNG.uniform(-.1,.1);h=RNG.uniform(-.1,.1);lam=RNG.uniform(-.001,.001);rs=[1.7,3.2]
            y=[epicyclic_squared(r,m,q,lam,h) for r in rs];rec=recover_j4(rs,y)
            err=max(abs(rec[k]-v) for k,v in zip(['mu','q2','q4','lam'],[m,q,h,lam]));mx=max(mx,err)
            self.assertLess(err,2e-11);self.assertLess(abs(rec['source_closure']),1e-11);self.assertLess(abs(rec['uniform_closure']),1e-11)
        record('higher_multipole',states=100,max_error=mx)
    def test_27_general_even_multipoles_cancel(self):
        r=sp.symbols('r',positive=True);z=sp.symbols('z');rr=sp.sqrt(r*r+z*z)
        for l in [0,2,4,6,8]:
            f=sp.legendre(l,z/rr)/rr**(l+1)
            self.assertEqual(sp.simplify((sp.diff(f,r,2)+sp.diff(f,r)/r+sp.diff(f,z,2)).subs(z,0)),0)
    def test_28_ppn_shared_parameter(self):
        c=299792458.;b=7e8;g=11.;mu=1e20
        for gamma in [.2,.7,1.,1.5]:
            t,a=ppn_readouts(mu,gamma,b,g,c);md=c**3*t/(2*g);ma=b*c*c*a/4
            self.close(md/mu,ma/mu);self.assertAlmostEqual(2*md/mu-1,gamma,places=12)
        t1,a1=ppn_readouts(mu,1.,b,g);t2,a2=ppn_readouts(4*mu/3,.5,b,g);self.close([t1,a1],[t2,a2])
    def test_29_slip_frame_invariance(self):
        q,v,u=sp.symbols('q v u');s=sp.Rational(3,4)*q-v
        self.assertEqual(sp.simplify(s.subs({q:q-sp.Rational(4,3)*u,v:v-u},simultaneous=True)-s),0)
    def test_30_density_gauge_and_continuity(self):
        dg,db,H,T,k,Z,q,v=sp.symbols('dg db H T k Z q v')
        E=dg-sp.Rational(4,3)*db
        self.assertEqual(sp.expand(E.subs({dg:dg+4*H*T,db:db+3*H*T},simultaneous=True)-E),0)
        ep=-k*(sp.Rational(4,3)*Z+q)+sp.Rational(4,3)*k*(Z+v)
        self.assertEqual(sp.expand(ep+sp.Rational(4,3)*k*(sp.Rational(3,4)*q-v)),0)
    def test_31_density_integral_control(self):
        k=.03;t=np.linspace(0,3,10001);S=np.sin(t);E=4*k/3*(np.cos(t)-1)
        residual=E[-1]-E[0]+4*k/3*si.simpson(S,x=t)
        self.assertLess(abs(residual),1e-12)
        fake=-10*(1+S);wrong=E[-1]-E[0]+4*k/3*si.simpson(fake,x=t)
        self.assertGreater(abs(wrong),1)
        record('continuity',sample_points=len(t),correct_residual=float(residual),wrong_units_residual=float(wrong))
    def test_32_terminal_record_correlation_control(self):
        # A changed non-monoidal ensemble with the SAME one-root marginals.
        r=1/(1+np.sqrt(5));n=240;ind=r**n;eps=ind/r
        mixed=(1-eps)*ind+eps*r
        self.assertAlmostEqual(mixed/ind,2.,places=12)
        self.close((1-eps)*r+eps*r,r)
        record('terminal_record',root_count=n,independent_probability=ind,shared_event_mixture_for_doubling=eps)
    def test_33_source_dictionary_inputs(self):
        path=ROOT/'originals/continuance_camb_mode_tracker.py';spec=importlib.util.spec_from_file_location('original_camb',path);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
        class Params:
            def __init__(self):self.InitPower=self;self.record={}
            def set_cosmology(self,**kw):self.record['cosmology']=kw
            def set_params(self,**kw):self.record['primordial']=kw
            def set_dark_energy(self,**kw):self.record['dark_energy']=kw
        class Mock:CAMBparams=Params
        p,meta=mod.planck_params(Mock);q,meta2=mod.limb_params(Mock)
        self.assertEqual(p.record['cosmology']['H0'],67.36);self.assertEqual(q.record['cosmology']['H0'],67.4)
        self.assertIn('As',q.record['primordial']);self.assertIn('w',q.record['dark_energy'])
        (ROOT/'data/camb_input_dictionary.json').write_text(json.dumps({'method':'parameter capture, not CAMB execution','planck':p.record,'limb':q.record,'limb_metadata':meta2},indent=2))
        record('camb_dictionary',models=2,transfer_evolution_executed=False)

    def test_34_positive_mass_shell_realization(self):
        # Continuous positivity follows from |epsilon| ||A||_op < 1.
        # Independent Gauss/Fourier integration checks the shell moments.
        z,w=np.polynomial.legendre.leggauss(8)
        phi=np.arange(16)*2*np.pi/16
        nodes=[];weights=[]
        for zi,wi in zip(z,w):
            for angle in phi:
                nodes.append([np.sqrt(1-zi*zi)*np.cos(angle),np.sqrt(1-zi*zi)*np.sin(angle),zi])
                weights.append(wi*2*np.pi/16)
        nodes=np.array(nodes);weights=np.array(weights);mass=2.;radius=3.;epsilon=.2;maximum=0.
        for _ in range(64):
            a=stf(RNG.normal(size=5));a/=np.linalg.norm(a,2)
            sigma=mass/(4*np.pi)*(1+epsilon*np.einsum('ni,ij,nj->n',nodes,a,nodes))
            self.assertGreater(np.min(sigma),0.)
            self.assertAlmostEqual(np.dot(weights,sigma),mass,places=12)
            first=np.einsum('n,n,ni->i',weights,sigma,nodes);self.close(first,0)
            moments=radius**2*np.einsum('n,n,ni,nj->ij',weights,sigma,nodes,nodes)
            q=moments-np.trace(moments)*np.eye(3)/3
            target=2*mass*radius**2*epsilon*a/15
            maximum=max(maximum,np.linalg.norm(q-target));self.close(q,target)
        record('positive_shell',states=64,quadrature_nodes=128,max_error=maximum)

if __name__=='__main__':
    ROOT.joinpath('audit').mkdir(exist_ok=True);ROOT.joinpath('data').mkdir(exist_ok=True)
    t=time.time();suite=unittest.defaultTestLoader.loadTestsFromTestCase(Checks);result=unittest.TextTestRunner(verbosity=2).run(suite)
    payload={'suite':'Pass07','success':result.wasSuccessful(),'methods':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'optimized':not __debug__,'seconds':time.time()-t,'python':sys.version,'platform':platform.platform(),'numpy':np.__version__,'scipy':scipy.__version__,'sympy':sp.__version__,'scopes':SCOPES,'source_hashes':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in Path(__file__).resolve().parent.glob('*.py')}}
    (ROOT/'audit'/('execution_optimized.json' if not __debug__ else 'execution_normal.json')).write_text(json.dumps(payload,indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
