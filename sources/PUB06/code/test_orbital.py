"""Independent exact and numerical checks of this manuscript's declared tasks."""
from __future__ import annotations
import itertools
import unittest
import numpy as np
import sympy as sp
from scipy.integrate import quad_vec
from orbital import *

SCOPES={}

def record(key, **values): SCOPES[key]=values

def exact_basis():
    b=[sp.diag(1,-1,0)/sp.sqrt(2),sp.diag(1,1,-2)/sp.sqrt(6)]
    for i,j in [(0,1),(0,2),(1,2)]:
        q=sp.zeros(3);q[i,j]=q[j,i]=1/sp.sqrt(2);b.append(q)
    return b

def exact_design(vectors, full=False):
    bs=[sp.diag(1,-1,0),sp.diag(1,1,-2)]
    for i,j in [(0,1),(0,2),(1,2)]:
        q=sp.zeros(3);q[i,j]=q[j,i]=1;bs.append(q)
    out=[]
    for v in vectors:
        n=sp.Matrix(v);p=sp.eye(3)-n*n.T/(n.dot(n))
        out.append(sp.Matrix.hstack(*[(b*n if full else p*b*n) for b in bs]))
    return sp.Matrix.vstack(*out)

def combinatorial_kernel(vectors):
    vs=[sp.Matrix(v) for v in vectors];seen=set();components=0
    for i in range(len(vs)):
        if i in seen:continue
        components+=1;stack=[i];seen.add(i)
        while stack:
            j=stack.pop()
            for k in range(len(vs)):
                if k not in seen and vs[j].dot(vs[k])!=0:seen.add(k);stack.append(k)
    r=sp.Matrix.hstack(*vs).rank();s=3-r
    return int(components+s*(s+1)//2-1)

def exact_infos():
    p=(1+sp.sqrt(5))/2;vs=[sp.Matrix(x) for x in [(0,1,p),(0,1,-p),(1,p,0),(1,-p,0),(p,0,1),(p,0,-1)]]
    bs=exact_basis();out=[]
    for v in vs:
        v2=sp.simplify(v.dot(v));h=sp.zeros(5)
        for a in range(5):
            for b in range(5):
                h[a,b]=sp.simplify((v.T*bs[a]*bs[b]*v)[0]/v2-(v.T*bs[a]*v)[0]*(v.T*bs[b]*v)[0]/v2**2)
        out.append(h)
    return out

class Checks(unittest.TestCase):
    def setUp(self):self.rng=np.random.default_rng(11062026+int(self._testMethodName.split('_')[1]))
    def close(self,a,b,tol=2e-11):self.assertTrue(np.allclose(a,b,atol=tol,rtol=tol),str((a,b)))
    def test_01_basis_and_coordinates(self):
        self.close(np.einsum('aij,bij->ab',basis(),basis()),np.eye(5))
        for _ in range(40):
            q=self.rng.normal(size=5);self.close(coefficients(tensor(q)),q)
        record('coordinate_roundtrips',cases=40)
    def test_02_quadrupole_force_gradient(self):
        x,y,z=sp.symbols('x y z',real=True);v=sp.Matrix([x,y,z]);q=sp.Matrix([[1,2,3],[2,-4,5],[3,5,3]]);r=sp.sqrt(v.dot(v))
        phi=-3*(v.T*q*v)[0]/(2*r**5)
        direct=-sp.Matrix([sp.diff(phi,w) for w in [x,y,z]])
        target=3*q*v/r**5-sp.Rational(15,2)*(v.T*q*v)[0]*v/r**7
        self.assertEqual((direct-target).applyfunc(sp.simplify),sp.zeros(3,1))
    def test_03_kepler_average(self):
        errors=[]
        for e in [0.,.1,.3,.6,.8,.95]:
            a=3.;mu=2.;h=np.sqrt(mu*a*(1-e*e));period=2*np.pi*np.sqrt(a**3/mu)
            def fun(f):
                n=np.array([np.cos(f),np.sin(f),0]);r=a*(1-e*e)/(1+e*np.cos(f))
                return np.outer(n,n)/(r*h*period)
            actual=quad_vec(fun,0,2*np.pi,epsabs=1e-12)[0]
            expected=np.diag([1,1,0])/(2*a**3*(1-e*e)**1.5)
            self.close(actual,expected);errors.append(float(np.linalg.norm(actual-expected)))
        record('kepler_average',eccentricities=6,max_error=max(errors))
    def test_04_force_to_secular_readout(self):
        errors=[]
        for e in [.1,.25,.6,.85]:
            for _ in range(3):
                q=tensor(.02*self.rng.normal(size=5));mu=2.;a=4.;h=np.sqrt(mu*a*(1-e*e));period=2*np.pi*np.sqrt(a**3/mu)
                def integrand(f):
                    r=a*(1-e*e)/(1+e*np.cos(f));x=r*np.array([np.cos(f),np.sin(f),0.]);v=mu/h*np.array([-np.sin(f),e+np.cos(f),0.])
                    acc=acceleration(x,mu,q)+mu*x/r**3; torque=np.cross(x,acc)
                    edot=(np.cross(acc,[0,0,h])+np.cross(v,torque))/mu
                    return np.r_[torque/h,edot[1]/e]*r*r/(h*period)
                got=quad_vec(integrand,0,2*np.pi,epsabs=1e-12)[0];ld,ap=secular_rates(q,[0,0,1],mu,a,e)
                self.close(got,np.r_[ld,ap]);errors.append(float(np.max(abs(got-np.r_[ld,ap]))))
        record('independent_force_averages',cases=12,max_error=max(errors))
    def test_05_positive_sources(self):
        zs,ws=np.polynomial.legendre.leggauss(10);ps=np.arange(20)*np.pi/10
        ns=np.array([[np.sqrt(1-z*z)*np.cos(p),np.sqrt(1-z*z)*np.sin(p),z] for z in zs for p in ps]); weights=np.repeat(ws,20)*np.pi/10
        for _ in range(48):
            q=tensor(self.rng.normal(size=5));q/=np.linalg.norm(q,2);ep=.3;mass=2.;radius=3.
            sig=mass/(4*np.pi)*(1+ep*np.einsum('ni,ij,nj->n',ns,q,ns))
            self.assertGreater(sig.min(),0);self.close(weights@sig,mass)
            moment=radius**2*np.einsum('n,n,ni,nj->ij',weights,sig,ns,ns);moment-=np.trace(moment)*np.eye(3)/3
            self.close(moment,2*mass*radius**2*ep*q/15)
        record('positive_source_shells',cases=48,nodes=200)
    def test_06_complete_exact_kernel_inventory(self):
        vs=[[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]];count=0
        for k in range(1,8):
            for sub in itertools.combinations(vs,k):
                self.assertEqual(5-exact_design(sub).rank(),combinatorial_kernel(sub));count+=1
        record('exact_direction_subsets',count=count)
    def test_07_perpendicular_blind_witness(self):
        q=np.diag([1.,2.,-3.]);self.close(design(np.eye(3))@coefficients(q),0)
        self.close([apsidal_readout(q,n) for n in np.eye(3)],[1,2,-3])
    def test_08_two_full_inverse(self):
        maximum=0.;completed=0
        for _ in range(180):
            q=tensor(self.rng.normal(size=5));ns=normals(self.rng.normal(size=(2,3)))
            if abs(ns[0]@ns[1])>.98:continue
            completed+=1
            out=recover_two_full(ns,np.array([q@n for n in ns]));maximum=max(maximum,float(np.linalg.norm(q-out)));self.close(q,out)
        record('two_full_inverse',attempted=180,completed=completed,skipped=180-completed,max_error=maximum)
    def test_09_two_full_invalid_and_consistency(self):
        with self.assertRaises(ValueError):recover_two_full([[0,0,1],[0,0,-1]],np.zeros((2,3)))
        with self.assertRaises(ValueError):recover_two_full([[1,0,0],[0,1,0]],[[1,2,3],[5,6,7]])
    def test_10_two_full_spectrum(self):
        for c in np.linspace(0,1,201):
            d=design([[1,0,0],[c,np.sqrt(max(0,1-c*c)),0]],full=True)
            self.close(np.linalg.eigvalsh(d.T@d),full_pair_spectrum(c))
        record('full_pair_angles',count=201)
    def test_11_two_full_exact_spectrum_block(self):
        c=sp.symbols('c',real=True);bs=exact_basis();aa=sp.diag(1+c,1-c,0)
        h=sp.Matrix([[sp.trace(a*b*aa) for b in bs] for a in bs])
        block=sp.Matrix([[1,c/sp.sqrt(3)],[c/sp.sqrt(3),sp.Rational(1,3)]])
        self.assertEqual((h[:2,:2]-block).applyfunc(sp.simplify),sp.zeros(2))
        self.assertEqual((h[2:,2:]-sp.diag(1,(1+c)/2,(1-c)/2)).applyfunc(sp.simplify),sp.zeros(3))
    def test_12_balanced_moments(self):
        ns=icosahedron();self.close(ns.T@ns,2*np.eye(3))
        for i,j,k,l in itertools.product(range(3),repeat=4):
            expect=.4*(int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k))
            self.close(np.sum(ns[:,i]*ns[:,j]*ns[:,k]*ns[:,l]),expect)
        record('fourth_moment_entries',count=81)
    def test_13_balanced_symbolic_information(self):
        hs=exact_infos();self.assertEqual(sum(hs,sp.zeros(5)).applyfunc(sp.simplify),sp.Rational(6,5)*sp.eye(5))
    def test_14_balanced_inverse(self):
        ns=icosahedron();err=0.
        for _ in range(240):
            q=tensor(self.rng.normal(size=5));ys=np.array([plane_readout(q,n) for n in ns]);est=balanced_inverse(ns,ys)
            err=max(err,float(np.linalg.norm(q-est)));self.close(q,est)
        record('balanced_inverses',count=240,max_error=err)
    def test_15_trace_bound(self):
        for _ in range(160):
            ns=normals(self.rng.normal(size=(6,3)));d=design(ns);h=d.T@d
            self.close(np.trace(h),6);self.assertLessEqual(np.linalg.eigvalsh(h)[0],1.2+1e-12)
        record('alternative_six_designs',count=160)
    def test_16_single_orbit_singular_values(self):
        for _ in range(100):
            n=self.rng.normal(size=3);vals=np.linalg.eigvalsh(design([n]).T@design([n]))
            self.close(vals,[0,0,0,.5,.5])
    def test_17_all_erasure_ranks_and_bounds(self):
        ns=icosahedron();mins={};ranks={};count=0
        for k in range(1,7):
            vals=[];rk=[]
            for ix in itertools.combinations(range(6),k):
                d=design(ns[list(ix)]);v=np.linalg.eigvalsh(d.T@d);vals.append(v[0]);rk.append(np.linalg.matrix_rank(d));count+=1
            mins[k]=float(min(vals));ranks[k]=sorted(set(rk))
        self.close([mins[k] for k in [3,4,5,6]],[.6-1/np.sqrt(5),.4,.7,1.2])
        self.assertEqual(ranks,{1:[2],2:[4],3:[5],4:[5],5:[5],6:[5]})
        record('orbit_erasure_subsets',count=count,minimum_eigenvalues=mins,ranks=ranks)
    def test_18_three_orbit_exact_characteristics(self):
        hs=exact_infos();z=sp.Symbol('z')
        for ids,s in [([0,1,2],-1),([0,2,4],1)]:
            h=sum((hs[i] for i in ids),sp.zeros(5));actual=h.charpoly(z).as_expr()
            target=(z-sp.Rational(3,5)-s*sp.sqrt(5)/5)*(z*z+(-sp.Rational(6,5)+s*sp.sqrt(5)/10)*z+sp.Rational(3,10)-s*3*sp.sqrt(5)/50)**2
            self.assertEqual(sp.simplify(sp.expand(actual-target)),0)
        record('exact_triple_classes',classes=2)
    def test_19_two_erasure_eigenvalues(self):
        ns=icosahedron();expect=np.sort([.4,1.,1.2,.7-1/(2*np.sqrt(5)),.7+1/(2*np.sqrt(5))])
        for ids in itertools.combinations(range(6),4):
            d=design(ns[list(ids)]);self.close(np.linalg.eigvalsh(d.T@d),expect)
    def test_20_subspace_overlap(self):
        for c in np.linspace(-1,1,101):
            n=np.array([0,0,1.]);m=np.array([np.sqrt(max(0,1-c*c)),0,c]);ts=tangent_basis(n);us=tangent_basis(m)
            a=np.array([coefficients((np.outer(n,t)+np.outer(t,n))/np.sqrt(2)) for t in ts.T]);b=np.array([coefficients((np.outer(m,t)+np.outer(t,m))/np.sqrt(2)) for t in us.T])
            self.close(np.sort(np.linalg.svd(a@b.T,compute_uv=False)),np.sort([abs(c),abs(2*c*c-1)]))
    def test_21_reconstruction_after_erasure(self):
        ns=icosahedron();err=0.;count=0
        for k in range(3,7):
            for ids in itertools.combinations(range(6),k):
                d=design(ns[list(ids)]);q=self.rng.normal(size=5);ans=fit(d,d@q)
                err=max(err,float(np.linalg.norm(ans.coefficients-q)));self.close(ans.coefficients,q);count+=1
        record('erasure_reconstructions',count=count,max_error=err)
    def test_22_normal_and_gain_error_bound(self):
        ratios=[]
        for _ in range(200):
            ns=icosahedron();ms=normals(ns+.015*self.rng.normal(size=(6,3)));gs=.02*self.rng.normal(size=6)
            d=design(ns,tangent=False);true=np.vstack([(1+g)*design([n],tangent=False) for n,g in zip(ms,gs)])
            bound=normal_design_bound(np.linalg.norm(ns-ms,axis=1),gs);err=np.linalg.norm(true-d,2)
            self.assertLessEqual(err,bound+1e-12);ratios.append(float(err/bound))
        record('calibration_bounds',count=200,max_ratio=max(ratios))
    def test_23_pseudoinverse_error_bound(self):
        d=design(icosahedron());smin=np.linalg.svd(d,compute_uv=False)[-1]
        for _ in range(100):
            x=self.rng.normal(size=5);e=.01*self.rng.normal(size=d.shape);noise=.01*self.rng.normal(size=d.shape[0]);y=(d+e)@x+noise
            q=fit(d,y).coefficients;bound=(np.linalg.norm(noise)+np.linalg.norm(e,2)*np.linalg.norm(x))/smin
            self.assertLessEqual(np.linalg.norm(q-x),bound+1e-12)
    def test_24_weighted_noise(self):
        d=design(icosahedron());a=self.rng.normal(size=(12,12));cov=a@a.T+np.eye(12);q=self.rng.normal(size=5)
        out=fit(d,d@q,cov);expected=np.linalg.inv(d.T@np.linalg.solve(cov,d));self.close(out.coefficients,q);self.close(out.covariance,expected)
    def test_25_nuisance_profile(self):
        d=design(icosahedron());b=self.rng.normal(size=(12,2));q=self.rng.normal(size=5);theta=self.rng.normal(size=2);cov=np.diag(np.linspace(.5,2,12))
        out=fit(d,d@q+b@theta,cov,b);self.close(out.coefficients,q);self.assertEqual(out.residual_dof,5)
        allmat=np.column_stack([d,b]);allcov=np.linalg.inv(allmat.T@np.linalg.solve(cov,allmat));self.close(out.covariance,allcov[:5,:5])
    def test_26_nuisance_degeneracy_rejected(self):
        d=design(icosahedron())
        with self.assertRaises(ValueError):fit(d,np.zeros(12),nuisance=d[:,:1])
    def test_27_residual_blind_and_visible_errors(self):
        d=design(icosahedron());q=self.rng.normal(size=5);b=.1*self.rng.normal(size=5)
        inside=fit(d,d@(q+b));self.close(inside.residual,0);self.close(inside.coefficients,q+b)
        u,_,_=np.linalg.svd(d,full_matrices=True);v=u[:,5]
        outside=fit(d,d@q+.2*v);self.close(np.linalg.norm(outside.residual),.2);self.close(outside.coefficients,q)
    def test_28_gaussian_covariance_and_residual(self):
        d=design(icosahedron());n=16000;noise=self.rng.normal(size=(12,n));inv=np.linalg.pinv(d);est=inv@noise;res=noise-d@est
        got=np.cov(est,bias=True);target=5/6*np.eye(5);relative=float(np.linalg.norm(got-target)/np.linalg.norm(target));self.assertLess(relative,.06)
        rss=np.sum(res*res,axis=0);self.assertLess(abs(np.mean(rss)-7),.13);self.assertLess(abs(np.var(rss)-14),.8)
        record('gaussian_batches',count=n,covariance_relative_error=relative,residual_mean=float(rss.mean()),residual_variance=float(rss.var()))
    def test_29_reversal_separation(self):
        ns=icosahedron();err=0.
        for _ in range(120):
            q=tensor(self.rng.normal(size=5));omega=self.rng.normal(size=3);sc=self.rng.uniform(.5,3,6)
            plus,minus=reversal_data(q,ns,omega,sc);odd=(plus-minus)/2;even=(plus+minus)/2
            qq=balanced_inverse(ns,odd);ww=recover_common_rotation(ns,even,sc)
            self.close(qq,q);self.close(ww,omega);err=max(err,float(np.linalg.norm(qq-q)))
        record('reversed_pairs',cases=120,max_Q_error=err)
    def test_30_reversal_raw_rate_signs(self):
        q=tensor([.2,-.1,.3,.05,.2]);n=unit([1,2,3]);omega=np.array([.1,-.02,.03]);mu=2.;a=4.;e=.3
        h=np.sqrt(mu*a*(1-e*e));C=3/(4*a**3*(1-e*e)**1.5);scale=h/(2*C)
        v1=secular_rates(q,n,mu,a,e)[0]+np.cross(omega,n)
        v2=secular_rates(q,-n,mu,a,e)[0]+np.cross(omega,-n)
        plus,minus=reversal_data(q,[n],omega,[scale]);self.close(scale*np.cross(n,v1),plus[0]);self.close(scale*np.cross(-n,v2),minus[0])
    def test_31_pair_covariance(self):
        ns=icosahedron();d=design(ns);dr=np.vstack([tangent_basis(n).T for n in ns]);k=2.
        # Independent equal-variance pair means have odd/even covariance I/2.
        self.close(.5*np.linalg.inv(d.T@d),5/12*np.eye(5))
        self.close(.5*np.linalg.inv(k*k*dr.T@dr),1/(8*k*k)*np.eye(3))
    def test_32_mismatched_reversal_is_not_cancelled(self):
        ns=icosahedron();q=tensor([.1,.2,.3,.4,.5]);omega=np.array([.2,-.1,.3]);sc=np.ones(6)
        plus,minus=reversal_data(q,ns,omega,sc)
        minus=minus+np.array([.1*(omega-n*(n@omega)) for n in ns]);odd=(plus-minus)/2
        self.assertGreater(np.linalg.norm(balanced_inverse(ns,odd)-q),1e-4)
    def test_33_rotation_covariance(self):
        for _ in range(80):
            z=self.rng.normal(size=(3,3));r=np.linalg.qr(z)[0];ns=icosahedron();q=tensor(self.rng.normal(size=5))
            for n in ns:self.close(plane_readout(r@q@r.T,r@n),r@plane_readout(q,n))
            self.close(np.linalg.eigvalsh(design(ns).T@design(ns)),np.linalg.eigvalsh(design(ns@r.T).T@design(ns@r.T)))
        record('coordinate_rotations',cases=80)
    def test_34_input_guards_and_circular_limit(self):
        for v in [[0,0,0],[1,2],[np.nan,1,0]]:
            with self.assertRaises(ValueError):unit(v)
        with self.assertRaises(ValueError):coefficients(np.eye(3))
        with self.assertRaises(ValueError):fit(design(np.eye(3)),np.zeros(6))
        with self.assertRaises(ValueError):fit(design(icosahedron()),np.zeros(12),-np.eye(12))
        self.assertIsNone(secular_rates(tensor([1,0,0,0,0]),[0,0,1],1.,2.,0.)[1])
        with self.assertRaises(ValueError):balanced_inverse(np.eye(3),np.zeros((3,3)))
        with self.assertRaises(ValueError):full_pair_spectrum(1.1)

if __name__=='__main__':unittest.main(verbosity=2)
