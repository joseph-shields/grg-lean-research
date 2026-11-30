"""Dedicated mathematical checks. All checks survive Python optimization."""
from __future__ import annotations
from fractions import Fraction as F
import unittest
import numpy as np
from numpy.testing import assert_allclose
from scipy.integrate import quad
from scipy.optimize import linprog
import sympy as sp
import filtering as M

SCOPES={};METRICS={}
class FilteringTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.rng=np.random.default_rng(41102026)
    def test_01_root_geometry(self):
        roots,rel,L,P,n,d,C=M.geometry()
        self.assertEqual(roots.shape,(240,8));self.assertEqual(len(set(map(tuple,roots))),240)
        self.assertEqual(n,(1,56,126,56,1));self.assertEqual(d,(1,8,35,112,84))
        self.assertTrue(np.all(np.diag(rel)==2));self.assertTrue(np.all(L.sum(1)==0))
        for s,v in zip(M.RELATIONS,n):self.assertTrue(np.all(np.sum(rel==s,axis=1)==v))
        SCOPES['integer_roots']=240;SCOPES['ordered_root_pairs']=57600
    def test_02_exact_projectors(self):
        _,_,L,P,_,d,_=M.geometry();I=np.eye(240,dtype=np.int64)
        for j,(p,l) in enumerate(zip(P,M.LEVELS)):
            self.assertTrue(np.array_equal(L@p,l*p));self.assertEqual(int(np.trace(p)),240*d[j])
            for k,q in enumerate(P):self.assertTrue(np.array_equal(p@q,240*p if j==k else np.zeros_like(p)))
        self.assertTrue(np.array_equal(sum(P),240*I));SCOPES['projector_products']=25
    def test_03_table_derived_not_assumed(self):
        _,rel,_,P,_,_,C=M.geometry()
        want=((1,1,1,1,1),(8,4,0,-4,-8),(35,5,-5,5,35),(112,-4,0,4,-112),(84,-6,4,-6,84))
        self.assertEqual(C,want)
        for row,p in zip(C,P):
            for s,c in zip(M.RELATIONS,row):self.assertTrue(np.all(p[rel==s]==c))
    def test_04_exact_class_inverse(self):
        n,d,C=M.geometry()[4:];C=sp.Matrix(C);w=sp.diag(*[sp.Rational(x,240) for x in n]);D=sp.diag(*d)
        self.assertEqual(C*w*C.T,D);self.assertEqual(D.inv()*C*w*C.T,sp.eye(5))
        self.assertEqual(C.det(),2304000)
        self.assertEqual(C.det()**2,D.det()/w.det())
    def test_05_balanced_positive_marginals(self):
        _,_,_,Ps,_,ds,_=M.geometry()
        for j,l in enumerate(M.LEVELS[1:],1):
            for sign in (-1,1):
                numerator=ds[j]+sign*Ps[j]
                self.assertTrue(np.all(numerator>=0));self.assertTrue(np.all(numerator.sum(1)==240*ds[j]))
            pp,pm,D=M.balanced_pair(l)
            for p in (pp,pm):self.assertEqual(sum(p),1);self.assertTrue(min(p)>=0)
        SCOPES['balanced_probability_entries']=8*240**2
    def test_06_balanced_exact_isolation(self):
        C=M.geometry()[6]
        for j,l in enumerate(M.LEVELS[1:],1):
            for sign,p in zip((1,-1),M.balanced_pair(l)[:2]):
                self.assertEqual(tuple(sum(v*c for v,c in zip(p,row)) for row in C),
                                 tuple(F(1) if k==0 else F(sign) if k==j else F(0) for k in range(5)))
    def test_07_nonuniform_projector_bound(self):
        for n in range(3,12):
            for _ in range(10):
                v=self.rng.normal(size=n);v-=v.mean();v/=np.linalg.norm(v);P=np.outer(v,v)
                eps=1/(n*max(np.diag(P)))
                for sign in (-1,1):
                    prob=np.ones((n,n))/n**2+sign*eps*P/n
                    self.assertGreaterEqual(prob.min(),-2e-16)
                    assert_allclose(prob.sum(1),np.ones(n)/n,atol=3e-16)
                    self.assertAlmostEqual(float(np.sum(prob*n*P)),sign*eps,places=12)
        SCOPES['nonconstant_diagonal_projector_cases']=90
    def test_08_optimal_pairs_exact(self):
        C=M.geometry()[6];expected=(F(240,29),F(40,3),F(80),F(30))
        for j,(l,Dwant) in enumerate(zip(M.LEVELS[1:],expected),1):
            pp,pm,D=M.optimal_pair(l)
            self.assertEqual(D,Dwant);self.assertEqual(sum(pp),1);self.assertEqual(sum(pm),1)
            self.assertTrue(min(pp)>=0 and min(pm)>=0)
            self.assertTrue(all(x*y==0 for x,y in zip(pp,pm)))
            self.assertEqual(tuple(sum((x-y)*c for x,y,c in zip(pp,pm,row)) for row in C),
                             tuple(D if k==j else F(0) for k in range(5)))
        SCOPES['optimal_exact_mode_comparisons']=20
    def test_09_optimal_pair_uniform_marginals(self):
        for l in M.LEVELS[1:]:
            for p in M.optimal_pair(l)[:2]:
                P=M.pair_matrix(p);assert_allclose(P.sum(0),np.ones(240)/240,atol=2e-17)
                assert_allclose(P.sum(1),np.ones(240)/240,atol=2e-17)
                self.assertTrue(np.all(P>=0))
        SCOPES['optimal_probability_entries']=8*240**2
    def test_10_optimality_independent_linear_program(self):
        C=np.array(M.geometry()[6],float)
        for j,l in enumerate(M.LEVELS[1:],1):
            Aeq=np.zeros((7,11));Aeq[:5,:5]=C;Aeq[:5,5:10]=-C;Aeq[j,10]=-1
            Aeq[5,:5]=1;Aeq[6,5:10]=1
            b=np.r_[np.zeros(5),1,1];objective=np.r_[np.zeros(10),-1]
            out=linprog(objective,A_eq=Aeq,b_eq=b,bounds=[(0,None)]*11,method='highs')
            self.assertTrue(out.success);self.assertAlmostEqual(-out.fun,float(M.optimal_pair(l)[2]),places=9)
        SCOPES['independent_linear_programs']=4
    def test_11_contrast_bound_boundary(self):
        for l in M.LEVELS[1:]:
            a=M.coefficients(l);D=M.optimal_pair(l)[2]
            self.assertEqual(D*sum(abs(x) for x in a),2)
            self.assertGreater((D+F(1,1000))*sum(abs(x) for x in a),2)
    def test_12_general_response_tables(self):
        count=0
        for n in (2,3,4,5,6):
            for _ in range(15):
                while True:
                    C=sp.Matrix([[1]*n]+self.rng.integers(-5,6,(n-1,n)).tolist())
                    if C.det():break
                inv=C.T.inv()
                for j in range(1,n):
                    a=list(inv[j,:]);pos=sum(max(x,0) for x in a);self.assertEqual(sum(a),0)
                    pp=sp.Matrix([max(x,0)/pos for x in a]);pm=sp.Matrix([max(-x,0)/pos for x in a])
                    target=sp.zeros(n,1);target[j]=1/pos
                    self.assertEqual(C*(pp-pm),target);count+=1
        SCOPES['general_invertible_table_targets']=count
    def test_13_individually_pure_intervals(self):
        n,d,C=M.geometry()[4:]
        for j,(l,hi) in enumerate(zip(M.LEVELS[1:],(1,7,1,14)),1):
            lo,upper=M.pure_mode_interval(l);self.assertEqual((lo,upper),(-1,hi))
            for amp in (lo,upper):
                p=[F(ns,240)*(1+amp*F(c,d[j])) for ns,c in zip(n,C[j])]
                self.assertGreaterEqual(min(p),0);self.assertEqual(sum(p),1)
            for amp in (lo-F(1,1000),upper+F(1,1000)):
                self.assertLess(min(F(ns,240)*(1+amp*F(c,d[j])) for ns,c in zip(n,C[j])),0)
    def test_14_level58_explicit_example(self):
        pp,pm,D=M.optimal_pair(58);C=M.geometry()[6]
        self.assertEqual(pp,(F(1,3),0,0,F(2,3),0));self.assertEqual(pm,(0,F(2,3),0,0,F(1,3)))
        self.assertEqual([sum(x*c for x,c in zip(pp,row)) for row in C],[1,0,15,40,24])
        self.assertEqual([sum(x*c for x,c in zip(pm,row)) for row in C],[1,0,15,-40,24])
    def test_15_five_class_numeric_recovery(self):
        C=np.array(M.geometry()[6],float);B=M.inverse_transform();maxerr=0.
        for _ in range(200):
            Fvec=self.rng.normal(size=5);got=B@(C.T@Fvec)
            maxerr=max(maxerr,float(np.max(abs(got-Fvec))));assert_allclose(got,Fvec,atol=2e-14)
        SCOPES['general_response_reconstructions']=200;METRICS['maximum_five_class_error']=maxerr
    def test_16_orthogonal_coordinates(self):
        O=M.orthogonal_transform();assert_allclose(O@O.T,np.eye(5),atol=5e-16)
        self.assertAlmostEqual(np.linalg.cond(O),1,places=13)
    def test_17_finite_pinning_exact(self):
        n=M.geometry()[4]
        for a in (F(1,100),F(1,10),F(1),F(10),F(100)):
            Q=M.pinning(a);self.assertEqual(sum(v*ns for v,ns in zip(Q['probabilities_per_vertex'],n)),1)
            self.assertTrue(min(Q['probabilities_per_vertex'])>0)
            h=Q['attenuation'];self.assertEqual(h[0],1);self.assertTrue(all(0<v<1 for v in h[1:]))
        SCOPES['rational_pin_depths']=5
    def test_18_pinning_direct_inverse(self):
        L=M.geometry()[2].astype(float);C=M.geometry()[3];maxerr=0
        for a in (1,10,100):
            G=np.linalg.inv(L+a*np.eye(240));Q=G*G/np.diag(G@G)[0]
            assert_allclose(Q,M.profile_matrix(a),atol=1e-13)
            for j,h in enumerate(M.pinning(a)['attenuation']):
                maxerr=max(maxerr,float(np.max(abs(Q@C[j]-float(h)*C[j]))))
            self.assertGreater(np.linalg.eigvalsh(Q).min(),0)
        self.assertLess(maxerr,2e-10);METRICS['max_pinning_projector_error']=maxerr
    def test_19_pinning_source_eigenstate(self):
        L=M.geometry()[2].astype(float)
        for a in (.1,1.,10.,100.):
            v=np.linalg.solve(L+a*np.eye(240),np.eye(240)[:,0]);v/=np.linalg.norm(v)
            H=L.copy();H[0,0]-=float(M.pinning(F(str(a)))['defect_strength'])
            assert_allclose(H@v,-a*v,atol=4e-12)
    def test_20_finite_source_full_pair_sum(self):
        P=M.geometry()[3];mu=1.3;eta=.05;R=.4
        f=M.responses(R,mu,eta);K=P[0]/240+sum(f[j]*P[j+1]/240 for j in range(4))
        full=240*M.profile_matrix(1)@K@M.profile_matrix(10)
        expected=M.responses(R,mu,eta,a=1,b=10)
        for j,l in enumerate(M.LEVELS[1:]):
            pp,pm,D=M.optimal_pair(l)
            got=np.sum((M.pair_matrix(pp)-M.pair_matrix(pm))*full)/float(D)
            self.assertAlmostEqual(got,expected[j],places=12)
    def test_21_spherical_source_angular_identity(self):
        for k in (.2,1.,4.):
            for r in (.02,.1,.4):
                R=1.;actual=quad(lambda u:np.exp(-k*np.sqrt(R*R+r*r-2*R*r*u))/np.sqrt(R*R+r*r-2*R*r*u),-1,1,epsabs=1e-13)[0]/2
                expected=np.exp(-k*R)/R*np.sinh(k*r)/(k*r)
                self.assertAlmostEqual(actual,expected,places=12)
    def test_22_uniform_ball_factor(self):
        for x in (0.,1e-7,1e-3,.09,.1,.3,2.,10.):
            integral=quad(lambda s:3*s*s*(np.sinh(x*s)/(x*s) if x*s else 1.),0,1,epsabs=1e-13)[0]
            assert_allclose(M.ball_factor(x),integral,rtol=2e-11,atol=2e-13)
    def test_23_two_distance_inversion(self):
        maxerr=0;cases=0
        for mu in (.3,1.,3.):
            for eta in (0.,.01,.05,.2):
                for a,b in ((None,None),(1,10),(10,100)):
                    kw=dict(mu=mu,eta=eta,a=a,b=b,radius_a=.03/mu,radius_b=.05/mu)
                    R1=.2/mu;R2=.6/mu;k=M.rates(mu,eta)
                    for j,l in enumerate(M.LEVELS[1:]):
                        d1=M.paired_signal(l,R1,**kw);d2=M.paired_signal(l,R2,**kw)
                        got=M.rate_from_pair(R1,R2,d1,d2);maxerr=max(maxerr,abs(got/k[j]-1));cases+=1
        self.assertLess(maxerr,2e-11);SCOPES['two_distance_mode_cases']=cases;METRICS['maximum_relative_rate_error']=maxerr
    def test_24_relative_error_bound_and_endpoints(self):
        for _ in range(300):
            k=self.rng.uniform(.1,5);A=self.rng.uniform(.1,3);R1=.2;R2=.7
            e1,e2=self.rng.uniform(0,.2,2);bound=M.rate_error_bound(R1,R2,e1,e2)
            for v1,v2 in ((e1,-e2),(-e1,e2)):
                got=M.rate_from_pair(R1,R2,A*np.exp(-k*R1)*(1+v1),A*np.exp(-k*R2)*(1+v2))
                self.assertLessEqual(abs(got-k),bound+3e-14)
        SCOPES['endpoint_rate_uncertainty_cases']=600
    def test_25_preparation_leakage_bound(self):
        C=np.array(M.geometry()[6],float);maxratio=0
        for _ in range(200):
            l=int(self.rng.choice(M.LEVELS[1:]));j=M.mode_index(l);pp,pm,D=M.optimal_pair(l)
            pp=np.array(pp,float);pm=np.array(pm,float);e=.03
            qp=(1-e)*pp+e*self.rng.dirichlet(np.ones(5));qm=(1-e)*pm+e*self.rng.dirichlet(np.ones(5))
            Fv=np.r_[1,self.rng.uniform(0,.3,4)];Y=C.T@Fv
            err=abs((qp-qm)@Y/float(D)-Fv[j])
            tv=(np.sum(abs(qp-pp))+np.sum(abs(qm-pm)))/2
            bound=tv*np.ptp(Y)/float(D)
            self.assertLessEqual(err,bound+2e-15);maxratio=max(maxratio,err/bound)
        SCOPES['leakage_bounds']=200;METRICS['largest_error_to_leakage_bound_ratio']=maxratio
    def test_26_source_drift_control(self):
        R1,R2=.2,.6;k=M.rates(1,.05)[0]
        f1=M.responses(R1,a=10,b=10,radius_a=.05,radius_b=.05)[0]
        f2=M.responses(R2,a=5,b=10,radius_a=.05,radius_b=.05)[0]
        got=M.rate_from_pair(R1,R2,f1,f2);self.assertGreater(abs(got-k),.01)
        METRICS['drifted_pinning_apparent_rate']=got
    def test_27_population_covariance(self):
        B=M.inverse_transform();n,d,C=M.geometry()[4:];w=np.array(n)/240
        cov=B@np.diag(1/w)@B.T
        assert_allclose(cov,np.diag(1/np.array(d)),atol=5e-16)
    def test_28_optimal_allocation_exact_inequality(self):
        for l in M.LEVELS[1:]:
            a=np.array(M.coefficients(l),float)
            for _ in range(75):
                sigma=self.rng.uniform(.3,2,5);allocation,bound=M.optimal_allocation(l,sigma)
                active=allocation>0
                actual=np.sum(a[active]**2*sigma[active]**2/allocation[active]);self.assertAlmostEqual(actual,bound,places=12)
                random=self.rng.dirichlet(np.ones(5));self.assertGreaterEqual(np.sum(a*a*sigma*sigma/random),bound-1e-13)
            alloc,bound=M.optimal_allocation(l,np.ones(5))
            self.assertAlmostEqual(bound,4/float(M.optimal_pair(l)[2])**2,places=14)
        SCOPES['heteroscedastic_allocation_cases']=300
    def test_29_monte_carlo_covariance(self):
        B=M.inverse_transform();w=np.array(M.geometry()[4])/240;shots=2400;sigma=.2;batches=30000
        Y=M.class_means(.3,a=10,b=10,radius_a=.05,radius_b=.05)
        observations=Y+self.rng.normal(size=(batches,5))*sigma/np.sqrt(shots*w)
        outputs=observations@B.T; empirical=np.cov(outputs,rowvar=False);target=np.diag(sigma*sigma/(shots*np.array(M.geometry()[5])))
        self.assertLess(np.max(abs(np.diag(empirical)/np.diag(target)-1)),.035)
        SCOPES['synthetic_gaussian_batches']=batches
    def test_30_range_law_and_mutation(self):
        A=sp.Matrix([[7,-36,29,0],[0,4,-29,25]]);l=sp.Matrix(M.LEVELS[1:])
        self.assertEqual(A*sp.ones(4,1),sp.zeros(2,1));self.assertEqual(A*sp.Matrix([1/sp.Rational(x) for x in l]),sp.zeros(2,1))
        self.assertEqual(A*l,sp.Matrix([150,10]))
        for mu in (.5,1,2):
            for eta in (0,.03,.2):
                k=M.rates(mu,eta);assert_allclose(M.range_residuals(k),0,atol=2e-14)
                assert_allclose(M.source_parameters(k[0],k[1]),[mu,eta],atol=1e-13)
                assert_allclose(M.range_residuals(M.rates(mu,eta,.001)),[.15/mu**2,.01/mu**2],atol=2e-14)
    def test_31_force_and_nonlinear_phase_control(self):
        R=.4;k=M.rates(1,.05);Fv=M.responses(R,a=10,b=10);C=np.array(M.geometry()[6],float);B=M.inverse_transform()
        Y=1+C[1:].T@(Fv*(1+k*R));assert_allclose((B@Y)[1:],Fv*(1+k*R),atol=1e-14)
        phase=-(M.class_means(.2,a=10,b=10)/.2-M.class_means(.6,a=10,b=10)/.6)
        wrong=B@((1+np.cos(phase))/2);right=(1+np.cos(B@phase))/2
        self.assertGreater(np.max(abs(wrong-right)),.1)
    def test_32_unavailable_controls_and_validation(self):
        C=np.array(M.geometry()[6],float)
        # Removing class s=0 leaves a nontrivial invisible five-mode direction.
        reduced=sp.Matrix(C[:,[0,1,3,4]].T.tolist());self.assertEqual(reduced.rank(),4)
        self.assertEqual(len(reduced.nullspace()),1)
        for call in [lambda:M.optimal_pair(0),lambda:M.pinning(0),lambda:M.rates(0,.05),
                     lambda:M.rates(1,-1),lambda:M.responses(.1,radius_a=.1),
                     lambda:M.pair_matrix([1,1,0,0,0]),lambda:M.rate_from_pair(1,2,-1,1),
                     lambda:M.rate_error_bound(1,2,1,0),lambda:M.optimal_allocation(28,[1,0,1,1,1]),
                     lambda:M.paired_variance(28,.2,design='unsupported')]:
            self.assertRaises(ValueError,call)

if __name__=='__main__':unittest.main(verbosity=2)
