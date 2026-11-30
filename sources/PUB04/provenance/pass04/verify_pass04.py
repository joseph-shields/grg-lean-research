#!/usr/bin/env python3
"""Independent Pass04 checks. unittest assertions also execute under python -O."""
from __future__ import annotations
import unittest,math,json,time,sys,platform,hashlib,datetime,argparse
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from numpy.testing import assert_allclose
from scipy.integrate import quad
from scipy.optimize import brentq
import sympy as sp
import field_filters as M

ROOT=Path(__file__).resolve().parents[1]
SCOPES={}; RESULTS={}
class Pass04Tests(unittest.TestCase):
    def test_01_graph_from_integer_roots(self):
        roots,rel,L,C=M.geometry()
        self.assertEqual(roots.shape,(240,8));self.assertTrue(np.all(np.diag(rel)==2))
        self.assertEqual(int(np.sum(rel==1)//2),6720)
        self.assertTrue(np.all(L.sum(1)==0))
        for s,n in zip(M.RELATIONS,M.COUNTS):self.assertTrue(np.all(np.sum(rel==s,axis=1)==n))
        SCOPES['roots']=240;SCOPES['ordered_pairs']=57600
    def test_02_exact_projector_algebra(self):
        _,_,L,cs=M.geometry();I=np.eye(240,dtype=np.int64)
        for j,lam in enumerate(M.LEVELS):
            num=I.copy();den=1
            for k in M.LEVELS:
                if k!=lam:num=num@(L-k*I);den*=int(lam-k)
            self.assertTrue(np.array_equal(240*num,den*cs[j]))
            self.assertEqual(int(np.trace(cs[j])),240*M.DIMS[j])
            for m in range(5):self.assertTrue(np.array_equal(cs[j]@cs[m],240*cs[j] if m==j else np.zeros_like(I)))
        self.assertTrue(np.array_equal(sum(cs),240*I))
        SCOPES['exact_projector_products']=25
    def test_03_positive_pair_preparations(self):
        _,_,_,cs=M.geometry()
        for j,lam in enumerate(M.LEVELS[1:],1):
            for sign in (-1,1):
                nums=M.DIMS[j]+sign*cs[j]
                self.assertTrue(np.all(nums>=0))
                self.assertTrue(np.all(nums.sum(1)==240*M.DIMS[j]))
                self.assertTrue(np.all(nums.sum(0)==240*M.DIMS[j]))
                p=M.class_probabilities(lam,sign)
                self.assertEqual(sum(p),1);self.assertTrue(all(x>=0 for x in p))
        SCOPES['exact_nonnegative_pair_entries']=8*240**2
    def test_04_exact_single_mode_isolation(self):
        for lam in M.LEVELS[1:]:
            j=M.LEVELS.index(lam)
            for sign in (-1,1):
                p=M.class_probabilities(lam,sign)
                for m,row in enumerate(M.C_CELLS):
                    value=sum((x*c for x,c in zip(p,row)),F(0))
                    self.assertEqual(value,1 if m==0 else sign if m==j else 0)
        SCOPES['exact_filter_mode_checks']=40
    def test_05_maximum_symmetric_contrast(self):
        # Same-root entry forces |epsilon|<=1/d for both signs.
        for j,lam in enumerate(M.LEVELS[1:],1):
            d=M.DIMS[j]; eps=F(1,d)+F(1,10000)
            self.assertLess(1-eps*M.C_CELLS[j][0],0)
    def test_06_exact_finite_pinning(self):
        records=[]
        for a in (F(1,100),F(1,10),F(1),F(10),F(100)):
            o=M.exact_pinning(a);q=o['probabilities_per_vertex'];h=o['mode_attenuation']
            self.assertEqual(sum(n*v for n,v in zip(M.COUNTS,q)),1)
            self.assertTrue(all(v>0 for v in q));self.assertEqual(h[0],1)
            self.assertTrue(all(0<v<1 for v in h[1:]))
            records.append({'a':str(a),'defect_over_hopping':float(o['defect_over_hopping']),
                 'p_selected':float(q[0]),'h':[float(v) for v in h[1:]],
                 'residues':[float(v) for v in o['same_source_residues'][1:]]})
        RESULTS['pinning']=records;SCOPES['rational_pinning_preparations']=5
    def test_07_pinning_map_direct_matrix(self):
        _,rel,L,cs=M.geometry()
        for a in (F(1),F(10),F(100)):
            af=float(a);G=np.linalg.inv(L.astype(float)+af*np.eye(240))
            denom=float(np.diag(G@G)[0]);Q=G*G/denom
            explicit=M.profile_matrix(a);assert_allclose(Q,explicit,rtol=2e-12,atol=2e-14)
            h=M.exact_pinning(a)['mode_attenuation']
            self.assertGreater(float(np.linalg.eigvalsh(Q).min()),0.)
            for l,C in enumerate(cs):assert_allclose(Q@C,float(h[l])*C,rtol=2e-11,atol=2e-12)
    def test_08_pinning_eigenvector(self):
        _,_,L,cs=M.geometry()
        for a in (F(1,10),F(1),F(10),F(100)):
            o=M.exact_pinning(a);v=np.linalg.solve(L+float(a)*np.eye(240),np.eye(240)[:,0]);v/=np.linalg.norm(v)
            H=L.astype(float).copy();H[0,0]-=float(o['defect_over_hopping'])
            assert_allclose(H@v,-float(a)*v,rtol=1e-9,atol=5e-12)
            p=v*v
            for j in range(1,5):assert_allclose(p@cs[j]@p,float(o['same_source_residues'][j]),rtol=2e-9,atol=1e-12)
    def test_09_hidden_modes_remain_under_finite_pinning(self):
        _,_,_,cs=M.geometry();R=.4;mu=1.3;eta=.05
        k=M.rates(mu,eta); f=np.exp(-k*R)/(1+eta*np.array(M.LEVELS[1:]))
        K=cs[0]/240+sum(f[j]*cs[j+1]/240 for j in range(4))
        Q1=M.profile_matrix(F(1));Q2=M.profile_matrix(F(10));X=240*Q1@K@Q2
        expected=M.response_modes(R,mu,eta,F(1),F(10))
        for j,lam in enumerate(M.LEVELS[1:]):
            plus=np.sum(M.pair_distribution(lam,1)*X);minus=np.sum(M.pair_distribution(lam,-1)*X)
            assert_allclose((plus-minus)/2,expected[j],rtol=1e-10,atol=2e-14)
    def test_10_exterior_spherical_convolution(self):
        for k in (.5,2.,4.):
            for r in (.03,.1):
                R=.8
                angular=quad(lambda u:np.exp(-k*np.sqrt(R*R+r*r-2*R*r*u))/np.sqrt(R*R+r*r-2*R*r*u),-1,1,epsabs=1e-13)[0]/2
                expected=np.exp(-k*R)/R*np.sinh(k*r)/(k*r)
                assert_allclose(angular,expected,rtol=1e-12,atol=1e-14)
                radial=quad(lambda x:3*x*x/r**3*np.sinh(k*x)/(k*x) if x else 0.,0,r,epsabs=1e-13)[0]
                assert_allclose(radial,M.ball_factor(np.array(k*r)),rtol=1e-11)
    def test_11_two_distance_recovery(self):
        maxerr=0;cases=0
        for mu in (.3,1.,3.):
            for eta in (0.,.01,.05,.2):
                for a,b in ((None,None),(F(1),F(10)),(F(10),F(100))):
                    R1=.2/mu;R2=.6/mu;r1=.03/mu;r2=.05/mu
                    # Use finite sums over class probabilities, not direct single exponentials.
                    k=M.rates(mu,eta);got=[]
                    for j,lam in enumerate(M.LEVELS[1:]):
                        kwargs=dict(mu=mu,eta=eta,a=a,b=b,radius_a=r1,radius_b=r2)
                        d1=M.paired_moments(lam,R1,**kwargs)['half_difference'];d2=M.paired_moments(lam,R2,**kwargs)['half_difference']
                        khat=M.rate_from_two_readings(R1,R2,d1,d2);got.append(khat)
                        maxerr=max(maxerr,abs(khat/k[j]-1));cases+=1
                    assert_allclose(got,k,rtol=5e-11,atol=2e-12)
                    p=M.reconstruct_parameters(got[0],got[1]);assert_allclose([p['mu'],p['eta']],[mu,eta],rtol=1e-9,atol=2e-10)
        RESULTS['max_relative_two_distance_rate_error']=maxerr;SCOPES['two_distance_mode_cases']=cases
    def test_12_exact_range_constraints(self):
        lam=list(map(sp.Rational,M.LEVELS[1:]));A=sp.Matrix([[7,-36,29,0],[0,4,-29,25]])
        self.assertEqual(A*sp.ones(4,1),sp.zeros(2,1));self.assertEqual(A*sp.Matrix([1/x for x in lam]),sp.zeros(2,1))
        self.assertEqual(A*sp.Matrix(lam),sp.Matrix([150,10]));self.assertEqual(A.rank(),2)
        self.assertEqual((1/lam[0]-1/lam[1])/(1/lam[1]-1/lam[2]),sp.Rational(29,7))
        self.assertEqual((1/lam[1]-1/lam[2])/(1/lam[2]-1/lam[3]),sp.Rational(25,4))
    def test_13_broader_kinetic_countermodel(self):
        for mu in (.7,1.,3.):
            for zeta in (.0001,.001,.01):
                k=M.rates(mu,.05,zeta);r=M.range_nulls(k)
                assert_allclose(r,np.array([150,10])*zeta/mu**2,rtol=1e-10,atol=2e-13)
                self.assertGreater(np.linalg.norm(r),1e-5)
    def test_14_frozen_source_and_marginal_controls(self):
        # Uniform source profiles erase all screened elastic signals, not the modes.
        _,_,_,cs=M.geometry();uni=np.ones(240)/240
        for C in cs[1:]:self.assertEqual(int(np.sum(C)),0);assert_allclose(uni@C@uni,0,atol=1e-15)
        # Shared vs independent uniformly distributed labels have equal marginals.
        for j in range(1,5):
            self.assertEqual(F(np.trace(cs[j]),240),M.DIMS[j]);self.assertEqual(int(np.sum(cs[j])),0)
    def test_15_preparation_leakage_is_detectable(self):
        R1=.2;R2=.6;kwargs=dict(mu=1.,eta=.05);e=.1
        signals=[M.response_modes(R,**kwargs) for R in (R1,R2)]
        d=[(1-e)*s[0]+e*s[3] for s in signals]
        k=M.rate_from_two_readings(R1,R2,*d)
        self.assertGreater(abs(k-M.rates(1.,.05)[0]),1e-3)
        RESULTS['ten_percent_filter_leakage_rate']=k
    def test_16_sampling_variance(self):
        records=[]
        for lam in M.LEVELS[1:]:
            o=M.paired_moments(lam,.2,mu=1.,eta=.05,a=F(10),b=F(10),radius_a=.05,radius_b=.05)
            self.assertGreater(o['variance_half_difference_times_n'],0)
            n=math.ceil(o['variance_half_difference_times_n']/(.1*o['half_difference'])**2)
            records.append({'level':lam,**o,'n_per_sign_for_10pct_signal_standard_error_only':n})
        RESULTS['finite_label_sampling']=records
    def test_17_stability_thresholds_independent(self):
        alpha=7.2973525643e-3;lam=np.array(M.LEVELS[1:],float);dims=np.array(M.DIMS[1:])
        f=lambda eta:alpha*(1+np.sum(dims/(1+eta*lam)))
        t2=brentq(lambda e:f(e)-4/np.pi,0,.1,xtol=1e-15);t1=brentq(lambda e:f(e)-2/np.pi,0,.1,xtol=1e-15)
        assert_allclose([t2,t1],[.006744149824877621,.031862249902477206],rtol=1e-11)
        self.assertGreater(f(0),16/(3*np.pi));self.assertLess(f(.05),2/np.pi)
        RESULTS['stability']={'alpha_fixed_historical_input':alpha,'two_finite_masses_eta_threshold':t2,'fixed_source_eta_threshold':t1,'eta005_uv_strength':f(.05)}
    def test_18_exact_contact_and_moment_identity(self):
        S=[sum((F(d,lam**j) for d,lam in zip(M.DIMS[1:],M.LEVELS[1:])),F(0)) for j in (1,2,3)]
        K=(S[0]*S[2]-S[1]**2)/S[0]**4
        self.assertEqual(S[0],F(211733,48720));self.assertEqual(K,F(2345590995862800,2009806303237007897521))
        for mu in (F(1),F(3),F(7,5)):
            for eta in (F(0),F(1,20),F(1,3)):
                c0=S[0]/mu**2;c1=(S[1]+eta*S[0])/mu**4;c2=(S[2]+2*eta*S[1]+eta**2*S[0])/mu**6
                self.assertEqual(c0*c2-c1*c1,K*c0**4)
    def test_19_exact_finite_source_confounding(self):
        A,B,D,c0,c1,c2=sp.symbols('A B D c0 c1 c2');q=sp.symbols('q')
        expr=sp.expand((1-A*q+B*q*q-D*q**3)*(1/q+c0-c1*q+c2*q*q)-1/q)
        vals=sp.Matrix([expr.coeff(q,0),-expr.coeff(q,1),expr.coeff(q,2)])
        self.assertEqual(vals,sp.Matrix([c0-A,c1+A*c0-B,c2+A*c1+B*c0-D]))
        self.assertEqual(vals.jacobian([A,B,D]).det(),-1)
    def test_20_input_validation(self):
        for fun,args in [(M.class_probabilities,(0,1)),(M.class_probabilities,(28,0)),(M.exact_pinning,(F(0),)),(M.rates,(-1,.05)),(M.rates,(1,-.1)),(M.rate_from_two_readings,(.2,.1,1,2))]:
            with self.assertRaises(ValueError):fun(*args)
        with self.assertRaises(ValueError):M.response_modes(.05,1,.05,radius_a=.05,radius_b=.05)

    def test_21_relation_ensembles_preserve_marginals(self):
        rel=M.geometry()[1]
        for relation,count in zip(M.RELATIONS,M.COUNTS):
            mask=(rel==relation).astype(np.int64)
            self.assertTrue(np.all(mask.sum(0)==count));self.assertTrue(np.all(mask.sum(1)==count))
        SCOPES['uniform_marginal_relation_classes']=5
    def test_22_exact_class_transform_and_covariance(self):
        C=sp.Matrix(M.C_CELLS);D=sp.diag(*M.DIMS);P=sp.diag(*[sp.Rational(n,M.N) for n in M.COUNTS])
        self.assertEqual(C*P*C.T,D)
        T=D.inv()*C*P
        self.assertEqual(T*C.T,sp.eye(5))
        # Allocate repetitions proportionally to class populations; unit per-trial variance.
        self.assertEqual(T*P.inv()*T.T,D.inv())
        U=M.weighted_orthogonal_transform();assert_allclose(U@U.T,np.eye(5),atol=3e-16)
        RESULTS['weighted_class_transform_condition_number']=float(np.linalg.cond(U))
    def test_23_direct_five_class_recovery(self):
        T=M.class_mode_transform();cases=0
        for a in (None,F(1),F(10)):
            for R in (.2,.4,.8):
                kw=dict(mu=1.,eta=.05,a=a,b=F(10),radius_a=.05,radius_b=.05)
                Y=M.five_class_observable(R,**kw)
                got=T@Y;want=np.r_[1,M.response_modes(R,**kw)]
                assert_allclose(got,want,rtol=1e-12,atol=2e-15);cases+=1
        SCOPES['five_class_transformation_cases']=cases
    def test_24_force_and_phase_use_same_filter(self):
        C=np.asarray(M.C_CELLS[1:],float).T;T=M.class_mode_transform();k=M.rates(1.,.05)
        kw=dict(mu=1.,eta=.05,a=F(10),b=F(10),radius_a=.05,radius_b=.05)
        R=.4; f=M.response_modes(R,**kw);force=1+C@(f*(1+k*R))
        assert_allclose((T@force)[1:],f*(1+k*R),rtol=1e-13)
        R1=.2;R2=.6;f1=M.response_modes(R1,**kw);f2=M.response_modes(R2,**kw)
        phase=-(M.five_class_observable(R1,**kw)/R1-M.five_class_observable(R2,**kw)/R2)
        assert_allclose((T@phase)[1:],-(f1/R1-f2/R2),rtol=1e-13)
        # Applying a linear filter to fringe intensity is not filtering its phase.
        fringe=(1+np.cos(phase))/2
        wrong=(T@fringe)[1:];right=(1+np.cos(-(f1/R1-f2/R2)))/2
        self.assertGreater(float(np.max(np.abs(wrong-right))),.1)

def write_outputs():
    data=ROOT/'data';data.mkdir(exist_ok=True)
    probs=[]
    for lam in M.LEVELS[1:]:
        for sign in (1,-1):
            probs.append({'level':lam,'sign':sign,'classes':list(M.RELATIONS),'probabilities':[str(p) for p in M.class_probabilities(lam,sign)]})
    (data/'exact_pair_preparations.json').write_text(json.dumps(probs,indent=2))
    (data/'five_class_transform.json').write_text(json.dumps({'relations':M.RELATIONS,'levels':M.LEVELS,'population':M.COUNTS,'matrix':M.class_mode_transform().tolist(),'weighted_orthogonal_matrix':M.weighted_orthogonal_transform().tolist()},indent=2))
    rows=[]
    for R in np.linspace(.15,1.4,126):
        modes=M.response_modes(R,1.,.05,F(10),F(10),.05,.05)
        rows.append([R,*modes,float(np.array(M.DIMS[1:])@modes)])
    np.savetxt(data/'isolated_modes.csv',rows,delimiter=',',header='R_model_length,filter28,filter48,filter58,filter60,ordinary_same_label_screened_sum',comments='')
    recovery=[]
    for lam in M.LEVELS[1:]:
        j=M.LEVELS.index(lam)-1;kw=dict(mu=1.,eta=.05,a=F(10),b=F(10),radius_a=.05,radius_b=.05)
        d1=M.paired_moments(lam,.2,**kw)['half_difference'];d2=M.paired_moments(lam,.6,**kw)['half_difference']
        recovery.append({'level':lam,'signal_R02':d1,'signal_R06':d2,'kappa_recovered':M.rate_from_two_readings(.2,.6,d1,d2),'kappa_direct':M.rates(1.,.05)[j]})
    (data/'two_distance_recovery.json').write_text(json.dumps(recovery,indent=2))
    (data/'new_results.json').write_text(json.dumps(RESULTS,indent=2))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',default='execution_normal.json');args=ap.parse_args()
    t=time.perf_counter();suite=unittest.defaultTestLoader.loadTestsFromTestCase(Pass04Tests)
    names=[x.id() for x in suite];result=unittest.TextTestRunner(verbosity=2).run(suite)
    if result.wasSuccessful():write_outputs()
    record={'started_scope':'fresh independent pass04 checks','executed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
       'python':platform.python_version(),'optimization':sys.flags.optimize,'numpy':np.__version__,'scipy':__import__('scipy').__version__,'sympy':sp.__version__,
       'test_methods':names,'methods_run':result.testsRun,'passed':result.wasSuccessful(),'failures':len(result.failures),'errors':len(result.errors),
       'scopes':SCOPES,'duration_s':time.perf_counter()-t,
       'code_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in Path(__file__).parent.glob('*.py')}}
    (ROOT/'audit'/args.record).write_text(json.dumps(record,indent=2))
    sys.exit(0 if result.wasSuccessful() else 1)
