#!/usr/bin/env python3
"""Fresh checks; general statements are proved in QUANTUM_RESULTS.md.
No network access. Does not execute an uploaded script. Normal and -O supported.
"""
from __future__ import annotations
import argparse,csv,hashlib,json,math,platform,sys,time,unittest
from pathlib import Path
from fractions import Fraction
import numpy as np
import scipy
import sympy as sp
from scipy.linalg import expm
import quantum_model as qm
ROOT=Path(__file__).resolve().parents[1]
METRICS={}

def rational(M):return sp.Matrix([[sp.Rational(float(x)).limit_denominator(128) for x in row] for row in np.asarray(M)])

def random_density(rng,rank=4):
    a=rng.normal(size=(4,rank))+1j*rng.normal(size=(4,rank));r=a@a.conj().T
    return r/np.trace(r)

def all_rotation_rows(rotations):
    rows=[]
    for rot in rotations:
        r=np.kron(rot,qm.I2)
        for tau in (0,math.pi/2,math.pi):
            v=qm.exchange(tau)@r
            for o in qm.EA:
                rows.append([np.trace(v.conj().T@o@v@b).real/4 for b in qm.BASIS])
    return rational(rows)

class Checks(unittest.TestCase):
    def close(self,a,b,tol=2e-12):
        self.assertLessEqual(float(np.max(np.abs(np.asarray(a)-np.asarray(b)))),tol)

    def test_01_swap_hyperfine_identity(self):
        self.close(qm.H_EX,qm.SWAP/2-np.eye(4)/4)
        self.close(qm.SWAP@qm.SWAP,np.eye(4))
        self.close(np.linalg.eigvalsh(qm.H_EX),[-.75,.25,.25,.25])

    def test_02_exchange_unitary(self):
        for t in np.linspace(-4,4,81):
            u=qm.exchange(t);self.close(u@u.conj().T,np.eye(4))
            self.close(expm(-1j*t*qm.H_EX),np.exp(1j*t/4)*u)

    def test_03_local_formula(self):
        rng=np.random.default_rng(61003);err=0
        for _ in range(80):
            r=random_density(rng)
            for t in [.13,.77,1.9,math.pi,4.11]:
                a=qm.local_bloch(qm.evolve(r,t));b=qm.predicted_local(r,t)
                err=max(err,float(np.max(abs(a-b))))
        self.assertLess(err,2e-12);METRICS['local_formula_400_comparisons_max_error']=err

    def test_04_same_marginals_energy_opposite_readout(self):
        states=[]
        for s in [1,-1]:
            v=np.array([0,1,s*1j,0])/math.sqrt(2);states.append(np.outer(v,v.conj()))
        self.close(qm.coordinates(states[0])[:6],qm.coordinates(states[1])[:6])
        self.close(np.trace(states[0]@qm.H_EX),np.trace(states[1]@qm.H_EX))
        for t in np.linspace(0,2*math.pi,51):
            self.close(qm.local_bloch(qm.evolve(states[0],t))[2],math.sin(t))
            self.close(qm.local_bloch(qm.evolve(states[1],t))[2],-math.sin(t))

    def test_05_uncontrolled_rank(self):
        self.assertEqual(all_rotation_rows([qm.I2]).rank(),9)
        # Six symmetric correlation directions are the nullspace.
        M=all_rotation_rows([qm.I2]);self.assertEqual(len(M.nullspace()),6)

    def test_06_positive_hidden_state_witness(self):
        d=qm.CORR[0] # xx is invisible under free electron-only dynamics.
        for s in [-1,1]:
            r=(np.eye(4)+s*.6*d)/4;qm.density(r)
            for t in np.linspace(0,7,30):self.close(qm.local_bloch(qm.evolve(r,t)),[0,0,0])
        self.assertGreater(abs(qm.measure((np.eye(4)+.6*d)/4)[-1]-qm.measure((np.eye(4)-.6*d)/4)[-1]),.5)

    def test_07_exact_rank_ladder(self):
        rows=[]
        for labels,rank in [(['I'],9),(['I','Rx'],12),(['I','Rx','Ry'],14),(['I','Rx','Ry','Rz'],15)]:
            got=all_rotation_rows([qm.ROTATIONS[k] for k in labels]).rank()
            self.assertEqual(got,rank);rows.append({'settings':labels,'rank':got})
        METRICS['observable_rank_ladder']=rows

    def test_08_two_axes_obstruction(self):
        rng=np.random.default_rng(61008)
        for _ in range(48):
            a,b=rng.normal(size=(2,3));n=np.cross(a,b);n/=np.linalg.norm(n)
            s=np.eye(3)-2*np.outer(n,n)
            for axis in [a,b]:
                R=qm.rotate_correlation_matrix(axis,.63)
                self.close(R@s,(R@s).T)
        METRICS['two_axis_obstruction_pairs']=48

    def test_09_three_axes_complete(self):
        for angles in [[.3,.8,1.1],[.8,1.2,2.1]]:
            rows=[]
            # Build only the symmetric-sector leakage map, numerically.
            basis=[]
            for i in range(3):
                s=np.zeros((3,3));s[i,i]=1;basis.append(s)
            for i,j in [(0,1),(0,2),(1,2)]:
                s=np.zeros((3,3));s[i,j]=s[j,i]=1;basis.append(s)
            for i,angle in enumerate(angles):
                R=qm.rotate_correlation_matrix(np.eye(3)[i],angle)
                for j in range(3):rows.append([qm.chirality(R@s)[j] for s in basis])
            self.assertEqual(np.linalg.matrix_rank(rows,tol=1e-10),6)

    def test_10_minimal_measurement_matrix(self):
        # Derive the matrix again using exact Pauli products, not rounded floating point.
        I=sp.eye(2);I4=sp.eye(4);ii=sp.I
        pauli=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-ii],[ii,0]]),sp.diag(1,-1)]
        S=sp.Matrix([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]])
        basis=[sp.kronecker_product(p,I) for p in pauli]+[sp.kronecker_product(I,p) for p in pauli]+[sp.kronecker_product(p,q) for p in pauli for q in pauli]
        rots={'I':I,'Rx':(I-ii*pauli[0])/sp.sqrt(2),'Ry':(I-ii*pauli[1])/sp.sqrt(2),'Rz':(I-ii*pauli[2])/sp.sqrt(2)}
        exact=[]
        for label,tau,axis in qm.MEASUREMENTS:
            U=I4 if tau==0 else (-ii*S if tau==math.pi else (I4-ii*S)/sp.sqrt(2))
            V=U*sp.kronecker_product(rots[label],I)
            O=sp.simplify(V.conjugate().T*sp.kronecker_product(pauli[axis],I)*V)
            exact.append([sp.simplify(sp.trace(O*b)/4) for b in basis])
        M=sp.Matrix(exact)
        self.close(np.array(M,float),qm.tomography_matrix())
        self.assertEqual(M.det(),-sp.Rational(1,128));self.assertEqual(M.rank(),15)
        inv=M.inv();self.assertEqual(M*inv,sp.eye(15))
        np.savetxt(ROOT/'data/tomography_matrix.csv',np.array(M,float),delimiter=',')
        np.savetxt(ROOT/'data/tomography_inverse.csv',np.array(inv,float),delimiter=',')
        METRICS['measurement_determinant']='-1/128'
        METRICS['inverse_frobenius_squared']=str(sum(x*x for x in inv))
        METRICS['measurement_condition_number']=float(np.linalg.cond(np.array(M,float)))
        METRICS['measurement_smallest_singular_value']=float(np.linalg.svd(np.array(M,float),compute_uv=False)[-1])

    def test_11_all_mixed_and_pure_states(self):
        rng=np.random.default_rng(61011);err=0
        for rank in [1,2,3,4]:
            for _ in range(40):
                rho=random_density(rng,rank);v=qm.recover_coordinates(qm.measure(rho))
                err=max(err,float(np.max(abs(qm.from_coordinates(v)-rho))))
        self.assertLess(err,2e-12);METRICS['density_reconstructions']=160;METRICS['density_max_entry_error']=err

    def test_12_fifteen_real_parameter_necessity(self):
        # Remove any row: a traceless invisible direction survives, with physical witnesses near I/4.
        M=rational(qm.tomography_matrix())
        for i in range(15):
            reduced=M.copy();reduced.row_del(i);self.assertEqual(reduced.rank(),14)
            v=np.array(reduced.nullspace()[0],float).ravel();D=sum(x*b for x,b in zip(v,qm.BASIS));D/=np.linalg.norm(D,2)
            for s in [-1,1]:qm.density((np.eye(4)+s*.4*D)/4)
        METRICS['row_deletion_controls']=15

    def test_13_noise_bound(self):
        rng=np.random.default_rng(61013);M=qm.tomography_matrix();inv=np.linalg.inv(M);smin=np.linalg.svd(M,compute_uv=False)[-1]
        eps=.002
        for _ in range(100):
            rho=random_density(rng);noise=rng.uniform(-eps,eps,15)
            estimate=qm.from_coordinates(qm.recover_coordinates(qm.measure(rho)+noise))
            D=.5*np.linalg.norm(estimate-rho,ord='nuc')
            self.assertLessEqual(D,math.sqrt(15)*eps/(2*smin)+1e-12)
        METRICS['bounded_noise_trials']=100

    def test_14_shot_covariance(self):
        rng=np.random.default_rng(61014);rho=random_density(rng);y=qm.measure(rho);N=20000;inv=np.linalg.inv(qm.tomography_matrix())
        predicted=inv@np.diag(1-y*y)@inv.T/N
        counts=rng.binomial(N,(1+y)/2,size=(12000,15));est=(2*counts/N-1-y)@inv.T
        observed=np.cov(est,rowvar=False)
        rel=np.linalg.norm(observed-predicted)/np.linalg.norm(predicted)
        self.assertLess(rel,.06);METRICS['shot_covariance_relative_error']=float(rel)
        METRICS['shot_covariance_independent_batches']=12000
        np.savetxt(ROOT/'data/predicted_state_covariance.csv',predicted,delimiter=',')

    def test_15_nonideal_control_detected(self):
        rng=np.random.default_rng(61015);rho=random_density(rng);ops=[]
        for label,tau,axis in qm.MEASUREMENTS:
            rot=qm.ROTATIONS[label]
            if label!='I':rot=qm.rotation(np.eye(3)[{'Rx':0,'Ry':1,'Rz':2}[label]],math.pi/2+.03)
            v=qm.exchange(tau+.02)@np.kron(rot,qm.I2)
            ops.append(v.conj().T@qm.EA[axis]@v)
        y=np.array([np.trace(rho@o).real for o in ops]);err=np.max(abs(qm.recover_coordinates(y)-qm.coordinates(rho)))
        self.assertGreater(err,1e-4);METRICS['uncorrected_pulse_timing_control_error']=float(err)
        actual=np.array([[np.trace(o@b).real/4 for b in qm.BASIS] for o in ops]);self.close(np.linalg.solve(actual,y),qm.coordinates(rho))

    def test_16_detuned_minimal_readout(self):
        om,de=sp.symbols('Omega delta',nonzero=True,real=True)
        A=sp.Matrix([[0,-de,0],[de,0,-om],[0,om,0]]);o=sp.Matrix([[0,0,1]])
        O=o.col_join(o*A).col_join(o*A*A);self.assertEqual(sp.factor(O.det()),-de*om**2)
        self.assertEqual(O.subs(de,0).rank(),2)
        x,y,z=sp.symbols('x y z');read=O*sp.Matrix([x,y,z])
        self.assertEqual(sp.simplify((read[2]+om**2*read[0])/(om*de)),x)
        self.assertEqual(sp.simplify(read[1]/om),y)

    def test_17_golden_identical_spin_state_stationary(self):
        phi=(1+math.sqrt(5))/2;r=1/(2*phi);u=1-r;v=np.array([math.sqrt(u),math.sqrt(r)])
        joint=np.kron(v,v);rho=np.outer(joint,joint)
        for t in np.linspace(0,8,51):self.close(qm.evolve(rho,t),rho)
        singlet=np.array([0,1,-1,0])/math.sqrt(2);self.close(singlet@rho@singlet,0)
        self.close([u*u,2*u*r,r*r],[.4774575140626314,.4270509831248423,.0954915028125263])

    def test_18_local_pulse_selects_singlet_weight(self):
        singlet=np.array([0,1,-1,0])/math.sqrt(2)
        for u in [.05,.2,.5,.6909830056250525,.9]:
            v=np.array([math.sqrt(u),math.sqrt(1-u)],complex)
            for theta in np.linspace(0,2*math.pi,19):
                state=np.kron(qm.rotation([0,0,1],theta)@v,v)
                self.close(abs(singlet@state)**2,2*u*(1-u)*math.sin(theta/2)**2)
        METRICS['singlet_preparation_cases']=95

    def test_19_golden_local_pulse_phase_response(self):
        phi=(1+math.sqrt(5))/2;r=1/(2*phi);u=1-r;q=u-r;p=2*math.sqrt(u*r)
        v=np.array([math.sqrt(u),math.sqrt(r)],complex);state=np.kron(qm.PAULI[2]@v,v);rho=np.outer(state,state.conj())
        for t in np.linspace(0,2*math.pi,51):self.close(qm.local_bloch(qm.evolve(rho,t)),[-p*math.cos(t),-p*q*math.sin(t),q])

    def test_20_environment_unitarity_and_instrument(self):
        for lam in [-1,-.8,-((1+math.sqrt(5))/2)**-2,0,.3,1]:
            v=qm.environment_unitary(lam);self.close(v@v,np.eye(4))
            for p in [0,.4,1]:
                state=qm.environment_history(lam,p,1)[1]
                self.close(state,np.array([[1,lam],[lam,1]])/2)

    def test_21_reset_and_reuse(self):
        lam=-((1+math.sqrt(5))/2)**-2
        reset=qm.environment_history(lam,1,12)[:,0,1]*2
        reuse=qm.environment_history(lam,0,12)[:,0,1]*2
        self.close(reset,[lam**n for n in range(13)])
        self.close(reuse,[1 if n%2==0 else lam for n in range(13)])

    def test_22_general_partial_reset(self):
        err=0
        for lam in np.linspace(-.95,.95,11):
            for p in np.linspace(0,1,11):
                a=2*qm.environment_history(float(lam),float(p),30)[:,0,1]
                err=max(err,float(np.max(abs(a-qm.coherence_recurrence(float(lam),float(p),30)))))
        self.assertLess(err,2e-12);METRICS['reset_models']=121;METRICS['reset_model_samples']=3751;METRICS['reset_max_error']=err

    def test_23_symbolic_reset_recurrence(self):
        lam,p=sp.symbols('lambda p',real=True);A=sp.Matrix([[p*lam,1-p],[1,0]])
        self.assertEqual(sp.expand(A.det()),p-1)
        self.assertEqual(sp.simplify(A*A-p*lam*A-(1-p)*sp.eye(2)),sp.zeros(2))
        m2=1-p+p*lam**2
        self.assertEqual(sp.simplify((m2-lam**2)-(1-p)*(1-lam**2)),0)

    def test_24_reset_identification_and_third_tick(self):
        for lam in [-.9,-.3819660112501051,.2,.8]:
            for p in np.linspace(0,1,21):
                m=qm.coherence_recurrence(lam,p,8)
                self.close(qm.reset_from_two_ticks(lam,m[2]),p)
                self.close((1-lam*lam)*(m[3]-lam)+lam*(1-m[2])**2,0)
        METRICS['reset_identification_cases']=84

    def test_25_reset_endpoint_unidentifiability(self):
        for lam in [-1,1]:
            for p in [0,.1,.9,1]:self.close(qm.coherence_recurrence(lam,p,10),[lam**n for n in range(11)])
            with self.assertRaises(ValueError):qm.reset_from_two_ticks(lam,1)

    def test_26_variable_reset_counterexample(self):
        lam=-.3819660112501051;v=qm.environment_unitary(lam);whole=np.kron(np.ones((2,2))/2,np.diag([1,0]));ms=[1.]
        for p in [None,.2,.8]:
            if p is not None:whole=qm.reset_environment(whole,p)
            whole=v@whole@v.conj().T;ms.append(float(qm.partial_trace_environment(whole)[0,1].real*2))
        defect=(1-lam*lam)*(ms[3]-lam)+lam*(1-ms[2])**2
        self.assertGreater(abs(defect),.01);METRICS['variable_reset_third_tick_defect']=defect

    def test_27_complete_positivity_samples(self):
        for lam in [-.99,-.381966,0,.7]:
            for p in [0,.2,.8,1]:
                m=qm.coherence_recurrence(lam,p,50);self.assertLessEqual(np.max(abs(m)),1+1e-12)
                for x in m:
                    choi=np.array([[1,0,0,x],[0,0,0,0],[0,0,0,0],[x,0,0,1]])/2
                    self.assertGreaterEqual(np.linalg.eigvalsh(choi).min(),-1e-12)

    def test_28_conditional_instrument_odds(self):
        q=((1+math.sqrt(5))/2)**-2;k0=np.diag([1,-q]);k1=np.diag([0,math.sqrt(1-q*q)])
        self.close(k0@k0+k1@k1,np.eye(2))
        for pop in [.1,.4,.7]:
            v=np.array([math.sqrt(pop),math.sqrt(1-pop)])
            for n in range(8):
                w=np.linalg.matrix_power(k0,n)@v;self.close(abs(w[1]/w[0])**2,q**(2*n)*(1-pop)/pop)

    def test_29_harmonic_kernel_reconstruction(self):
        d=ROOT/'replays/hydrogen_modes/hydrogen_lattice_mode_test';records=[]
        with (d/'hydrogen_mode_sampling_metrics.csv').open() as f:old=list(csv.DictReader(f))
        for prefix in ['d4','h4']:
            name='d4_24cell_nodes_s3.csv' if prefix=='d4' else 'h4_600cell_nodes_s3.csv'
            x=np.loadtxt(d/name,delimiter=',',skiprows=1);x/=np.linalg.norm(x,axis=1)[:,None]
            for n in range(1,10):
                eig=np.linalg.eigvalsh(qm.s3_kernel(x,n-1));nonzero=eig[eig>1e-8]
                row=next(r for r in old if r['lattice'].startswith(prefix.upper()) and int(r['hydrogen_n'])==n)
                self.assertEqual(len(nonzero),int(row['sampled_rank']))
                self.close(nonzero.max(),float(row['gram_max_eigenvalue']),tol=3e-10)
                records.append(dict(lattice=prefix,n=n,dimension=n*n,rank=len(nonzero),smallest_nonzero=float(nonzero.min()),largest=float(nonzero.max())))
        with (ROOT/'data/hydrogen_independent_kernel_check.csv').open('w') as f:
            w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
        METRICS['hydrogen_lattice_levels_recomputed']=18

    def test_30_low_mode_kernel_addition(self):
        # Independent explicit normalized degree zero/one bases check kernel normalisation.
        rng=np.random.default_rng(61030);x=rng.normal(size=(18,4));x/=np.linalg.norm(x,axis=1)[:,None]
        self.close(qm.s3_kernel(x,0),np.ones((18,18))/18)
        self.close(qm.s3_kernel(x,1),(2*x)@(2*x).T/18)
        # Cubic harmonic x*y*z vanishes on D4; it is nonzero at a generic sphere point.
        d=ROOT/'replays/hydrogen_modes/hydrogen_lattice_mode_test'
        n=np.loadtxt(d/'d4_24cell_nodes_s3.csv',delimiter=',',skiprows=1)
        self.close(np.prod(n[:,:3],axis=1),0);self.assertGreater(np.max(abs(np.prod(x[:,:3],axis=1))),.01)

    def test_31_future_observable_space(self):
        # Krylov space of commutators starts with three electron observables and I.
        sig=[sp.Matrix(p) for p in qm.PAULI];I=sp.eye(2);obs=[sp.kronecker_product(p,I) for p in sig]
        H=sum((sp.kronecker_product(p,p) for p in sig),sp.zeros(4))/4
        cols=[sp.eye(4).reshape(16,1)]
        for op in obs:
            cur=op
            for _ in range(4):
                cols.append(cur.reshape(16,1));cur=sp.simplify(sp.I*(H*cur-cur*H))
        self.assertEqual(sp.Matrix.hstack(*cols).rank(),10)

    def test_32_preserved_sources_and_placeholder(self):
        import zipfile
        z=ROOT/'original_sources/Relational_Information_Time_v1_1_Source.zip'
        with zipfile.ZipFile(z) as archive:
            for name in ['paper.tex','verify.py','data/reference_levels.csv']:
                self.assertEqual(archive.read('Relational_Information_Time/'+name),(ROOT/'replays/relational_time/Relational_Information_Time'/name).read_bytes())
        original=(ROOT/'replays/hydrogen_modes/hydrogen_lattice_mode_test/run_hydrogen_lattice_test.py').read_text()
        self.assertTrue(all(not l.strip() or l.lstrip().startswith('#') for l in original.splitlines()))
        METRICS['hydrogen_original_runner']='comment-only placeholder; independent replacement used, not an original-script replay'


def generate_data():
    with (ROOT/'data/opposite_spin_response.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['tau','electron_plus','electron_minus','total_z'])
        for t in np.linspace(0,2*math.pi,401):w.writerow([t,math.sin(t),-math.sin(t),0])
    phi=(1+math.sqrt(5))/2;r=1/(2*phi);u=1-r;q=u-r;v=np.array([math.sqrt(u),math.sqrt(r)])
    orig=np.kron(v,v);after=np.kron(qm.PAULI[2]@v,v);rho=np.outer(after,after)
    with (ROOT/'data/golden_preparation_response.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['tau','stationary_electron_x','pulsed_electron_x','pulsed_electron_y','pulsed_electron_z'])
        for t in np.linspace(0,2*math.pi,401):w.writerow([t,2*math.sqrt(u*r),*qm.local_bloch(qm.evolve(rho,t))])
    with (ROOT/'data/environment_reset.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['tick','reset_probability','coherence_multiplier'])
        for p in [0,.25,.6,1]:
            for n,m in enumerate(qm.coherence_recurrence(-q,p,16)):w.writerow([n,p,m])
    with (ROOT/'data/measurement_schedule.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['measurement','local_preparation','tau','electron_axis'])
        for k,(label,tau,axis) in enumerate(qm.MEASUREMENTS,1):w.writerow([k,label,tau,'xyz'[axis]])


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',default=str(ROOT/'audit/fresh_normal.json'));args=parser.parse_args()
    for folder in ['data','audit','figures']:(ROOT/folder).mkdir(exist_ok=True)
    start=time.time();suite=unittest.defaultTestLoader.loadTestsFromTestCase(Checks);result=unittest.TextTestRunner(verbosity=2).run(suite)
    if result.wasSuccessful():generate_data()
    report={'passed':result.wasSuccessful(),'named_methods':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'optimized':not __debug__,
      'python':sys.version,'numpy':np.__version__,'scipy':scipy.__version__,'sympy':sp.__version__,'elapsed_seconds':time.time()-start,
      'utc':__import__('datetime').datetime.now(__import__('datetime').timezone.utc).isoformat(),'metrics':METRICS,
      'hashes':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in Path(__file__).parent.glob('*.py')},
      'scope':'Exact symbolic identities, stated finite reconstructions and numerical controls; not a laboratory observation or formal proof-assistant certificate.'}
    Path(args.out).write_text(json.dumps(report,indent=2)+'\n')
    if not result.wasSuccessful():raise SystemExit(1)

if __name__=='__main__':main()
