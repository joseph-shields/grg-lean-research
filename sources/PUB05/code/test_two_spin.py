"""Manuscript-specific bounded checks. General arguments are in the paper."""
from __future__ import annotations
import math
import unittest
import numpy as np
import sympy as sp
from scipy.linalg import expm
import two_spin as q

METRICS={}

def exact_design(extended=False):
    # Exact quarter-turn rows, constructed without rounding floating matrices.
    rs={'I':sp.eye(3),'X':sp.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
        'Y':sp.Matrix([[0,0,1],[0,1,0],[-1,0,0]]),'Z':sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]])}
    out=[]
    for setting in q.SCHEDULE+(q.EXTRAS if extended else ()):
        phase=(1,0,0) if setting.phase==0 else ((0,1,0) if setting.phase==math.pi else (sp.Rational(1,2),sp.Rational(1,2),1))
        row=[]
        for j in range(15):
            v=sp.eye(15)[:,j];a=v[:3,0];b=v[3:6,0];t=sp.Matrix(3,3,list(v[6:15,0]));rt=rs[setting.label]*t
            c=sp.Matrix([rt[2,1]-rt[1,2],rt[0,2]-rt[2,0],rt[1,0]-rt[0,1]])/2
            row.append((phase[0]*rs[setting.label]*a+phase[1]*b+phase[2]*c)[setting.axis])
        out.append(row)
    return sp.Matrix(out)

class TwoSpinChecks(unittest.TestCase):
    def close(self,a,b,tol=3e-12):self.assertLessEqual(float(np.max(np.abs(np.asarray(a)-np.asarray(b)))),tol)
    def test_01_pauli_exchange(self):
        h=sum(np.kron(s,s) for s in q.SIGMA)/4
        self.close(h,q.SWAP/2-np.eye(4)/4);self.close(np.linalg.eigvalsh(h),[-.75,.25,.25,.25])
        self.close(np.array([[np.trace(a@b) for b in q.BASIS]for a in q.BASIS]),4*np.eye(15))
    def test_02_unitary_and_rotation(self):
        rng=np.random.default_rng(2)
        for _ in range(80):
            n=rng.normal(size=3);theta=rng.uniform(-7,7);r=q.rotation(n,theta);u=q.spin_rotation(n,theta)
            self.close(r.T@r,np.eye(3));self.close(u.conj().T@u,q.I2)
            for j in range(3):self.close(u@q.SIGMA[j]@u.conj().T,sum(r[i,j]*q.SIGMA[i]for i in range(3)))
            v=q.exchange(theta);self.close(v.conj().T@v,np.eye(4))
    def test_03_independent_schrodinger_response(self):
        rng=np.random.default_rng(3);h=sum(np.kron(s,s)for s in q.SIGMA)/4;err=0
        for _ in range(400):
            rho=q.random_density(rng);v=q.coefficients(rho);n=rng.normal(size=3);theta=rng.uniform(-5,5);tau=rng.uniform(-6,6)
            unit=expm(-1j*tau*h)@np.kron(q.spin_rotation(n,theta),q.I2)
            actual=np.array([np.trace(rho@unit.conj().T@b@unit).real for b in q.BASIS[:3]])
            predicted=q.bloch_readout(v,q.rotation(n,theta),tau);err=max(err,float(np.max(np.abs(actual-predicted))));self.close(actual,predicted)
        METRICS['direct_evolution_cases']=400;METRICS['max_response_entry_error']=err
    def test_04_same_marginals_opposite_futures(self):
        for sign in [-1,1]:
            psi=np.array([0,1,sign*1j,0])/math.sqrt(2);rho=np.outer(psi,psi.conj());v=q.coefficients(rho)
            self.close(v[:6],np.zeros(6));self.assertAlmostEqual(sum(v[6:].reshape(3,3).diagonal())/4,-.25)
            for t in np.linspace(0,2*math.pi,81):self.assertAlmostEqual(q.bloch_readout(v,np.eye(3),t)[2],sign*math.sin(t))
    def test_05_physical_symmetric_null_directions(self):
        rng=np.random.default_rng(5)
        for _ in range(80):
            s=rng.normal(size=(3,3));s=(s+s.T)/2;h=sum(s[i,j]*np.kron(q.SIGMA[i],q.SIGMA[j])for i in range(3)for j in range(3));h/=np.linalg.norm(h,2)
            rplus=(np.eye(4)+.3*h)/4;rminus=(np.eye(4)-.3*h)/4
            a,b=q.coefficients(rplus),q.coefficients(rminus)
            for t in [0,.3,1.8,5.2]:self.close(q.bloch_readout(a,np.eye(3),t),q.bloch_readout(b,np.eye(3),t))
    def test_06_exact_rank_ladder(self):
        rs=list(q.rotations().values());ranks=[]
        for k in range(1,5):ranks.append(int(6+np.linalg.matrix_rank(q.correlation_design(rs[:k]),tol=1e-11)))
        self.assertEqual(ranks,[9,12,14,15]);METRICS['rank_ladder']=ranks
    def test_07_arbitrary_three_settings_obstruction(self):
        rng=np.random.default_rng(7)
        for _ in range(100):
            axes=rng.normal(size=(2,3));n=np.cross(*axes);n/=np.linalg.norm(n);s=np.eye(3)-2*np.outer(n,n)
            r0=q.rotation(rng.normal(size=3),rng.uniform(0,6));t=r0.T@s
            rs=[r0]+[q.rotation(a,rng.uniform(-6,6))@r0 for a in axes]
            for r in rs:self.close(q.skew_record(r@t),np.zeros(3))
            self.assertEqual(np.linalg.matrix_rank(q.correlation_design(rs),tol=1e-11),8)
        METRICS['three_setting_witness_cases']=100
    def test_08_four_generic_settings(self):
        rng=np.random.default_rng(8)
        for _ in range(80):
            while True:
                axes=rng.normal(size=(3,3))
                if abs(np.linalg.det(axes))>.15:break
            rs=[np.eye(3)]+[q.rotation(a,rng.uniform(.25,2.8))for a in axes]
            self.assertEqual(np.linalg.matrix_rank(q.correlation_design(rs),tol=1e-10),9)
    def test_09_half_turns_do_not_suffice(self):
        rs=[np.eye(3)]+[q.rotation(a,math.pi)for a in np.eye(3)]
        self.assertEqual(np.linalg.matrix_rank(q.correlation_design(rs),tol=1e-11),6)
        for r in rs:self.close(q.skew_record(r@np.diag([1,2,3])),np.zeros(3))
    def test_10_exact_fifteen_matrix(self):
        m=exact_design();self.assertEqual(m.det(),-sp.Rational(1,128));self.assertEqual(sum(x*x for x in m.inv()),sp.Rational(131,2))
        self.close(np.asarray(m,dtype=float),q.measurement_matrix())
        self.close(np.column_stack([q.recover(v)for v in np.eye(15)]),np.asarray(m.inv(),float))
        METRICS['determinant']='-1/128';METRICS['inverse_frobenius_squared']='131/2'
    def test_11_full_state_reconstruction(self):
        rng=np.random.default_rng(11);m=q.measurement_matrix();err=0
        for i in range(240):
            rho=q.random_density(rng,1+i%4);v=q.coefficients(rho);recovered=q.density_from_coefficients(q.recover(m@v));err=max(err,float(np.max(np.abs(recovered-rho))));self.close(recovered,rho)
        METRICS['full_state_cases']=240;METRICS['max_state_entry_error']=err
    def test_12_every_scalar_deletion(self):
        m=exact_design()
        for i in range(15):self.assertEqual(m[[j for j in range(15)if j!=i],:].rank(),14)
    def test_13_minimal_mean_null_witnesses(self):
        rng=np.random.default_rng(13);m=q.measurement_matrix()
        for i in range(15):
            reduced=np.delete(m,i,axis=0);_,_,vt=np.linalg.svd(reduced);d=vt[-1];d*=.1
            rp=q.density_from_coefficients(d,physical=True);rm=q.density_from_coefficients(-d,physical=True)
            self.close(reduced@q.coefficients(rp),reduced@q.coefficients(rm))
    def test_14_angular_identity(self):
        rng=np.random.default_rng(14);err=0
        for _ in range(500):
            s=rng.normal(size=(3,3));s=(s+s.T)/2;n=rng.normal(size=3);theta=rng.uniform(-7,7)
            c=q.skew_record(q.rotation(n,theta)@s);delta=abs(c@c-q.angular_norm_squared(s,n,theta));err=max(err,delta);self.assertLess(delta,2e-12)
        METRICS['angular_identity_cases']=500;METRICS['max_angular_identity_error']=err
    def test_15_exact_angular_identity(self):
        x,y,z,u,v,w,c,s=sp.symbols('x y z u v w c s',real=True);a=sp.Matrix([[x,y,u],[y,z,v],[u,v,w]]);r=sp.Matrix([[c,-s,0],[s,c,0],[0,0,1]]);b=r*a
        vec=sp.Matrix([b[2,1]-b[1,2],b[0,2]-b[2,0],b[1,0]-b[0,1]])/2
        result=sp.expand((vec.T*vec)[0]-(1-c)*(u*u+v*v)/2-s*s*(x+z)**2/4)
        self.assertEqual(sp.rem(result,sp.Poly(s*s+c*c-1,s).as_expr(),s),0)
    def test_16_complete_equal_angle_spectrum(self):
        for theta in np.linspace(0,2*math.pi,241):
            d=q.symmetric_design([theta]*3);got=np.linalg.eigvalsh(d.T@d);expected=sorted([math.sin(theta)**2/4]*2+[(1-math.cos(theta))/2]*3+[math.sin(theta)**2])
            self.close(got,expected)
        METRICS['equal_angle_spectrum_cases']=241
    def test_17_independent_angles_bound(self):
        rng=np.random.default_rng(17)
        for _ in range(600):
            d=q.symmetric_design(rng.uniform(-6,6,3));self.assertLessEqual(np.linalg.eigvalsh(d.T@d)[0],.25+1e-12)
        d=q.symmetric_design([math.pi/2]*3);self.close(np.linalg.eigvalsh(d.T@d),[.25,.25,.5,.5,.5,1])
        METRICS['angle_design_cases']=600
    def test_18_common_axis_rotation_invariance(self):
        rng=np.random.default_rng(18)
        for _ in range(60):
            s=rng.normal(size=(3,3));s=(s+s.T)/2;o=q.rotation(rng.normal(size=3),rng.uniform(0,6));n=rng.normal(size=3);theta=rng.uniform(0,6)
            self.assertAlmostEqual(q.angular_norm_squared(s,n,theta),q.angular_norm_squared(o@s@o.T,o@n,theta),places=11)
    def test_19_statistical_covariance(self):
        rng=np.random.default_rng(19);rho=q.random_density(rng);m=q.measurement_matrix();v=q.coefficients(rho);y=m@v;n=q.minimax_allocation(30000);k=np.linalg.inv(m)
        batches=20000;means=2*rng.binomial(n,(1+y)/2,size=(batches,15))/n-1
        diff=(means-y)@k.T;pred=q.covariance(y,n);observed=np.cov(diff,rowvar=False);relative=np.linalg.norm(observed-pred)/np.linalg.norm(pred)
        self.assertLess(relative,.055);METRICS['shot_batches']=batches;METRICS['covariance_relative_error']=float(relative)
    def test_20_minimax_allocation(self):
        rng=np.random.default_rng(20);w=q.shot_weights();budget=30000;opt=budget*np.sqrt(w)/np.sqrt(w).sum();target=np.sqrt(w).sum()**2/(4*budget)
        self.assertAlmostEqual(q.worst_case_mse(opt),target)
        for _ in range(1000):self.assertGreaterEqual(q.worst_case_mse(budget*rng.dirichlet(np.ones(15))),target-1e-12)
        for total in [15,16,127,30000]:self.assertEqual(q.minimax_allocation(total).sum(),total)
        METRICS['shot_allocation_bound_ratio']=float(target/q.worst_case_mse(np.full(15,budget/15)))
    def test_21_bounded_error(self):
        rng=np.random.default_rng(21);m=q.measurement_matrix();ratios=[]
        for _ in range(240):
            rho=q.random_density(rng);v=q.coefficients(rho);e=rng.uniform(-.01,.01,15);est=q.density_from_coefficients(q.recover(m@v+e));actual=np.linalg.svd(est-rho,compute_uv=False).sum()/2;bound=q.systematic_error_bound(np.linalg.norm(e),0);self.assertLessEqual(actual,bound+1e-12);ratios.append(actual/bound)
        METRICS['max_trace_bound_fraction']=float(max(ratios))
    def test_22_calibration_bound_and_repair(self):
        rng=np.random.default_rng(22);m=q.measurement_matrix();err=0
        for _ in range(80):
            rho=q.random_density(rng);v=q.coefficients(rho);actual=q.measurement_matrix(angles=np.pi/2+rng.uniform(-.05,.05,3),phase_offset=rng.uniform(-.03,.03));e=rng.uniform(-.001,.001,15);y=actual@v+e
            d=q.density_from_coefficients(q.recover(y))-rho;bound=q.systematic_error_bound(np.linalg.norm(e),np.linalg.norm(actual-m,2));self.assertLessEqual(np.linalg.svd(d,compute_uv=False).sum()/2,bound+1e-12)
            fixed=np.linalg.solve(actual,actual@v);err=max(err,float(np.max(abs(fixed-v))))
        METRICS['calibration_cases']=80;METRICS['max_calibrated_inverse_error']=err
    def test_23_physical_projection(self):
        rng=np.random.default_rng(23)
        for _ in range(200):
            rho=q.random_density(rng);z=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4));z=(z+z.conj().T)/2;raw=rho+.2*z;est=q.project_density(raw)
            self.assertGreaterEqual(np.linalg.eigvalsh(est).min(),-1e-12);self.assertAlmostEqual(np.trace(est).real,1);self.assertLessEqual(np.linalg.norm(est-rho),np.linalg.norm(raw-rho)+1e-12)
            self.close(q.project_density(est),est)
        METRICS['projection_cases']=200
    def test_24_confidence_expression(self):
        self.assertEqual(q.confidence_radius(1,.05),1)
        for n in [10000,100000,1000000]:
            eps=math.sqrt(2*math.log(600)/n);smin=np.linalg.svd(q.measurement_matrix(),compute_uv=False)[-1]
            self.assertAlmostEqual(q.confidence_radius(n,.05),min(1,math.sqrt(15)*eps/(2*smin)))
    def test_25_redundant_readout_identity(self):
        m=exact_design(extended=True);j=m[15:,:]*m[:15,:].inv();h=(-j).row_join(sp.eye(3))
        self.assertEqual(h*m,sp.zeros(3,15));self.assertEqual(h.rank(),3);self.close(np.asarray(h,float),q.consistency_operator())
        rng=np.random.default_rng(25)
        for _ in range(120):self.close(q.consistency_operator()@(q.measurement_matrix(extended=True)@q.coefficients(q.random_density(rng))),np.zeros(3))
    def test_26_calibration_residual(self):
        rng=np.random.default_rng(26);v=q.coefficients(q.random_density(rng));actual=q.measurement_matrix(angles=[1.60,1.54,1.62],phase_offset=.025,extended=True)
        res=q.consistency_operator()@actual@v;self.assertGreater(np.linalg.norm(res),1e-4);METRICS['example_calibration_residual_norm']=float(np.linalg.norm(res))
    def test_27_undetectable_state_like_error(self):
        m=q.measurement_matrix(extended=True);delta=np.zeros(15);delta[0]=.03
        y=m@delta;self.close(q.consistency_operator()@y,np.zeros(3));q.density_from_coefficients(delta,physical=True)
    def test_28_local_singlet_preparation(self):
        rng=np.random.default_rng(28);singlet=np.array([0,1,-1,0])/math.sqrt(2)
        for _ in range(120):
            r=rng.uniform(0,1);theta=rng.uniform(-7,7);gamma=rng.uniform(-6,6);chi=np.array([math.sqrt(1-r),np.exp(1j*gamma)*math.sqrt(r)]);state=np.kron(q.spin_rotation([0,0,1],theta)@chi,chi)
            self.assertAlmostEqual(abs(singlet.conj()@state)**2,2*r*(1-r)*math.sin(theta/2)**2)
    def test_29_input_validation(self):
        calls=[lambda:q.recover([0]),lambda:q.rotation([0,0,0],1),lambda:q.rotation([1,0,0],float('nan')),lambda:q.exchange(float('nan')),lambda:q.coefficients(np.ones((4,4))),lambda:q.minimax_allocation(14),lambda:q.confidence_radius(20,1),lambda:q.worst_case_mse(np.zeros(15)),lambda:q.bloch_readout(np.zeros(15),np.ones((3,3)),1)]
        for fn in calls:
            with self.assertRaises(ValueError):fn()
    def test_30_measurement_operator_replay_independence(self):
        m=q.measurement_matrix();rho=q.random_density(np.random.default_rng(30));v=q.coefficients(rho)
        for k,s in enumerate(q.SCHEDULE):
            axis=np.eye(3)[0 if s.label=='I' else 'XYZ'.index(s.label)];angle=0 if s.label=='I' else math.pi/2
            self.assertAlmostEqual(q.direct_mean(rho,axis,angle,s.phase,s.axis),m[k]@v)
    def test_31_opposite_phase_marginal_cancellation(self):
        rng=np.random.default_rng(31)
        for _ in range(100):
            v=q.coefficients(q.random_density(rng));r=q.rotation(rng.normal(size=3),rng.uniform(0,6));diff=(q.bloch_readout(v,r,math.pi/2)-q.bloch_readout(v,r,3*math.pi/2))/2
            self.close(diff,q.skew_record(r@v[6:].reshape(3,3)))
    def test_32_residual_covariance(self):
        m=q.measurement_matrix(extended=True);h=q.consistency_operator();v=q.coefficients(q.random_density(np.random.default_rng(32)));y=m@v;n=5000
        cov=h@np.diag((1-y*y)/n)@h.T;self.assertGreater(np.linalg.eigvalsh(cov).min(),0);self.assertEqual(cov.shape,(3,3))

if __name__=='__main__':unittest.main(verbosity=2)
