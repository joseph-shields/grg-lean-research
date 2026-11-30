"""Publication-specific, independently executable checks and figure data.
Run from any directory: python code/test_paper.py
"""
from __future__ import annotations
import csv, json, math, platform, sys, time, unittest
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import numpy as np
import sympy as sp
from ocean import Ocean, value, onset, dual_read, dual_recover, quadratic_update, future_partition
ROOT=Path(__file__).resolve().parents[1]; SCOPE={}

class PaperChecks(unittest.TestCase):
    def test_01_division_composition_and_complements(self):
        cases=0
        for q in range(2,65):
            for b in (2,3,5,10):
                o=Ocean(b,q)
                for r in range(q):
                    for a in (1,2,7,10):
                        db,rb=o.divide(r); da,ra=o.divide(rb,a)
                        self.assertEqual(o.divide(r,a*b),(a*db+da,ra)); cases+=1
                    for k in (1,2,3):
                        B=b**k
                        if r: self.assertEqual(o.word(r,k)+o.word(q-r,k), B-1+int(B*r%q==0))
                        self.assertEqual(o.word(r,k+1),b*o.word(r,k)+o.divide(o.divide(r,B)[1])[0])
        SCOPE['composition_state_multiplier_cases']=cases

    def test_02_polynomial_counts_and_onset(self):
        cases=0
        for q in range(2,61):
            for b in (2,3,10):
                for P in ((-1,-1,1),(-1,-1,0,1),(1,0,1),(0,1),(-3,2)):
                    a=value(P,b)
                    self.assertEqual(sum(a*r%q==0 for r in range(q)),math.gcd(q,a))
                    for r in sorted({0,1,q//2,q-1}):
                        predicted=onset(b,q,a,r)
                        pre,cyc=Ocean(b,q).orbit(a*r%q)
                        self.assertEqual(predicted,len(pre) if cyc==[0] else None)
                        cases+=1
        self.assertEqual(onset(10,178,89,1),1)
        self.assertIsNone(onset(10,267,89,1))
        SCOPE['onset_cases']=cases

    def test_03_word_language_and_recovery(self):
        o=Ocean(10,1553);pre,cyc=o.orbit(1)
        self.assertEqual(pre,[]);self.assertEqual(len(cyc),1552)
        rows=[]
        for k in range(1,9):
            N=len({o.word(r,k) for r in cyc})
            self.assertEqual(N,min(10**k,1552));rows.append((k,N,10**k))
        self.assertTrue(o.lift([0,0,0],states=cyc))
        self.assertFalse(o.lift([0,0,0,0],states=cyc))
        self.assertTrue(o.lift([0,0,0,6],states=cyc))
        for r in range(1553): self.assertEqual(o.recover_word(o.word(r,4),4),r)
        write_csv('language_1553.csv',['width','actual','unrestricted'],rows)
        SCOPE['full_orbit_states']=len(cyc); SCOPE['word_recovery_states']=1553

    def test_04_carry_to_digit(self):
        rows=[]
        for q,c in ((89,(1,1)),(43,(1,1,0)),(79,(1,2))):
            o=Ocean(10,q);d=len(c);cases=0
            for r in range(q):
                rs=[r]
                for _ in range(d+2): rs.append(o.divide(rs[-1])[1])
                ds=[o.divide(x)[0] for x in rs]
                C=[(sum(c[j]*rs[n+j] for j in range(d))-rs[n+d])//q for n in (0,1)]
                self.assertEqual(ds[d]-sum(c[j]*ds[j] for j in range(d)),C[1]-10*C[0]);cases+=1
            SCOPE[f'carry_mod{q}_states']=cases
        o=Ocean(10,89);r=1;rs=[]
        for n in range(16):rs.append(r);r=o.divide(r)[1]
        ds=[o.divide(r)[0] for r in rs]
        for n in range(12):
            c0=(rs[n]+rs[n+1]-rs[n+2])//89;c1=(rs[n+1]+rs[n+2]-rs[n+3])//89
            rows.append((n,rs[n],rs[n+1],rs[n+2],ds[n],ds[n+1],ds[n+2],c0,c1,ds[n+2]-ds[n+1]-ds[n]))
        write_csv('carry_89.csv',['n','r0','r1','r2','d0','d1','d2','C0','C1','digit_residual'],rows)

    def test_05_spectral_transfer_and_inverse(self):
        cases=0;maximum=0.0
        for b,q in ((2,65),(10,21),(10,89),(10,99),(10,1553),(10,12)):
            pre,cyc=Ocean(b,q).orbit(1);r=np.array(cyc,dtype=float);L=len(r)
            for k in (1,2,3,4):
                B=b**k;w=np.array([Ocean(b,q).word(int(x),k) for x in r],dtype=float)
                factor=(B-np.exp(2j*np.pi*np.arange(L)*k/L))/q
                rh=np.fft.fft(r);wh=np.fft.fft(w)
                residual=np.max(np.abs(wh-factor*rh))/max(1,np.max(np.abs(wh)))
                maximum=max(maximum,float(residual));self.assertLess(residual,2e-12)
                back=np.fft.ifft(wh/factor).real
                self.assertTrue(np.allclose(back,r,atol=1e-9,rtol=1e-12))
                tol=1e-12*max(1,(B+1)/q)  # scale-aware floating-point envelope
                self.assertGreaterEqual(np.min(np.abs(factor))+tol,(B-1)/q)
                self.assertLessEqual(np.max(np.abs(factor))-tol,(B+1)/q)
                cases+=1
        SCOPE['fourier_cases']=cases;SCOPE['max_normalized_fourier_residual']=maximum
        o=Ocean(2,65);rs=o.orbit(1)[1];L=len(rs);x=sp.Symbol('x');gcds=[]
        for k in (0,1,2,3,4):
            vs=rs if k==0 else [o.word(r,k) for r in rs]
            poly=sum((L*v-sum(vs))*x**i for i,v in enumerate(vs))
            g=sp.Poly(sp.gcd(poly,x**L-1),x).monic().as_expr()
            self.assertEqual(g,x**6-1);gcds.append(str(g))
        rows=[]
        for j in range(L):
            record=[j]
            for vs in (rs,[o.word(r,1) for r in rs],[o.word(r,3) for r in rs]):
                arr=np.asarray(vs,float);h=np.abs(np.fft.fft(arr-arr.mean()))
                record.append(float(h[j]/max(h)))
            rows.append(record)
        write_csv('spectrum_65.csv',['harmonic','state','word1','word3'],rows)
        SCOPE['exact_spectral_gcd_checks']=len(gcds)

    def test_06_dual_roots_discriminant_and_triangular_repair(self):
        systems=0;pairs=0
        for q in range(2,41):
            for k in range(4):
                for b in range(q):
                    if (b*b-k*b-1)%q: continue
                    gamma=(k-b)%q;delta=(gamma-b)%q;g=math.gcd(q,delta)
                    self.assertEqual(math.gcd(q,k*k+4)==1,g==1)
                    counts=Counter()
                    for a,f in product(range(q),repeat=2):
                        r,s=dual_read(a,f,b,k,q);counts[(r,s)]+=1
                        aa,ff=quadratic_update(a,f,k,q)
                        self.assertEqual(dual_read(aa,ff,b,k,q),(b*r%q,gamma*s%q))
                        self.assertEqual((r-b*f)%q,a)
                        self.assertEqual((r+gamma*f)%q,ff)
                        if g==1:self.assertEqual(dual_recover(r,s,b,k,q),(a,f))
                        pairs+=1
                    self.assertEqual(set(counts.values()),{g});systems+=1
        for a,f in product(range(89),repeat=2):
            r,s=dual_read(a,f,10,1,89)
            self.assertEqual(dual_recover(r,s,10,1,89),(a,f))
        SCOPE.update(dual_systems=systems,dual_small_pairs=pairs,dual_mod89_pairs=89**2)

    def test_07_generating_functions_and_finite_words(self):
        cases=0
        for b in (2,3,10):
            for q in range(2,51):
                for r in range(q):
                    self.assertEqual(Ocean(b,q).rational_series_value(r),Fraction(r,q));cases+=1
        for m,W,L in ((3,23,8),(4,2479,16)):
            bits=f'{W:0{L}b}';windows=[(bits+bits)[j:j+m] for j in range(L)]
            self.assertEqual(len(set(windows)),2**m)
            o=Ocean(2,2**L-1)
            self.assertEqual(o.word(W,L),W)
            self.assertEqual(len(o.orbit(W)[1]),L)
        SCOPE['periodic_fraction_checks']=cases

    def test_08_future_partition_and_joint_views(self):
        systems=0
        for n in (2,3):
            maps=list(product(range(n),repeat=n))
            for u,v in product(maps,repeat=2):
                for outputs in product((0,1),repeat=n):
                    p=future_partition((u,v),outputs)
                    ws=[w for d in range(n) for w in product((0,1),repeat=d)]
                    signatures=[]
                    for x in range(n):
                        sig=[]
                        for w in ws:
                            y=x
                            for a in w:y=(u,v)[a][y]
                            sig.append(outputs[y])
                        signatures.append(tuple(sig))
                    for x,y in product(range(n),repeat=2):self.assertEqual(p[x]==p[y],signatures[x]==signatures[y])
                    systems+=1
        for r in range(12): self.assertEqual((4*r%12-3*r%12)%12,r)
        SCOPE['future_partition_systems']=systems

    def test_09_recurrence_powers_and_fraction_orientation(self):
        cases=0
        for k in range(-3,4):
            U=sp.Matrix([[0,1],[1,k]]);a0,a1=0,1
            for n in range(1,20):
                self.assertEqual(U**n,a1*U+a0*sp.eye(2));a0,a1=a1,k*a1+a0;cases+=1
            for a,f in product(range(-4,5),repeat=2):
                x=sp.Matrix([a,f]);y=U*x
                self.assertEqual(sp.det(sp.Matrix.hstack(y,U*y)),-sp.det(sp.Matrix.hstack(x,y)))
        A=sp.eye(2)
        for n,a in enumerate((3,7,15,1,292,1,1)):
            A=A*sp.Matrix([[a,1],[1,0]])
            self.assertEqual(A.det(),(-1)**(n+1))
        SCOPE['quadratic_power_identities']=cases


def write_csv(name,header,rows):
    with (ROOT/'data'/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)

if __name__=='__main__':
    (ROOT/'data').mkdir(exist_ok=True);(ROOT/'audit').mkdir(exist_ok=True)
    start=time.perf_counter();suite=unittest.defaultTestLoader.loadTestsFromTestCase(PaperChecks)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    SCOPE.update(test_methods=result.testsRun,failures=len(result.failures),errors=len(result.errors),
        elapsed_seconds=time.perf_counter()-start,python=sys.version,numpy=np.__version__,sympy=sp.__version__,platform=platform.platform(),optimization=sys.flags.optimize)
    (ROOT/'audit'/f'paper_checks_opt{sys.flags.optimize}.json').write_text(json.dumps(SCOPE,indent=2)+'\n')
    raise SystemExit(not result.wasSuccessful())
