#!/usr/bin/env python3
"""Independent bounded tests of the integrated v0.5 claims; save exact scopes."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import gcd, ceil
from pathlib import Path
import csv, json, time, unittest
from integrated_ocean import *

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT/'audit/source_research_zip/Number_Ocean_Lawbook_v0_4'
SCOPE: dict[str, object] = {}

class IntegratedAudit(unittest.TestCase):
    def test_01_saved_regime_atlas_independently(self):
        rows = list(csv.DictReader((OLD/'data/base_modulus_phase_atlas.csv').open()))
        for row in rows:
            b, q = int(row['base']), int(row['q'])
            prefix, cyc = orbit(b,q,1)
            if gcd(b,q)==1:
                label = 'mirror_in_orbit' if q-1 in cyc else ('even_order_external' if len(cyc)%2==0 else 'odd_order_external')
                self.assertEqual(row['mirror_class'],label)
                self.assertEqual(int(row['cycle_length_of_one']),len(cyc))
                self.assertEqual(int(row['global_tail']),0)
            else:
                self.assertEqual(row['mirror_class'],'nonunit_base')
                self.assertEqual(int(row['global_tail']),len(prefix))
                image=set(range(q))
                for _ in range(len(prefix)):
                    image={b*r%q for r in image}
                self.assertEqual(int(row['eventual_core']),len(image))
                self.assertEqual(image,{b*r%q for r in image})
        SCOPE['saved_regime_rows_checked']=len(rows)

    def test_02_all_resonance_rows_reproduced(self):
        saved=list(csv.DictReader((OLD/'data/polynomial_resonance_atlas.csv').open()))
        fresh=recurrence_survey()
        def key(x):
            return (int(x['base']),int(x['degree']),x['coeffs_low_to_high'],int(x['modulus']),int(x['resonance_value']))
        self.assertEqual(sorted(map(key,saved)),sorted(map(key,fresh)))
        SCOPE['saved_recurrence_rows_reproduced']=len(fresh)

    def test_03_polynomial_normal_form_and_action(self):
        polys=0;state_cases=0
        for b in (2,3,5,10,12,16):
            for length in range(1,6):
                for P in product((-1,0,1),repeat=length):
                    for q in (2,7,12,21,43,89,99,101,1553):
                        nf=poly_normal_form(P,b,q); H=nf['quotient_coeffs']
                        recon=[0]*length
                        for j,c in enumerate(H):
                            recon[j]-=b*c;recon[j+1]+=c
                        recon[0]+=q*nf['integer_multiple']+nf['residual']
                        self.assertEqual(list(P),recon)
                        self.assertEqual(nf['residual'],poly_value(P,b)%q)
                        for r in sorted({0,1,q//2,q-1}):
                            direct=sum(c*(pow(b,j,q)*r%q) for j,c in enumerate(P))%q
                            self.assertEqual(direct,nf['residual']*r%q)
                            state_cases+=1
                        polys+=1
        SCOPE['polynomial_normal_forms_checked']=polys
        SCOPE['polynomial_state_actions_checked']=state_cases

    def test_04_polynomial_kernel_image(self):
        cases=0
        for q in range(2,129):
            for a in range(q):
                kernel=[r for r in range(q) if a*r%q==0]
                image={a*r%q for r in range(q)}
                K,I=kernel_image_sizes(q,a)
                self.assertEqual(len(kernel),K); self.assertEqual(len(image),I)
                self.assertEqual(kernel,list(range(0,q,q//K)))
                cases+=1
        SCOPE['scalar_kernel_image_pairs_checked']=cases

    def test_05_joint_readout_recovery(self):
        cases=0
        for q in range(2,46):
            for a in range(q):
                for b in range(q):
                    values=Counter((a*r%q,b*r%q) for r in range(q))
                    kernel_count,image_count=joint_readout_sizes(q,(a,b))
                    self.assertEqual(len(values),image_count)
                    self.assertEqual(set(values.values()),{kernel_count})
                    cases+=1
        self.assertEqual(len({(3*r%12,4*r%12) for r in range(12)}),12)
        for r in range(12):
            self.assertEqual(((4*r%12)-(3*r%12))%12,r)
        SCOPE['two_channel_readout_systems_checked']=cases

    def test_06_CRT_synchronized_mirrors(self):
        cases=0
        for b in (2,3,5,10,12,16):
            for q in range(2,601):
                if gcd(b,q)!=1:continue
                _,cyc=orbit(b,q,1)
                result=synchronized_mirror(b,q)
                self.assertEqual(result['reachable'],q-1 in cyc)
                if result['reachable']:
                    self.assertEqual(pow(b,result['half_time'],q),q-1)
                cases+=1
        self.assertFalse(synchronized_mirror(2,15)['reachable'])
        self.assertTrue(synchronized_mirror(5,21)['reachable'])
        self.assertFalse(synchronized_mirror(3,8)['reachable'])
        self.assertTrue(synchronized_mirror(7,8)['reachable'])
        SCOPE['CRT_mirror_systems_checked']=cases

    def test_07_recurrence_carries_and_digit_transport(self):
        states=0
        for row in recurrence_survey():
            b,q=row['base'],row['modulus']
            c=tuple(map(int,row['coeffs_low_to_high']))
            for r in range(q):
                w=carry_witness(b,q,r,c)
                self.assertEqual(w['digit_defect'],w['predicted_digit_defect'])
                self.assertEqual(w['states'][len(c)],sum(c[j]*w['states'][j] for j in range(len(c)))-q*w['carry_current'])
                states+=1
        SCOPE['recurrence_starting_states_carry_checked']=states

    def test_08_exact_word_spectral_source_identity(self):
        cases=0
        for b in (2,3,5,10):
            for q in range(2,91):
                if gcd(b,q)!=1:continue
                for cyc in all_cycles(b,q):
                    L=len(cyc)
                    for k in (1,2,3,4):
                        for n,r in enumerate(cyc):
                            self.assertEqual(q*word(b,q,r,k),b**k*r-cyc[(n+k)%L])
                            cases+=1
        SCOPE['exact_cycle_word_shift_identities_checked']=cases

    def test_09_Fourier_transfer_numerical_confirmation(self):
        import numpy as np
        worst=0.;cases=0
        for b,q,r in ((2,65,1),(2,15,1),(5,21,1),(10,99,14),(10,89,1),(10,43,1),(10,843,122),(10,1553,1)):
            pre,cyc=orbit(b,q,r);self.assertFalse(pre)
            L=len(cyc); arr=np.asarray(cyc,dtype=float)
            R=np.fft.fft(arr);j=np.arange(L)
            for k in (1,2,3,4):
                W=np.fft.fft(np.array([word(b,q,x,k) for x in cyc],dtype=float))
                predicted=(b**k-np.exp(2j*np.pi*j*k/L))*R/q
                err=float(np.max(np.abs(W-predicted))/(1+np.max(np.abs(W))))
                worst=max(worst,err);self.assertLess(err,1e-11);cases+=1
        SCOPE['Fourier_cycle_width_cases']=cases
        SCOPE['Fourier_max_normalized_floating_residual']=worst
        SCOPE['Fourier_tolerance']=1e-11

    def test_10_graph_determinism_iff_injective_on_invariant_sets(self):
        cases=0
        for b in (2,10):
            for q in range(2,201):
                if gcd(b,q)!=1:continue
                for cyc in all_cycles(b,q):
                    B=b;k=1
                    while True:
                        g=word_graph(b,q,cyc,k)
                        self.assertEqual(g['deterministic'],g['injective'])
                        cases+=1
                        if B>=q:break
                        k+=1;B*=b
        SCOPE['invariant_cycle_word_partitions_checked']=cases

    def test_11_1553_language_and_forbidden_paths(self):
        pre,cyc=orbit(10,1553,1)
        self.assertFalse(pre);self.assertEqual(set(cyc),set(range(1,1553)))
        rows=[]
        for k in range(1,9):
            words={word(10,1553,r,k) for r in cyc}
            self.assertEqual(len(words),min(10**k,1552))
            rows.append({'digits':k,'distinct_words':len(words),'alphabet_possible_words':10**k})
        triples={word(10,1553,r,3) for r in cyc}
        four={word(10,1553,r,4) for r in cyc}
        self.assertIn(0,triples);self.assertNotIn(0,four)
        self.assertEqual(min(four),6)
        SCOPE['q1553_language']=rows
        SCOPE['q1553_forbidden_four_digit_example']='0000'
        SCOPE['q1553_smallest_real_four_digit_word']='0006'

    def test_12_full_dynamical_symmetry_count(self):
        cases=0
        for q in range(2,9):
            for b in (2,3,5):
                if gcd(b,q)!=1:continue
                T=[b*r%q for r in range(q)]
                count=0
                for F in permutations(range(q)):
                    if all(F[T[r]]==T[F[r]] for r in range(q)):count+=1
                self.assertEqual(count,dynamical_centralizer_size(b,q));cases+=1
        SCOPE['centralizer_counts_bruteforce_systems']=cases
        SCOPE['q99_full_dynamical_centralizer']=str(dynamical_centralizer_size(10,99))
        SCOPE['q99_cycle_type']=dict(Counter(map(len,all_cycles(10,99))))
        SCOPE['q99_affine_centralizer']=sum(gcd(u,99)==1 for u in range(99))*gcd(99,9)

    def test_13_additive_maps_across_moduli(self):
        cases=0
        for q in range(2,61):
            for d in range(2,61):
                admissible=[u for u in range(d) if q*u%d==0]
                self.assertEqual(len(admissible),gcd(q,d))
                for u in admissible:
                    for b in (2,3,5,10):
                        for r in range(q):
                            self.assertEqual(u*(b*r%q)%d,b*(u*r%d)%d)
                cases+=1
        SCOPE['additive_source_target_modulus_pairs']=cases

    def test_14_fraction_normalization(self):
        cases=0
        for b in (2,3,5,10,12,16):
            for q in range(2,81):
                for r in range(q):
                    for t in (1,2,7):
                        d,x,dd,xx=fraction_normalization(b,q,r,t)
                        self.assertEqual((d,x),(dd,xx))
                        self.assertEqual(x,b*Fraction(r,q)-d)
                        cases+=1
        SCOPE['fraction_coordinate_checks']=cases

    def test_15_exact_onset_of_polynomial_rules(self):
        cases=0
        for b in (2,3,5,10,12,16):
            for q in range(2,101):
                for a in range(q):
                    for r in sorted({0,1,q//2,q-1}):
                        predicted=polynomial_rule_onset(b,q,a,r)
                        pre,cyc=orbit(b,q,a*r%q)
                        actual=len(pre) if cyc==[0] else None
                        self.assertEqual(predicted,actual)
                        cases+=1
        self.assertEqual(polynomial_rule_onset(10,178,89,1),1)
        self.assertEqual(polynomial_rule_onset(10,178,89,2),0)
        self.assertIsNone(polynomial_rule_onset(10,267,89,1))
        SCOPE['polynomial_rule_onset_state_cases_checked']=cases
        SCOPE['q178_recurrence_onset_from_one']=1

if __name__=='__main__':
    start=time.perf_counter()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(IntegratedAudit)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    SCOPE['test_methods_run']=result.testsRun
    SCOPE['test_method_failures']=len(result.failures)
    SCOPE['test_method_errors']=len(result.errors)
    SCOPE['seconds']=time.perf_counter()-start
    (ROOT/'data').mkdir(exist_ok=True)
    (ROOT/'data/integrated_test_results.json').write_text(json.dumps(SCOPE,indent=2)+'\n')
    raise SystemExit(not result.wasSuccessful())
