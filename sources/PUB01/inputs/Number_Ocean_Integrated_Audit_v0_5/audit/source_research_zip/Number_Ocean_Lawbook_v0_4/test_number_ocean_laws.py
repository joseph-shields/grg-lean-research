#!/usr/bin/env python3
"""Exact-integer, exhaustive and randomized regression checks for Number Ocean law book."""
import unittest
from itertools import product
from math import gcd
from fractions import Fraction
from number_ocean_laws import *

class TestLawBook(unittest.TestCase):
    def test_division_and_concatenation(self):
        for b in range(2,9):
            for q in range(2,111):
                for r in range(q):
                    w,t=division(b,q,r)
                    self.assertEqual(b*r,q*w+t)
                    self.assertTrue(0<=w<b and 0<=t<q)
                    w1,t1=division(b,q,r,2)
                    self.assertEqual(w1,b*w+word(b,q,t))
                    self.assertEqual(t1,step(b,q,t))
    def test_composition(self):
        for b,q,r in product(range(2,8),range(2,47),range(0,47)):
            if r>=q:continue
            for k,l in [(1,2),(2,1),(2,3)]:
                a,t=division(b,q,r,k)
                c,s=division(b,q,t,l)
                d,v=division(b,q,r,k+l)
                self.assertEqual((d,v),(a*b**l+c,s))
    def test_mirror_exception(self):
        for b in range(2,11):
            for q in range(2,101):
                for r in range(1,q):
                    for k in [1,2]:
                        B=b**k
                        self.assertEqual(word(b,q,r,k)+word(b,q,q-r,k), B-1+int((B*r)%q==0))
                        self.assertEqual(step(b,q,q-r,k),(-step(b,q,r,k))%q)
    def test_all_bin_counts(self):
        for b in range(2,7):
            for q in range(2,80):
                for k in [1,2]:
                    B=b**k
                    count=Counter(word(b,q,r,k) for r in range(q))
                    self.assertEqual(sum(count.values()),q)
                    for w in range(B):self.assertEqual(count[w],bin_size(b,q,k,w))
    def test_image_merge_absorption(self):
        for b in range(2,13):
            for q in range(2,101):
                a=absorb(b,q)
                for n in range(0,7):
                    image={pow(b,n,q)*r%q for r in range(q)}
                    self.assertEqual(len(image),image_size(b,q,n))
                image={pow(b,a['global_transient'],q)*r%q for r in range(q)}
                self.assertEqual(len(image),a['core'])
                for r in range(q):
                    pre,cyc=orbit(b,q,r)
                    self.assertEqual(len(pre),transient_state(b,q,r))
    def test_cycle_shell(self):
        for b in range(2,12):
            for q in range(2,90):
                if gcd(b,q)!=1:continue
                rows=shell_census(b,q)
                self.assertEqual(sum(row['states'] for row in rows),q)
                self.assertEqual(sum(row['cycle_count'] for row in rows),len(all_orbits(b,q)))
                for row in rows:
                    m=row['reduced_denominator']
                    self.assertEqual(row['states'],sum(gcd(r,q)==q//m for r in range(q)))
    def test_cycle_mirror(self):
        for b in range(2,13):
            for q in range(3,95):
                if gcd(b,q)!=1:continue
                pre,cyc=orbit(b,q,1)
                self.assertFalse(pre)
                self.assertEqual(q-1 in cyc,mirror_class(b,q)=='mirror_in_orbit')
    def test_base_commutation_and_digit_carries(self):
        for a in range(2,10):
            for b in range(2,12):
                for q in range(2,69):
                    for r in range(q):
                        d=base_square(a,b,q,r)
                        self.assertEqual(d['left_word'],d['right_word'])
                        self.assertEqual(d['left_state'],d['right_state'])
                        self.assertEqual(d['left_word'],a*b*r//q)
                        self.assertEqual(d['left_state'],a*b*r%q)
    def test_additive_carry(self):
        for b in range(2,10):
            for q in range(2,62):
                for r in range(q):
                    for s in range(q):
                        v=addition_carry(b,q,r,s)
                        self.assertEqual(v['combined_word'],v['computed_word'])
                        self.assertEqual(v['new_state'],v['computed_state'])
    def test_cross_denominator_invariance(self):
        for b in range(2,13):
            for q in range(2,51):
                for r in range(q):
                    for t in [1,2,3,7]:
                        a,s,a2,s2=embed(b,q,r,t,2)
                        self.assertEqual(a,a2)
                        self.assertEqual(s*t,s2)
    def test_quotient_factor_projection(self):
        for b in range(2,13):
            for q in range(2,72):
                for d in range(2,q+1):
                    if q%d:continue
                    for r in range(q):
                        self.assertEqual(step(b,q,r)%d,step(b,d,r%d))
    def test_neighborhood_laws(self):
        for B in [4,8,10,100,256]:
            for h in range(1, min(9,B)):
                for q in (B-h,B+h):
                    for r in range(1,q):
                        if q==B-h:
                            self.assertEqual(B*r//q,r+(h*r)//q)
                            self.assertEqual(B*r%q,(h*r)%q)
                        else:
                            self.assertEqual(B*r//q,r-ceil_div(h*r,q))
                            self.assertEqual(B*r%q,(-h*r)%q)
    def test_resonance(self):
        for b in range(2,13):
            for m in range(1,6):
                B=b**m
                for q in range(2, min(B+2,300)):
                    if (B-1)%q==0:
                        self.assertTrue(all(step(b,q,r,m)==r for r in range(q)))
                    if (B+1)%q==0:
                        self.assertTrue(all(step(b,q,r,m)==(-r)%q for r in range(q)))
    def test_base_shear_and_cycle_preservation(self):
        for b in range(2,11):
            for q in range(2,51):
                for r in range(q):
                    for t in [0,1,3]:
                        for k in [1,2]:
                            o=base_congruence_shear(b,q,r,t,k)
                            self.assertEqual(o['changed_next'],o['next'])
                            self.assertEqual(o['changed_word'],o['predicted_changed_word'])
    def test_affine_centralizer(self):
        for b in range(2,13):
            for q in range(2,64):
                shifts=fixed_point_shifts(b,q)
                self.assertEqual(len(shifts),gcd(q,b-1))
                for u in range(q):
                    for v in range(q):
                        # Only check if invertible u for group counts, but commuting iff condition always.
                        observed=all(((u*b*r+v)-(b*(u*r+v)))%q==0 for r in [0,1,q-1])
                        self.assertEqual(observed,affine_commutes(b,q,u,v))
                self.assertEqual(affine_automorphism_count(b,q),
                    sum(gcd(u,q)==1 for u in range(q))*len(shifts))
    def test_base_power_decimation(self):
        for b in [2,3,5,10]:
            for q in range(2,100):
                if gcd(b,q)!=1:continue
                for h in range(1,7):
                    o=power_decimation(b,q,1,h)
                    self.assertEqual(o['grouped_period'],o['predicted_period'])

    def test_unimodular_and_cross_determinant(self):
        matrices=[(1,1,0,1),(0,1,1,0),(-1,1,0,1),(2,1,1,1),(3,2,1,1)]
        for a,b,c,d in matrices:
            self.assertEqual(abs(a*d-b*c),1)
            for p in range(1,30):
                for q in range(1,30):
                    if c*p+d*q==0:continue
                    x=unimodular_transport(p,q,a,b,c,d)
                    self.assertEqual(x['initial_gcd'],x['transformed_gcd'])
            for p,q,u,v in [(2,7,3,10),(3,8,5,13),(7,11,8,13)]:
                A=a*p+b*q;B=c*p+d*q; C=a*u+b*v;D=c*u+d*v
                self.assertEqual(A*D-B*C,(a*d-b*c)*(p*v-q*u))
    def test_continued_fraction(self):
        for q in range(1,160):
            for p in range(0,160):
                self.assertEqual(cf_convergent(cf_rational(p,q)),Fraction(p,q))
    def test_all_consecutive_word_merging(self):
        for b in range(2,7):
            for q in range(2,66):
                for r in range(q):
                    for k in [1,2]:
                        u,v=readout_transition(b,q,r,k)
                        self.assertEqual(u*b**k+v,word(b,q,r,2*k))
    def test_polynomial_recurrence(self):
        from itertools import product
        for b in range(2,12):
            for d in range(2,5):
                for coeffs in product([0,1],repeat=d):
                    for q in range(2,71):
                        want=polynomial_resonance(b,q,coeffs)
                        # If and only if holds for every possible initial state, because r=1 included.
                        all_good=all(recurrence_at(b,q,r,coeffs,n)['lhs']==recurrence_at(b,q,r,coeffs,n)['rhs']
                                     for n in [0,1,2] for r in [0,1,min(q-1,3)])
                        self.assertEqual(all_good,want)
    def test_copy_projection(self):
        for b in [2,3,5,10]:
            for lam in range(0,5):
                for q in range(2,120):
                    good=(b*b-lam*b-1)%q==0
                    for a,f in [(0,0),(1,1),(0,1),(1,0),(q-1,3)]:
                        z=copy_projection(b,q,lam,a,f)
                        if good:self.assertEqual(z['discrepancy_mod_q'],0)
                    # necessity if holds for all pairs: f=1 suffices
                    self.assertEqual(copy_projection(b,q,lam,0,1)['discrepancy_mod_q']==0,good)

    def test_debruijn_family(self):
        for b,m in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3)]:
            db=debruijn_fraction(b,m)
            self.assertTrue(db['debruijn_verified'])
            self.assertEqual(db['cycle_length'],b**m)
    def test_digit_mirror_balance(self):
        for b,q in [(2,65),(5,21),(10,1553),(2,15),(10,27)]:
            x=digit_balance(b,q,1)
            if x['internal_mirror_halfturn']:
                self.assertTrue(x['symmetrical_histogram'])
                self.assertTrue(x['antisymmetric_centered'])
                self.assertAlmostEqual(x['mean'],(b-1)/2)
        self.assertFalse(digit_balance(2,15,1)['internal_mirror_halfturn'])
    def test_all_possible_periodic_word_to_fraction(self):
        for b in range(2,7):
            for k in range(1,5):
                for W in range(1,min(b**k-2,300)+1):
                    # All W/(b^k-1) have exact repeated block W (perhaps shorter fundamental period).
                    f=Fraction(W,b**k-1)
                    r=f.numerator;q=f.denominator
                    self.assertEqual(word(b,q,r,k),W)
                    self.assertEqual(step(b,q,r,k),r)

if __name__=='__main__':unittest.main(verbosity=2)
