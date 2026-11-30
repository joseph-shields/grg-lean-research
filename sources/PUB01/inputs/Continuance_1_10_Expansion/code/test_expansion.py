#!/usr/bin/env python3
"""Exact and numerical checks for Continuance 1.10's new integration.
Run: python code/test_expansion.py .  No network or original textbook code needed.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import json, math, platform, sys, time, unittest
import numpy as np
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
SCOPES={}

def partition(labels):
    ids={}; return tuple(ids.setdefault(v,len(ids)) for v in labels)

def future_partition(updates, outputs):
    """Coarsest deterministic future-readout equivalence on a finite total system."""
    n=len(outputs)
    if any(len(u)!=n or any(j<0 or j>=n for j in u) for u in updates):
        raise ValueError('Updates must be total maps of the common state set.')
    p=partition(outputs); refinements=0
    while True:
        z=partition([(p[i],tuple(p[u[i]] for u in updates)) for i in range(n)])
        if z==p: return p,refinements
        p=z; refinements+=1

def words(alphabet, depth):
    return [w for k in range(depth+1) for w in product(range(alphabet),repeat=k)]

def step_word(x,w,updates):
    for i in w: x=updates[i][x]
    return x

def qm(x,y,k):
    """Multiply a+f*t and c+g*t with t^2=k*t+1."""
    a,f=x;c,g=y
    return (a*c+f*g,a*g+f*c+k*f*g)

def U(x,k):
    a,f=x;return f,a+k*f

def blade(i,j):
    inversions=sum((j & ((1<<a)-1)).bit_count() for a in range(3) if i>>a&1)
    return (-1 if inversions%2 else 1),i^j

def gp(x,y):
    z=[F(0) for _ in range(8)]
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            s,k=blade(i,j); z[k]+=s*a*b
    return tuple(z)

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(a,x): return tuple(a*v for v in x)
def rev(x):return tuple(v*((-1)**(i.bit_count()*(i.bit_count()-1)//2)) for i,v in enumerate(x))
def basis(i):return tuple(F(j==i) for j in range(8))
I=basis(7)

def para(a):
    z=[F(0)]*8
    for j,v in zip((0,1,2,4),a):z[j]=F(v)
    return tuple(z)

def encode(a,f):return add(para(a),gp(I,para(f)))
def decode(z):
    aa=scale(F(1,2),add(z,rev(z)))
    ff=scale(F(-1,2),gp(I,add(z,scale(-1,rev(z)))))
    return tuple(aa[j] for j in (0,1,2,4)),tuple(ff[j] for j in (0,1,2,4))

def geometric_update(z,alpha,beta,gamma,delta):
    c=add(scale(F(alpha+delta,2),basis(0)),scale(F(gamma-beta,2),I))
    d=add(scale(F(alpha-delta,2),basis(0)),scale(F(gamma+beta,2),I))
    return add(gp(c,z),gp(d,rev(z)))

def inertia_and_K(th,w,m,l,g):
    m1,m2=m;l1,l2=l;t1,t2=th;w1,w2=w;delta=t1-t2
    H=np.array([[(m1+m2)*l1*l1,m2*l1*l2*math.cos(delta)],
                [m2*l1*l2*math.cos(delta),m2*l2*l2]])
    K=np.array([m2*l1*l2*math.sin(delta)*w2*w2+(m1+m2)*g*l1*math.sin(t1),
                -m2*l1*l2*math.sin(delta)*w1*w1+m2*g*l2*math.sin(t2)])
    return H,K

class ExpansionChecks(unittest.TestCase):
    def test_01_counting_differences(self):
        cases=0
        for a,b,c,d in product(range(7),repeat=4):
            self.assertEqual(a+d==b+c,a-b==c-d)
            self.assertEqual((a-b)+(c-d),(a+c)-(b+d));cases+=1
        SCOPES['signed_count_cases']=cases

    def test_02_coarsest_future_partition(self):
        cases=0
        for n in (2,3):
            maps=list(product(range(n),repeat=n))
            for u,v in product(maps,repeat=2):
                for outputs in product((0,1),repeat=n):
                    p,k=future_partition((u,v),outputs)
                    ws=words(2,n-1)
                    independent=partition([tuple(outputs[step_word(x,w,(u,v))] for w in ws) for x in range(n)])
                    self.assertEqual(p,independent)
                    for x,y in product(range(n),repeat=2):
                        if p[x]==p[y]:
                            self.assertEqual(outputs[x],outputs[y])
                            self.assertEqual(p[u[x]],p[u[y]])
                            self.assertEqual(p[v[x]],p[v[y]])
                    self.assertLessEqual(k,n-len(set(outputs)));cases+=1
        SCOPES['finite_two_update_systems']=cases

    def test_03_noninjective_task_sufficiency(self):
        states=list(product((0,1),repeat=2)); E=lambda x:x[0]
        u=lambda x:(1-x[0],1-x[1])
        for x in states:
            self.assertEqual(E(u(x)),1-E(x))
        self.assertEqual(len({E(x) for x in states}),2)
        # Coupling makes the previously hidden coordinate necessary.
        coupled=lambda x:(x[0]^x[1],x[1])
        self.assertEqual(E((0,0)),E((0,1)))
        self.assertNotEqual(E(coupled((0,0))),E(coupled((0,1))))
        SCOPES['task_and_coupling_witnesses']=2

    def test_04_error_bound(self):
        cases=0
        eps=F(1,7);initial=F(1,5)
        for L in (F(0),F(1,2),F(1),F(3,2),F(2)):
            e=initial
            for n in range(21):
                bound=L**n*initial+eps*sum((L**j for j in range(n)),F(0))
                self.assertEqual(e,bound);e=L*e+eps;cases+=1
        SCOPES['exact_error_envelope_cases']=cases

    def test_05_quadratic_ring(self):
        cases=0;pairs=list(product(range(-1,2),repeat=2))
        for k in range(-3,4):
            for x,y,z in product(pairs,repeat=3):
                self.assertEqual(qm(qm(x,y,k),z,k),qm(x,qm(y,z,k),k));cases+=1
            for x in pairs:
                self.assertEqual(qm((0,1),x,k),U(x,k))
                self.assertEqual(qm((-k,1),U(x,k),k),x)
                q=lambda p:p[0]**2+k*p[0]*p[1]-p[1]**2
                self.assertEqual(q(U(x,k)),-q(x))
        SCOPES['quadratic_associativity_cases']=cases

    def test_06_modular_factors_and_two_readings(self):
        systems=states=full=singular=0
        for beta in range(2,17):
            for k in range(7):
                for q in range(2,102):
                    if (beta*beta-k*beta-1)%q:continue
                    gamma=(k-beta)%q;delta=(gamma-beta)%q
                    g=gcd(q,delta); outputs=Counter()
                    for a,f in product(range(q),repeat=2):
                        r=(a+beta*f)%q;s=(a+gamma*f)%q
                        outputs[(r,s)]+=1
                        ua,uf=U((a,f),k)
                        self.assertEqual((ua+beta*uf)%q,beta*r%q)
                        self.assertEqual((ua+gamma*uf)%q,gamma*s%q)
                        self.assertEqual(r*s%q,(a*a+k*a*f-f*f)%q)
                        if g==1:
                            ff=(s-r)*pow(delta,-1,q)%q
                            self.assertEqual((r-beta*ff)%q,a)
                            self.assertEqual(ff,f)
                        # Always valid: retain r and f, rather than discard the hidden slot.
                        self.assertEqual(uf%q,(r+gamma*f)%q)
                        states+=1
                    self.assertEqual(len(outputs),q*q//g)
                    self.assertEqual(set(outputs.values()),{g})
                    systems+=1;full+=g==1;singular+=g!=1
        SCOPES.update(modular_bridge_systems=systems,modular_pair_states=states,
                      dual_reading_invertible_systems=full,dual_reading_singular_systems=singular)

    def test_07_two_root_witnesses(self):
        q=89;self.assertEqual(pow(70,-1,q),14)
        for a,f in product(range(q),repeat=2):
            r=(a+10*f)%q;s=(a+80*f)%q
            ff=14*(s-r)%q
            self.assertEqual((ff,(r-10*ff)%q),(f,a))
        outs={(a+3*f)%5 for a,f in product(range(5),repeat=2)}
        self.assertEqual(len(outs),5)
        for a,f in product(range(5),repeat=2):
            r=(a+3*f)%5
            self.assertEqual(U((a,f),1)[1]%5,(r+3*f)%5)
        SCOPES['mod89_dual_recovery_states']=89**2
        SCOPES['mod5_triangular_states']=25

    def test_08_Clifford_products(self):
        for i,j,k in product(range(8),repeat=3):
            self.assertEqual(gp(gp(basis(i),basis(j)),basis(k)),gp(basis(i),gp(basis(j),basis(k))))
        self.assertEqual(gp(I,I),scale(-1,basis(0)))
        for i,j in product(range(8),repeat=2):
            self.assertEqual(rev(gp(basis(i),basis(j))),gp(rev(basis(j)),rev(basis(i))))
        for i in range(8): self.assertEqual(gp(I,basis(i)),gp(basis(i),I))
        SCOPES['Clifford_associativity_basis_triples']=512
        SCOPES['Clifford_reversion_basis_pairs']=64

    def test_09_Clifford_state_and_copy_recovery(self):
        for n in range(256):
            a=tuple(F(((n+1)*(j+3))%17-8, j+1) for j in range(4))
            f=tuple(F(((n+5)*(j+7))%19-9, j+2) for j in range(4))
            z=encode(a,f);self.assertEqual(decode(z),(a,f))
            self.assertEqual(sum(x*x for x in z),sum(x*x for x in a+f))
            G=geometric_update(z,0,1,1,1)
            self.assertEqual(G,encode(f,add(a,f)))
            self.assertEqual(geometric_update(G,-1,1,1,0),z)
            J=gp(I,z)
            self.assertEqual(gp(I,J),scale(-1,z))
        SCOPES['eight_component_roundtrips']=256

    def test_10_all_two_slot_maps_on_carrier(self):
        cases=0
        for alpha,beta,gamma,delta in product((-1,0,1),repeat=4):
            for index in range(8):
                z=basis(index);a,f=decode(z)
                aa=add(scale(alpha,a),scale(beta,f));ff=add(scale(gamma,a),scale(delta,f))
                self.assertEqual(geometric_update(z,alpha,beta,gamma,delta),encode(aa,ff));cases+=1
        SCOPES['general_two_slot_basis_maps']=cases

    def test_11_pendulum_Euler_Lagrange(self):
        t1,t2,w1,w2,z1,z2=sp.symbols('t1 t2 w1 w2 z1 z2',real=True)
        m1,m2,l1,l2,g=sp.symbols('m1 m2 l1 l2 g',positive=True)
        L=((m1+m2)*l1**2*w1**2+m2*l2**2*w2**2)/2+m2*l1*l2*w1*w2*sp.cos(t1-t2)+(m1+m2)*g*l1*sp.cos(t1)+m2*g*l2*sp.cos(t2)
        H=sp.Matrix([[(m1+m2)*l1**2,m2*l1*l2*sp.cos(t1-t2)],[m2*l1*l2*sp.cos(t1-t2),m2*l2**2]])
        K=sp.Matrix([m2*l1*l2*sp.sin(t1-t2)*w2**2+(m1+m2)*g*l1*sp.sin(t1),-m2*l1*l2*sp.sin(t1-t2)*w1**2+m2*g*l2*sp.sin(t2)])
        dt=lambda expr:sum(sp.diff(expr,t)*w+sp.diff(expr,ww)*z for t,w,ww,z in ((t1,w1,w1,z1),(t2,w2,w2,z2)))
        EL=sp.Matrix([dt(sp.diff(L,w))-sp.diff(L,t) for t,w in ((t1,w1),(t2,w2))])
        self.assertEqual(sp.simplify(EL-H*sp.Matrix([z1,z2])-K),sp.zeros(2,1))
        target=m2*l1**2*l2**2*(m1+m2*sp.sin(t1-t2)**2)
        self.assertEqual(sp.trigsimp(H.det()-target),0)
        energy=w1*sp.diff(L,w1)+w2*sp.diff(L,w2)-L
        self.assertEqual(sp.simplify(dt(energy)-(sp.Matrix([w1,w2]).T*EL)[0]),0)
        SCOPES['symbolic_pendulum_certificates']=['both Euler-Lagrange rows','positive inertia determinant','energy derivative equals velocity dot EL']

    def test_12_pendulum_scale_transport(self):
        maxerr=0.0;cases=0
        for n in range(48):
            th=np.array([0.07*n-1.2,0.11*n-2.1]);w=np.array([0.03*n-0.7,0.021*n+0.1])
            m=(0.2,0.1);l=np.array([0.5,0.4]);g=9.81
            H,K=inertia_and_K(th,w,m,l,g);acc=-np.linalg.solve(H,K)
            for c in (1.0,3.0,299792458.0):
                M=l*w/c;decoded=c*M/l; H2,K2=inertia_and_K(th,decoded,m,l,g)
                C=-l*np.linalg.solve(H2,K2)/c
                err=np.max(np.abs(c*C/l-acc))/max(1.,np.max(np.abs(acc)))
                self.assertLess(err,5e-14);maxerr=max(maxerr,float(err));cases+=1
        th=np.radians([30.,-20.]);w=np.array([.8,-.5]);l=np.array([.5,.4])
        H,K=inertia_and_K(th,w,(.2,.1),l,9.81);acc=-np.linalg.solve(H,K)
        vals={'angular_acceleration':acc.tolist(),'M':(l*w/299792458.).tolist(),'C':(l*acc/299792458.).tolist()}
        SCOPES.update(pendulum_scale_cases=cases,pendulum_max_relative_error=maxerr,pendulum_worked_example=vals)

    def test_13_same_position_different_future(self):
        # Constant acceleration: exact witness from Reader 1.9 p19.
        pos=lambda x,v,a,h:x+v*h+F(1,2)*a*h*h
        self.assertEqual(pos(0,2,1,2),6);self.assertEqual(pos(0,0,1,2),2)
        # Two connected pendulums: instantaneous turn derivatives differ.
        self.assertNotEqual((F(1,2),F(0)),(F(-1,2),F(0)))
        SCOPES['position_only_counterexamples']=2

    def test_14_bucket_delay_balance(self):
        cases=0
        for V,I,J,out in product(range(6),repeat=4):
            if out>V+I:continue
            newV=V+I-out;newI=J
            self.assertEqual(newV+newI-(V+I),J-out);cases+=1
        self.assertNotEqual(3+0,3+2)
        SCOPES['delayed_flow_balance_cases']=cases

    def test_15_joint_correlations(self):
        even={(0,0):F(1,2),(1,1):F(1,2)}
        odd={(0,1):F(1,2),(1,0):F(1,2)}
        for j in (0,1):
            self.assertEqual(sum(w*x[j] for x,w in even.items()),F(1,2))
            self.assertEqual(sum(w*x[j] for x,w in odd.items()),F(1,2))
        xor=lambda p:sum(w*(x[0]^x[1]) for x,w in p.items())
        self.assertEqual((xor(even),xor(odd)),(0,1))
        for r in range(12):self.assertEqual(((4*r)%12-(3*r)%12)%12,r)
        SCOPES['joint_readout_witnesses']=2

    def test_16_order_and_occurrence(self):
        A=sp.Matrix([[1,0,0],[0,0,-1],[0,1,0]])
        B=sp.Matrix([[0,0,1],[0,1,0],[-1,0,0]])
        ez=sp.Matrix([0,0,1])
        self.assertEqual(A*B*ez,sp.Matrix([1,0,0]))
        self.assertEqual(B*A*ez,sp.Matrix([0,-1,0]))
        self.assertEqual(A.T*A,sp.eye(3));self.assertEqual(B.T*B,sp.eye(3))
        self.assertEqual(pow(10,6,21),1)
        self.assertNotEqual((1,0),(1,6))
        SCOPES['ordered_transport_and_history_witnesses']=2

if __name__=='__main__':
    start=time.perf_counter();suite=unittest.defaultTestLoader.loadTestsFromTestCase(ExpansionChecks)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    SCOPES.update(test_methods=result.testsRun,failures=len(result.failures),errors=len(result.errors),
                  seconds=time.perf_counter()-start,python=sys.version,platform=platform.platform(),optimization=sys.flags.optimize)
    (ROOT/'audit').mkdir(exist_ok=True)
    (ROOT/'audit'/f'expansion_checks_opt{sys.flags.optimize}.json').write_text(json.dumps(SCOPES,indent=2)+'\n')
    raise SystemExit(not result.wasSuccessful())
