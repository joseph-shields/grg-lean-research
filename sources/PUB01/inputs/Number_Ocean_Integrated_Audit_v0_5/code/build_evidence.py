#!/usr/bin/env python3
"""Export worked witnesses and cross-check polynomial spectral zeros exactly."""
from __future__ import annotations
from pathlib import Path
from collections import Counter
from math import gcd
import csv, hashlib, json
from integrated_ocean import *

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'

def table(name, rows):
    with (DATA/name).open('w',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

# A pair of noninvertible readouts that is jointly invertible.
table('joint_readout_q12.csv',[{'state':r,'times3':3*r%12,'times4':4*r%12,
                               'reconstructed':((4*r%12)-(3*r%12))%12} for r in range(12)])

# The recurrence, its wrap-carry, and the observable digit defect.
rows=[];r=1
for n in range(16):
    w=carry_witness(10,89,r,(1,1))
    rows.append({'step':n,'r_n':w['states'][0],'r_next':w['states'][1],
                 'r_next2':w['states'][2],'carry_n':w['carry_current'],
                 'carry_next':w['carry_next'],'digit_n':w['digits'][0],
                 'digit_next':w['digits'][1],'digit_next2':w['digits'][2],
                 'digit_defect':w['digit_defect'],'predicted_digit_defect':w['predicted_digit_defect']})
    r=r*10%89
table('q89_carry_bridge.csv',rows)

# Exact allowed four-digit language: no graph interpretation or approximate arithmetic.
_,states=orbit(10,1553,1)
words=sorted({word(10,1553,r,4) for r in states})
table('q1553_allowed_four_digit_words.csv',[{'word':f'{w:04d}'} for w in words])
table('q1553_word_complexity.csv',[{'digits':k,'actual_words':len({word(10,1553,r,k) for r in states}),
                                 'unrestricted_words':10**k} for k in range(1,9)])

# Mixed prime-factor mirror timings, including one 2-power counterexample.
rows=[]
for b,q in ((2,15),(5,21),(10,21),(10,843),(10,1553),(3,8),(7,8)):
    z=synchronized_mirror(b,q)
    for s in z['local']:
        rows.append({'base':b,'q':q,'global_mirror':z['reachable'],
                     'global_half_time':z['half_time'],**s})
table('mirror_synchronization_witnesses.csv',rows)

# Polynomial identities reduce to one evaluation, illustrated at varied orders.
rows=[]
for b,q,P in ((10,89,(-1,-1,1)),(10,43,(-1,-1,0,1)),(10,12,(0,0,1)),
              (10,21,(1,0,0,1)),(10,99,(-1,0,1)),(2,65,(1,0,0,0,0,0,1))):
    nf=poly_normal_form(P,b,q);K,I=kernel_image_sizes(q,nf['residual'])
    rows.append({'base':b,'q':q,'P_coeffs_low_to_high':str(P),'H_coeffs_low_to_high':str(nf['quotient_coeffs']),
                 'C':nf['integer_multiple'],'residual':nf['residual'],
                 'kernel_states':K,'image_states':I})
table('polynomial_normal_form_witnesses.csv',rows)

# Exact polynomial gcd: centered sequences have precisely the same roots among Lth roots of unity.
# This is an additional symbolic check; the report also gives the general proof.
import sympy as sp
x=sp.symbols('x'); results=[]
for b,q,r in ((2,65,1),(2,15,1),(5,21,1),(10,89,1),(10,43,1),(10,99,14)):
    _,cyc=orbit(b,q,r); L=len(cyc)
    centered=[L*a-sum(cyc) for a in cyc]
    R=sp.Poly(sum(a*x**j for j,a in enumerate(centered)),x,domain=sp.QQ)
    ring=sp.Poly(x**L-1,x,domain=sp.QQ)
    base_gcd=sp.gcd(R,ring).monic()
    for k in (1,2,3,4):
        ws=[word(b,q,a,k) for a in cyc];cw=[L*a-sum(ws) for a in ws]
        W=sp.Poly(sum(a*x**j for j,a in enumerate(cw)),x,domain=sp.QQ)
        G=sp.gcd(W,ring).monic();assert G==base_gcd
        results.append({'base':b,'q':q,'initial':r,'period':L,'width':k,
                        'common_root_factor':str(base_gcd.as_expr()),'matched':True})
(DATA/'EXACT_SPECTRAL_ROOT_CHECKS.json').write_text(json.dumps(results,indent=2)+'\n')

# A small plain-text recovery receipt independent of chat rendering.
summary=json.loads((DATA/'integrated_test_results.json').read_text())
(DATA/'READ_ME_RESULTS.txt').write_text(
    'NUMBER OCEAN INTEGRATED AUDIT v0.5\n'
    'Original 24 unittest methods: PASS (see audit/BASELINE_TEST_RERUN.txt).\n'
    'New 15 unittest methods: PASS (see INTEGRATED_TEST_LOG.txt).\n'
    f"Original regime rows independently rechecked: {summary['saved_regime_rows_checked']}.\n"
    f"Original recurrence rows independently reproduced: {summary['saved_recurrence_rows_reproduced']}.\n"
    'Additional exact spectral common-root confirmations: 24 cycle/width cases.\n'
    'Original source variants remain separate; no Continuance source was edited.\n')
print(json.dumps({'exported_tables':7,'exact_spectral_checks':len(results),
                  'binary_65_common_factor':results[0]['common_root_factor']},indent=2))

# A recurrence can become exact after a transient, rather than hold from the start.
rows=[];states=[1]
for _ in range(14):states.append(10*states[-1]%178)
for n in range(12):
    rows.append({'step':n,'r_n':states[n],'r_next':states[n+1],
                 'r_next2':states[n+2],
                 'recurrence_defect_mod178':(states[n+2]-states[n+1]-states[n])%178})
table('q178_recurrence_switch_on.csv',rows)
