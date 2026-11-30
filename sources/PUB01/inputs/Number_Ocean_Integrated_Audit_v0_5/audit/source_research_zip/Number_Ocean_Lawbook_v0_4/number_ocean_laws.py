#!/usr/bin/env python3
"""Number Ocean: arithmetic transformations, fraction geometry and complete-state classifications.

Pure integer proofs are documented in NUMBER_OCEAN_LAWBOOK_v0_4.md.
Run: python number_ocean_laws.py ; python -m unittest test_number_ocean_laws.py -v
Nothing here presupposes a preferred constant or numeral base.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from typing import Iterable
import csv, json

BASE_DIR=Path(__file__).resolve().parent
DATA=BASE_DIR/'data'
FIGS=BASE_DIR/'figures'


def ceil_div(n:int,d:int)->int:
    return -(-n//d)


def division(b:int,q:int,r:int,k:int=1)->tuple[int,int]:
    """k-digit word as a nonnegative integer, and next remainder."""
    if b<2 or q<2 or not 0<=r<q or k<1:
        raise ValueError('b>=2, q>=2, 0<=r<q, k>=1 required')
    return divmod((b**k)*r,q)


def word(b:int,q:int,r:int,k:int=1)->int:
    return division(b,q,r,k)[0]


def step(b:int,q:int,r:int,k:int=1)->int:
    return division(b,q,r,k)[1]


def orbit(b:int,q:int,r:int=1,k:int=1)->tuple[list[int],list[int]]:
    seen={}; states=[]
    while r not in seen:
        seen[r]=len(states); states.append(r)
        r=step(b,q,r,k)
    ix=seen[r]
    return states[:ix],states[ix:]


def order(b:int,m:int)->int:
    if m==1:return 1
    if gcd(b,m)!=1:raise ValueError('order requires coprime arguments')
    t=1; r=b%m
    while r!=1:
        r=r*b%m;t+=1
    return t


def euler_phi(n:int)->int:
    result=n;d=2
    while d*d<=n:
        if n%d==0:
            while n%d==0:n//=d
            result=result//d*(d-1)
        d+=1
    if n>1: result=result//n*(n-1)
    return result


def factor(n:int)->dict[int,int]:
    ans={};t=2
    while t*t<=n:
        while n%t==0:
            ans[t]=ans.get(t,0)+1;n//=t
        t+=1
    if n>1:ans[n]=ans.get(n,0)+1
    return ans


def image_size(b:int,q:int,n:int)->int:
    return q//gcd(q,b**n)


def absorb(b:int,q:int)->dict:
    fp=factor(q); fb=factor(b);smooth=1; depth=0
    for p,a in fp.items():
        if p in fb:
            smooth*=p**a
            depth=max(depth,ceil_div(a,fb[p]))
    core=q//smooth
    return {'q':q,'smooth':smooth,'core':core,'global_transient':depth,
            'eventual_image_states':core,'fraction_remainder_surviving':f'{core}/{q}'}


def transient_state(b:int,q:int,r:int)->int:
    """Exact time at which the orbit enters a cycle."""
    if not 0<=r<q:raise ValueError
    fb=factor(b); fp=factor(q)
    result=0
    for p,a in fp.items():
        if p in fb:
            rem=r; v=0
            while v<a and rem%p==0:
                rem//=p; v+=1
            result=max(result,ceil_div(a-v,fb[p]))
    return result


def shell_census(b:int,q:int)->list[dict]:
    if gcd(b,q)!=1:raise ValueError('requires unit base')
    rows=[]
    for m in range(1,q+1):
        if q%m:continue
        count=euler_phi(m); length=order(b,m) if m>1 else 1
        rows.append({'reduced_denominator':m,'states':count,'cycle_length':length,
                     'cycle_count':count//length})
    return rows


def mirror_class(b:int,m:int)->str:
    if gcd(b,m)!=1 or m<3: return 'excluded'
    L=order(b,m)
    if L%2:return 'odd_order_external'
    if pow(b,L//2,m)==m-1:return 'mirror_in_orbit'
    return 'even_order_external'


def bin_size(b:int,q:int,k:int,w:int)->int:
    B=b**k
    if not 0<=w<B:raise ValueError
    return ceil_div((w+1)*q,B)-ceil_div(w*q,B)


def orbit_recovery_width(b:int,q:int,states:Iterable[int])->int:
    states=list(states)
    if not states: return 0
    k=1
    while len({word(b,q,r,k) for r in states})!=len(states):
        k+=1
        if k>ceil_log(q,b)+2:raise RuntimeError('unexpected recovery bound')
    return k


def ceil_log(q:int,b:int)->int:
    k=0;t=1
    while t<q: t*=b;k+=1
    return k


def readout_transition(b:int,q:int,r:int,k:int=1)->tuple[int,int]:
    u,r1=division(b,q,r,k)
    v,_=division(b,q,r1,k)
    return u,v


def word_graph(b:int,q:int,initial:int,k:int=1)->dict:
    pre,cyc=orbit(b,q,initial)
    edges=Counter(readout_transition(b,q,r,k) for r in cyc)
    outs=defaultdict(set)
    for (u,v),c in edges.items():outs[u].add(v)
    return {'prefix':len(pre),'cycle':len(cyc),'word_count':len(outs),
            'edge_count':len(edges),'branching_count':sum(len(v)>1 for v in outs.values()),
            'max_outdegree':max(map(len,outs.values()),default=0),'max_edge_multiplicity':max(edges.values(),default=0)}


def embed(b:int,q:int,r:int,t:int,k:int=1)->tuple[int,int,int,int]:
    """(original word,next, lifted word,next), to certify denom scaling."""
    if t<1:raise ValueError
    a,s=division(b,q,r,k)
    a2,s2=division(b,t*q,t*r,k)
    return a,s,a2,s2


def addition_carry(b:int,q:int,r:int,s:int,k:int=1)->dict:
    B=b**k
    wrap=(r+s)//q
    v=(r+s)%q
    wr,rr=division(b,q,r,k);ws,rs=division(b,q,s,k)
    follow_carry=(rr+rs)//q
    return {'combined_word':word(b,q,v,k),'computed_word':wr+ws-B*wrap+follow_carry,
            'new_state':step(b,q,v,k),'computed_state':(rr+rs)%q,
            'source_wrap':wrap,'output_carry':follow_carry}


def base_square(a:int,b:int,q:int,r:int)->dict:
    """Different paths through two base readouts, equal composite quotient and final state."""
    db,tb=division(b,q,r)
    da_after,finish1=division(a,q,tb)
    da,ta=division(a,q,r)
    db_after,finish2=division(b,q,ta)
    return {'left_word':a*db+da_after,'right_word':b*da+db_after,
            'left_state':finish1,'right_state':finish2,
            'left_intermediate':tb,'right_intermediate':ta,
            'left_symbols':(db,da_after),'right_symbols':(da,db_after)}



def base_congruence_shear(b:int,q:int,r:int,t:int,k:int=1)->dict:
    """Base b' = b+t*q: same retained transition, affine word shift."""
    other=b+t*q
    if other<2:raise ValueError('transformed base must >=2')
    wa,ra=division(b,q,r,k)
    wb,rb=division(other,q,r,k)
    corr=(other**k-b**k)//q
    return {'base':b,'changed_base':other,'word':wa,'changed_word':wb,
            'predicted_changed_word':wa+corr*r,'next':ra,'changed_next':rb,
            'word_shear_coefficient':corr}


def affine_automorphism_count(b:int,q:int)->int:
    """Number of affine maps r->ur+v commuting with T_b, u invertible mod q."""
    return euler_phi(q)*gcd(q,b-1)


def affine_commutes(b:int,q:int,u:int,v:int)->bool:
    """Algebraic condition (holds without requiring u a unit)."""
    return ((b-1)*v)%q==0


def power_decimation(b:int,q:int,r:int,h:int)->dict:
    """A base-b state cycle under grouping h digits into one base-b**h digit."""
    if h<1:raise ValueError
    pre,cyc=orbit(b,q,r)
    if pre:raise ValueError('state must begin on cycle')
    L=len(cyc)
    from math import gcd as gg
    _,decimated=orbit(b**h,q,r)
    return {'original_period':L,'grouped_period':len(decimated),
            'predicted_period':L//gg(L,h),'number_of_subcycles':gg(L,h),
            'h':h,'original_base':b,'grouped_base':b**h}


def fixed_point_shifts(b:int,q:int)->list[int]:
    """All translations v for which r -> r+v commutes with T_b."""
    return [v for v in range(q) if ((b-1)*v)%q==0]


def unimodular_transport(p:int,q:int,a:int,b:int,c:int,d:int)->dict:
    det=a*d-b*c
    if abs(det)!=1:raise ValueError('matrix must be unimodular')
    x=a*p+b*q; y=c*p+d*q
    if not y:raise ZeroDivisionError
    return {'before':(p,q),'after':(x,y),'det':det,
            'initial_gcd':gcd(p,q),'transformed_gcd':gcd(x,y)}



def polynomial_resonance(b:int,q:int,coeffs:tuple[int,...])->bool:
    """Whether q divides b^degree - sum(c_j*b^j)."""
    d=len(coeffs)
    return (b**d-sum(c*(b**j) for j,c in enumerate(coeffs)))%q==0


def recurrence_at(b:int,q:int,r:int,coeffs:tuple[int,...],n:int=0)->dict:
    """Remainder sequence obeys a low-coefficient polynomial recurrence iff resonance holds."""
    d=len(coeffs)
    values=[pow(b,n+j,q)*r%q for j in range(d+1)]
    return {'lhs':values[d],'rhs':sum(c*values[j] for j,c in enumerate(coeffs))%q,
            'resonance':polynomial_resonance(b,q,coeffs),'terms':values}


def copy_projection(b:int,q:int,lam:int,a:int,f:int)->dict:
    """Intertwining from U_lambda(a,f)=(f,a+lambda*f) via Pi_b(a,f)=a+b*f mod q."""
    left=(f+b*(a+lam*f))%q
    right=(b*(a+b*f))%q
    return {'factor_condition':(b*b-lam*b-1)%q==0,
            'left_project_then':left,'right_then_project':right,
            'discrepancy_mod_q':(left-right)%q}


def resonance_survey()->list[dict]:
    """All {0,1} recurrence patterns degree 2..5 for bases 2,3,5,10; factors <=600."""
    from itertools import product
    rows=[]
    for b in [2,3,5,10]:
        for d in range(2,6):
            for c in product([0,1],repeat=d):
                if not any(c):continue
                V=b**d-sum(cj*b**j for j,cj in enumerate(c))
                if V<=1:continue
                factors=[q for q in range(2,min(600,V)+1) if V%q==0]
                for q in factors:
                    rows.append({'base':b,'degree':d,'coeffs_low_to_high':''.join(map(str,c)),
                                 'resonance_value':V,'modulus':q,'factors':str(factor(V))})
    return rows


def cf_rational(p:int,q:int)->list[int]:
    if q<=0 or p<0:raise ValueError
    terms=[]
    while q:
        a,p,q=p//q,q,p%q
        terms.append(a)
    return terms


def cf_convergent(terms:list[int])->Fraction:
    if not terms:raise ValueError
    p0,p1=0,1;q0,q1=1,0
    for a in terms:
        p0,p1=p1,a*p1+p0
        q0,q1=q1,a*q1+q0
    return Fraction(p1,q1)


def periodic_digits(b:int,q:int,r:int)->dict:
    prefix,cyc=orbit(b,q,r)
    prefix_digits=[word(b,q,s) for s in prefix]
    cycle_digits=[word(b,q,s) for s in cyc]
    return {'prefix':prefix_digits,'cycle':cycle_digits,
            'period':len(cycle_digits),'states_in_cycle':cyc}


def debruijn_symbols(b:int,m:int)->list[int]:
    """FKM lexicographically least de Bruijn sequence; Eulerian-cycle construction."""
    if b<2 or m<1:raise ValueError
    a=[0]*(b*m+2);out=[]
    def db(t:int,p:int):
        if t>m:
            if m%p==0:out.extend(a[1:p+1])
        else:
            a[t]=a[t-p]; db(t+1,p)
            for j in range(a[t-p]+1,b):
                a[t]=j;db(t+1,t)
    db(1,1)
    assert len(out)==b**m
    return out


def debruijn_fraction(b:int,m:int)->dict:
    seq=debruijn_symbols(b,m); k=len(seq)
    r=0
    for d in seq:r=b*r+d
    q=b**k-1
    g=gcd(r,q)
    reduced_q=q//g;reduced_r=r//g
    pre,cyc=orbit(b,reduced_q,reduced_r)
    windows=[word(b,reduced_q,s,m) for s in cyc]
    return {'base':b,'order':m,'digit_period':k,'raw_q':q,'raw_r':r,
            'reduced_numerator':reduced_r,'reduced_denominator':reduced_q,
            'cycle_length':len(cyc),'distinct_length_m_words':len(set(windows)),
            'digits':''.join(map(str,seq)) if b<=10 else seq,
            'debruijn_verified':not pre and len(cyc)==k and len(set(windows))==b**m}


def digit_balance(b:int,q:int,r:int)->dict:
    pre,cyc=orbit(b,q,r)
    if pre:raise ValueError('need pure cycle')
    digits=[word(b,q,s) for s in cyc];L=len(cyc)
    half_mirror=(L%2==0 and all(cyc[(i+L//2)%L]==(-cyc[i])%q for i in range(L)))
    counts=Counter(digits)
    return {'length':L,'digits':digits,'digit_counts':dict(sorted(counts.items())),
            'mean':sum(digits)/L,'internal_mirror_halfturn':half_mirror,
            'symmetrical_histogram':all(counts[d]==counts[b-1-d] for d in range(b)),
            'antisymmetric_centered':half_mirror and all(digits[(i+L//2)%L]+digits[i]==b-1 for i in range(L))}


def predicted_fft_parity(b:int,q:int,r:int)->dict:
    import numpy as np
    x=digit_balance(b,q,r)
    sig=np.asarray(x['digits'],dtype=float)-(b-1)/2
    f=np.fft.fft(sig)
    even_nonzero=[abs(f[i]) for i in range(2,len(sig),2)]
    return {'L':len(sig),'even_harmonic_max':max(even_nonzero,default=0.0),
            'odd_harmonic_max':max((abs(f[i]) for i in range(1,len(sig),2)),default=0.0),
            'mirror':x['internal_mirror_halfturn']}


def all_orbits(b:int,q:int)->list[list[int]]:
    rem=set(range(q));orbits=[]
    if gcd(b,q)!=1:raise ValueError
    while rem:
        x=min(rem); pre,cyc=orbit(b,q,x)
        assert not pre
        for y in cyc:rem.remove(y)
        orbits.append(cyc)
    return orbits


def full_survey(limit:int=600)->dict:
    DATA.mkdir(exist_ok=True)
    bases=[2,3,5,10,12,16]
    atlas=[];summary={}
    for b in bases:
        counts=Counter();tots=Counter();tail_sum=0
        for q in range(3,limit+1):
            g=gcd(b,q)
            if g==1:
                case=mirror_class(b,q)
                L=order(b,q)
                x={'base':b,'q':q,'unit_base':True,'mirror_class':case,
                   'cycle_length_of_one':L,'eventual_core':q,'global_tail':0}
                counts[case]+=1
            else:
                ab=absorb(b,q)
                x={'base':b,'q':q,'unit_base':False,'mirror_class':'nonunit_base',
                   'cycle_length_of_one':None,'eventual_core':ab['core'],
                   'global_tail':ab['global_transient']}
                counts['nonunit_base']+=1
                tail_sum+=ab['global_transient']
            atlas.append(x)
        summary[str(b)]={'moduli_tested':limit-2,'mirror_within_cycle':counts['mirror_in_orbit'],
                          'even_order_mirror_outside':counts['even_order_external'],
                          'odd_order_mirror_outside':counts['odd_order_external'],
                          'nonunit_moduli':counts['nonunit_base'],
                          'max_global_tail':max(row['global_tail'] for row in atlas if row['base']==b)}
    with (DATA/'base_modulus_phase_atlas.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=['base','q','unit_base','mirror_class','cycle_length_of_one','eventual_core','global_tail']);w.writeheader();w.writerows(atlas)
    # All cyclic state families, plus their shortest identifying output word, in selected ranges.
    recovery=[]
    for b,limit_recovery in [(2,350),(10,350)]:
        for q in range(3,limit_recovery+1):
            if gcd(b,q)!=1:continue
            for cyc in all_orbits(b,q):
                if len(cyc)<2:continue
                k=orbit_recovery_width(b,q,cyc)
                lower=max(1,ceil_log(len(cyc),b));global_k=ceil_log(q,b)
                recovery.append({'base':b,'q':q,'representative':cyc[0],
                                 'cycle_size':len(cyc),'minimal_word_digits':k,
                                 'counting_lower_bound':lower,'full_space_digits':global_k,
                                 'recovery_advantage':global_k-k,
                                 'attains_counting_bound':int(k==lower)})
    with (DATA/'orbit_recoverability_atlas.csv').open('w',newline='') as f:
        fieldnames=list(recovery[0]);w=csv.DictWriter(f,fieldnames=fieldnames);w.writeheader();w.writerows(recovery)
    summary['recovery']={}
    for b in [2,10]:
        selected=[r for r in recovery if r['base']==b]
        top=sorted([r for r in selected if r['cycle_size']>=4],key=lambda x:(-x['recovery_advantage'],-x['cycle_size'],x['q']))[:12]
        summary['recovery'][str(b)]={'orbits':len(selected),
            'hit_lower_bound':sum(r['attains_counting_bound'] for r in selected),
            'max_advantage':max(r['recovery_advantage'] for r in selected),
            'top':top}
    # Canonical deBruijn fractions, actual newly executed results.
    db=[debruijn_fraction(b,m) for b,m in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3)]]
    assert all(a['debruijn_verified'] for a in db)
    summary['debruijn']=db
    # Exactly counted q1553 transition graphs; prior G1 reproduction.
    summary['q1553_graphs']={str(k):word_graph(10,1553,1,k) for k in [1,2,3,4]}
    summary['balanced_mirror_examples']={
       'base2_q65':digit_balance(2,65,1),
       'base2_q15':digit_balance(2,15,1),
       'base10_q1553':{k:v for k,v in digit_balance(10,1553,1).items() if k!='digits'},
       'base10_q27':digit_balance(10,27,1),
    }
    summary['commuting_square_2_10_q21_r13']=base_square(2,10,21,13)
    summary['base_shear_2_to_23_q21_r13']=base_congruence_shear(2,21,13,1)
    summary['affine_symmetries_base10_q99']={'total':affine_automorphism_count(10,99),'translational_shifts':fixed_point_shifts(10,99)}
    summary['decimation_base2_q65_h4']=power_decimation(2,65,1,4)
    summary['shell_q21_base10']=shell_census(10,21)
    resonances=resonance_survey()
    with (DATA/'polynomial_resonance_atlas.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(resonances[0]));w.writeheader();w.writerows(resonances)
    summary['resonance_count']=len(resonances)
    summary['q43_tribonacci_skip']=[recurrence_at(10,43,1,(1,1,0),n) for n in range(5)]
    summary['q89_copy_projection']=copy_projection(10,89,1,1,1)
    summary['merge_q12_base10']=[{'steps':n,'surviving':image_size(10,12,n)} for n in range(5)]
    summary['example_99_100_101']=[{'q':q,'w_and_next':division(10,q,14,2)} for q in (99,100,101)]
    with (DATA/'survey_results.json').open('w') as f:json.dump(summary,f,indent=2)
    return summary,recovery,atlas


def make_figures(summary,recovery,atlas):
    import matplotlib.pyplot as plt
    import numpy as np
    FIGS.mkdir(exist_ok=True)
    # 1: mirror and absorbing regimes under base choice (bar chart)
    bases=[2,3,5,10,12,16]
    groups=['mirror_within_cycle','even_order_mirror_outside','odd_order_mirror_outside','nonunit_moduli']
    labels=['In-cycle reflection','External, even orbit','External, odd orbit','Merging (nonunit)']
    bottom=np.zeros(len(bases));fig,ax=plt.subplots(figsize=(10,5.7))
    for name,label in zip(groups,labels):
        vals=np.array([summary[str(b)][name] for b in bases]);ax.bar([str(b) for b in bases],vals,bottom=bottom,label=label);bottom+=vals
    ax.set_xlabel('Counting base b');ax.set_ylabel('Denominators in 3..600')
    ax.set_title('Every modulus falls into an exact arithmetic regime')
    ax.legend(loc='upper left',fontsize=9);ax.grid(axis='y',alpha=.2)
    fig.tight_layout();fig.savefig(FIGS/'01_base_regime_atlas.png',dpi=190);plt.close(fig)

    # 2: orbit recovery vs number-theoretic lower bound
    data=[r for r in recovery if r['base']==2 and r['cycle_size']>=4]
    fig,ax=plt.subplots(figsize=(10,5.5))
    ax.scatter([r['counting_lower_bound'] for r in data],[r['minimal_word_digits'] for r in data],
               s=10,alpha=.4)
    xx=list(range(1,max(r['minimal_word_digits'] for r in data)+1))
    ax.plot(xx,xx,'--',lw=1.3,label='Perfect recovery at the counting bound')
    ax.set_xticks(xx);ax.set_xlabel('Minimum digits possible from cycle size')
    ax.set_ylabel('Actual shortest distinguishing binary word')
    ax.set_title('Orbit-specific recovery: arithmetic structure beyond mere counting')
    ax.legend();ax.grid(alpha=.2);fig.tight_layout()
    fig.savefig(FIGS/'02_orbit_recovery_frontier.png',dpi=190);plt.close(fig)

    # 3: accessible mirror example and Fourier parity (one full chart)
    b,q,r=2,65,1
    balanced=digit_balance(b,q,r)
    x=np.asarray(balanced['digits'],dtype=float)-(b-1)/2
    spectrum=np.abs(np.fft.fft(x))
    fig,ax=plt.subplots(figsize=(9,5))
    ax.stem(np.arange(len(x)),spectrum,basefmt=' ')
    ax.set_xticks(range(len(x)));ax.set_xlabel('Fourier harmonic index')
    ax.set_ylabel('Magnitude (centered bit sequence)')
    ax.set_title('Binary 1/65: mirror half-turn forces every even harmonic to vanish')
    ax.grid(alpha=.2);fig.tight_layout();fig.savefig(FIGS/'03_halfturn_harmonics.png',dpi=190);plt.close(fig)

    # 4: multibase order commutative square under (2,10), explicit numbers
    fig,ax=plt.subplots(figsize=(10,4.9));ax.axis('off')
    nodes={'r=13':(.5,.85),'10r mod 21=4':(.2,.5),'2r mod 21=5':(.8,.5),'20r mod 21=8':(.5,.13)}
    for title,(x,y) in nodes.items():
        ax.text(x,y,title,ha='center',va='center',transform=ax.transAxes,fontsize=12,
                bbox={'boxstyle':'round,pad=.5','fc':'white','ec':'black'})
    for s,t,label,offset in [('r=13','10r mod 21=4','x10',(-.03,.02)),('r=13','2r mod 21=5','x2',(.02,.02)),
                             ('10r mod 21=4','20r mod 21=8','x2',(-.02,-.02)),('2r mod 21=5','20r mod 21=8','x10',(.03,-.02))]:
        x0,y0=nodes[s];x1,y1=nodes[t]; ax.annotate('',xy=(x1,y1),xytext=(x0,y0),xycoords='axes fraction',textcoords='axes fraction',arrowprops={'arrowstyle':'->','lw':1.5,'shrinkA':40,'shrinkB':40})
        ax.text((x0+x1)/2+offset[0],(y0+y1)/2+offset[1],label,transform=ax.transAxes,ha='center',fontsize=10)
    ax.set_title('Two paths, one remainder: the cross-base commuting law',fontsize=15,pad=15)
    ax.text(.5,.01,'Printed composite quotient: 2×6+0 = 10×1+2 = 12',ha='center',transform=ax.transAxes,fontsize=10)
    fig.tight_layout();fig.savefig(FIGS/'04_cross_base_square.png',dpi=190);plt.close(fig)

    # 5: de Bruijn order 4 word coverage plot
    sample=debruijn_fraction(2,4);seq=sample['digits']
    q=sample['reduced_denominator'];r=sample['reduced_numerator']
    _,cyc=orbit(2,q,r);all_words=[word(2,q,s,4) for s in cyc]
    fig,ax=plt.subplots(figsize=(11,4.6));ax.scatter(range(16),all_words,s=65)
    for i,w in enumerate(all_words):ax.annotate(f'{w:04b}',(i,w),xytext=(0,8),textcoords='offset points',ha='center',fontsize=8)
    ax.set_xticks(range(16));ax.set_yticks(range(16));ax.set_xlabel('Position in the repeated sixteen-bit number')
    ax.set_ylabel('Four-bit word as an integer (0 to 15)')
    ax.set_title('A single rational fraction contains every four-bit word exactly once')
    ax.grid(alpha=.2);fig.tight_layout();fig.savefig(FIGS/'05_debruijn_complete_word_space.png',dpi=190);plt.close(fig)

    # 6: 3 denominators with same r but different dynamics
    fig,ax=plt.subplots(figsize=(10,4.3))
    for q in (99,100,101):
        rr=14;points=[]
        for _ in range(9):
            points.append(rr);rr=step(10,q,rr,2)
        ax.plot(range(9),points,'o-',label=f'q={q}')
    ax.set_xticks(range(9));ax.set_xlabel('Two-digit update index');ax.set_ylabel('Retained remainder')
    ax.set_title('The neighboring-denominator seam: fixed, absorbed, and mirrored')
    ax.legend();ax.grid(alpha=.2);fig.tight_layout();fig.savefig(FIGS/'06_neighboring_denominators.png',dpi=190);plt.close(fig)


def main():
    summary,recovery,atlas=full_survey()
    make_figures(summary,recovery,atlas)
    print('SURVEY of q=3..600 (bases 2,3,5,10,12,16)')
    for b in [2,3,5,10,12,16]:print(b,summary[str(b)])
    print('\nRECOVERY',json.dumps(summary['recovery'],indent=2)[:3000])
    print('\nDE BRUIJN',json.dumps(summary['debruijn'],indent=2)[:3000])
    print('\nCOMMUTE',summary['commuting_square_2_10_q21_r13'])
    print('\nGRAPH',summary['q1553_graphs'])
    print('\nFourier parity',predicted_fft_parity(2,65,1),predicted_fft_parity(2,15,1))

if __name__=='__main__':main()
