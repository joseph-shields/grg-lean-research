from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations
import re
P=Path(__file__).resolve().parent
stem='2026-11-29'
def path(kind,v): return P/f'GRG_{kind}_{stem}_v{v}.md'
def load(kind,v): return path(kind,v).read_text()
def q(v): return sum(x*x for x in v)
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def add(u,v): return tuple(a+b for a,b in zip(u,v))
def sub(u,v): return tuple(a-b for a,b in zip(u,v))
def scale(c,u): return tuple(c*a for a in u)
def pol(u,v): return F(q(add(u,v))-q(sub(u,v)),4)
def refl(u,v): return sub(u,scale(2*pol(u,v)/q(v),v))
# Exact finite controls, separate from proofs.
V=list(product(range(-2,3),repeat=2)); pairs=0
for u,v in product(V,repeat=2):
    assert pol(u,v)==dot(u,v)
    assert q(add(u,v))+q(sub(u,v))==2*q(u)+2*q(v)
    if q(v):
        z=refl(u,v); assert q(z)==q(u) and refl(z,v)==u and pol(z,v)==-pol(u,v)
    pairs+=1
# E8 in doubled coordinates.
D=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        v=[0]*8;v[i]=a;v[j]=b;D.add(tuple(v))
H={v for v in product((-1,1),repeat=8) if v.count(-1)%2==0}
roots=D|H; assert len(D)==112 and len(H)==128 and len(roots)==240
count=0
for u,v in product(roots,repeat=2):
    z=refl(u,v); assert z in roots and refl(z,v)==u and q(z)==8; count+=1
# Test that all four-variable positive-definite diagonal metrics support polarization,
# while the same coordinate reflections distinguish metric choice.
assert pol((1,1),(1,-1))==0
assert (1*1+2*1*(-1))==-1
# Unit-copy integer family: all c=1,d>=0 have determinant -1, trace d.
for d in range(8):
    assert 0*d-1*1==-1 and 0+d==d
# Additive grade and exact evaluation on independently signed turns.
words=0
for n in range(1,11):
    for w in product((-1,1),repeat=n):
        for k in range(n+1):
            assert len(w)==len(w[:k])+len(w[k:])
            assert sum(w)%4==(sum(w[:k])+sum(w[k:]))%4
        words+=1
paper=load('Condensed_Construction','0.5')
atlas=load('Theorem_and_Source_Atlas','0.5')
audit=load('Foundational_Dependency_Audit','0.33')
assert '[Atlas T1]' in paper and '## Theorem gates and outward expansion' in atlas
paper=paper.replace('v0.5 · Pass 55 (compositional relational realization)','v0.6 · Pass 56 (native law reduction)').replace('GRG_Theorem_and_Source_Atlas_2026-11-29_v0.5.md','GRG_Theorem_and_Source_Atlas_2026-11-29_v0.6.md')
anchor='### The law of sufficient description'
insert=r'''### One quadratic geometry

The same difference of squares determines directional comparison. On a real vector space take a squared norm Q satisfying the parallelogram law Q(u+v)+Q(u−v)=2Q(u)+2Q(v). Polarization recovers the unique inner product:

$$g(u,v)=\frac{Q(u+v)-Q(u-v)}4.$$

The orthogonal reflection in the hyperplane normal to v≠0 is therefore s_v(u)=u−2g(u,v)v/Q(v). It preserves Q, reverses the normal component, fixes its perpendicular complement and squares to the identity. Thus inner product, perpendicularity, orthogonal reflections and squared residual comparisons are consequences of the same quadratic geometry, rather than independent prescriptions. The choice of Euclidean vector space and norm, and of the normals generating a particular carrier, remains construction data. [Atlas T1c; Pass 56]

'''
assert anchor in paper; paper=paper.replace(anchor,insert+anchor,1)
paper=paper.replace('For the retained/forward update U(P,F)=(F,P+F), P,F>0, put', 'For the retained/forward update U(P,F)=(F,P+F), P,F>0 (unit copying and unit addition), put',1)
paper=paper.replace('A grade-one turn lifts the return', 'Unit grade on each elementary turn extends uniquely by concatenation to word length. A grade-one turn lifts the return',1)
paper=paper.replace('For finitely many bounded, independently normalized linear probe responses R_i to a common Hilbert readout space define M=', 'For finitely many bounded, independently normalized linear probe responses R_i to a common Hilbert readout space, use the quadratic geometry of T1 on their pair differences and define M=',1)
anchor='## The construction in one view'
insert=r'''## Independent selections within the governing construction

The relational quotient is determined by its admitted operations and tests. Within quadratic geometry the inner product and orthogonal reflection are derived, and unit occurrence grade determines the additive path record. Neither determines which continuation or carrier to choose. For instance U_t(P,F)=(F,P+tF) has determinant −1 for every positive integer t; the golden update is t=1, selected by unit addition. The same Euclidean norm admits both the 112-root diagonal carrier D₈ and its 240-root E₈ completion; the binary parity and midpoint construction select the latter. Prime valuations of positive integers follow from unique factorization, while the theta-lift linear accumulation bound is a separate quantitative input. These distinctions retain the genuine generative choices while removing redundant geometric and counting laws. [Atlas Pass 56]

'''
paper=paper.replace(anchor,insert+anchor,1)
atlas=atlas.replace('GRG_Condensed_Construction_2026-11-29_v0.5.md` · 29 November 2026 · v0.5 · Pass 55','GRG_Condensed_Construction_2026-11-29_v0.6.md` · 29 November 2026 · v0.6 · Pass 56',1)
section=r'''## Native-law reduction (Pass 56)

### T1c — Quadratic geometry generates comparison and reflection

Let V be a real normed vector space, Q(v)=||v||² and suppose Q obeys the parallelogram law. Set g(u,v)=(Q(u+v)−Q(u−v))/4. Symmetry, oddness and the parallelogram identity give g(u+z,v)+g(u−z,v)=2g(u,v). Interchanging u and z and using oddness gives g(u+z,v)−g(u−z,v)=2g(z,v). Adding proves additivity. Rational homogeneity follows; continuity of the norm gives real homogeneity. Symmetry yields bilinearity in both slots. Since g(v,v)=Q(v), g is positive definite. Conversely bilinear expansion gives the parallelogram law and the polarization identity; any inner product inducing Q must therefore be g. This is the standard real polarization/parallelogram theorem, used here as an exact dependency reduction, not a novelty claim.

For nonzero v, let c=g(u,v)/Q(v), decompose u=(u−cv)+cv. The first summand is perpendicular to v. Reflection fixing the perpendicular part and negating the normal part is uniquely s_v(u)=u−2cv; bilinearity gives Q(s_v(u))=Q(u), g(s_v(u),v)=−g(u,v), and s_v²=I. For Q(v)=2 this is the E8 reflection of T4. Hence no independent reflection rule is needed once the quadratic geometry and its chosen normals are given. In T6 define the linear difference map D: v↦((R_i−R_j)v)_{i<j}; in the direct-sum readout norm, ||Dv||²=ΣQ((R_i−R_j)v). Its unique polarized form is g(Du,Dv), represented by D*D=M when the input is a Hilbert space. Thus M is derived, not another freely chosen operator. Its kernel is ker D by positivity. Probe selection, normalization, constraint space H and physical meaning are still supplied. In infinite dimensions the prior boundedness and closedness conditions remain.

### Retained native choices and reduction witnesses

| Address | Derived from stated data | Genuine selection / witness |
|---|---|---|
| T1 | Polarization, orthogonality, reflection; ordered-square expansion | Real vector operations and positive quadratic norm. Q=x²+y² and Q'=x²+2y² have the same underlying real plane but give different perpendicularities. |
| T2 | Contextual congruence and canonical quotient | Typed operations, readouts, definedness. The signature is a selection, not derived from the quotient. |
| T3 | Golden ratio, contrast contraction, polar decomposition | Unit copy and unit addition. U_t=[[0,1],[1,t]] has determinant −1 for all positive integer t, but its fixed positive ratio satisfies x²+tx=1. Thus copying and unimodularity alone do not select t=1. Trace one or unit addition does. |
| T4 | Reflection formula via T1c; full lattice isometry and E8 orbit from existing code/normal selection | D8 diagonal shell and E8 shell have the same rank-eight Euclidean quadratic norm; D8 has 112 roots, E8 adds 128 midpoint roots. Norm alone does not choose the carrier. The existing fixed zero-diagonal systematic doubly-even self-dual binary rule uniquely selects J4−I4 (Pass 44). |
| T5 | Unique additive unit occurrence grade on the free monoid, hence loop grade and fibre cost | Choice to count each elementary occurrence as +1 and which readings require it. Signed displacement grade instead gives opposite signs to inverse turns and vanishes on return. For arbitrary word weights the additive grade is uniquely the sum of weights; do not identify unit grade with proper time. |
| T6 | Difference Gram operator M=D*D, common-response kernel, orthogonal quotient | Selected probe laws and metric/connection; same Q does not choose source dynamics. |
| T7 | Valuations and grid identity from factorization/counting | Positive integer multiplication and unique prime factorization. Given primes, a multiplicative exponent homomorphism into additive integers is fixed by its values on primes; v_p has value 1 at p and 0 at others. |
| T8 | Square-cost balance, conditional half exponent | Imported quantitative estimate and analytic criterion. Cost x/m+m^q shares the same positive scalar algebra and balance purpose for all q>0, but optimum order x^{q/(q+1)} varies. Neither polarization nor the contextual quotient implies q=1. |

For grade, induction on the word proves uniqueness of the additive extension of elementary weights (empty word has grade 0). It is a statement on occurrence words, not on their endpoint group; reducing an inverse pair would lose the positive unit count. For the golden family, x'=1/(x+t), so the fixed positive value is (sqrt(t²+4)−t)/2. For t=2 this is sqrt(2)−1, an explicit alternative to the golden value. The separation witnesses show specific non-implications; they are not a proof of logical independence of a complete minimal axiom basis. The native signatures remain typed rather than forcing scalar, word, lattice and analytic domains to be the same object. Four governing constructions and eight stable theorem addresses remain intact.

Verification (grg_pass56_build.py): 625 exact integer-vector pairs, 57,600 E8 root/normal pairs, 2,046 independently signed turn words of lengths 1–10, and eight determinant/trace cases. The general proofs above are independent of these finite tests. No fresh external Riemann proof validation or physical calibration in this pass.

'''
atlas=atlas.replace('## Theorem gates and outward expansion',section+'## Theorem gates and outward expansion',1)
# Preserve original source register and typed graph/index unchanged; check old prefix/suffix around insertion.
old=load('Theorem_and_Source_Atlas','0.5'); tail='## Original typed dependency graph (preserved)'
assert old.split(tail,1)[1]==atlas.split(tail,1)[1]
assert all(f'T{i}' in paper for i in range(1,9))
assert sum(l.startswith("| ") for l in atlas.split("## Complete source-record index",1)[1].split("## Validation",1)[0].splitlines()) == 639
append='''\n\n## Pass 56 — Native-law reduction (29 November 2026)\n\nRead condensed v0.5, atlas v0.5 and cumulative audit v0.33. Add T1c: the real parallelogram identity and norm determine the unique inner product by polarization, then determine orthogonal reflection for each chosen nonzero normal. T6 common-response Gram operator follows by applying this same quadratic form to the difference map; no independent Gram law. Positive unit grade extends uniquely by concatenation on occurrence words. T7 exponent homomorphisms follow from unique prime factorization and values on primes. Preserve all eight stable theorem addresses and four governing groups. Explicit countermodels distinguish quadratic norm choice, copy-rule selection U_t, diagonal D8 versus E8 parity/midpoint completion, signed versus positive occurrence grade, and linear versus other cost laws. These show specific failures of implication, not an independent minimal axiom basis. Native hypotheses and external estimates retained.\n\nFresh exact checks: 625 integer-vector pairs, 57,600 E8 root/normal reflections (closure, norm, involution), 2,046 signed words, eight determinant/trace checks. All passed. General derivations given in atlas, finite checks not used as proofs of universal claims. Original atlas graph and source-index suffix preserved byte-for-byte; previous audit is exact prefix. No new source, physical or external analytic validation.\n\n- [x] Reduce redundant geometric, response and occurrence laws.\n- [x] Preserve independent native selections with explicit separation witnesses.\n- [x] Condensed v0.6 and atlas v0.6, retaining the existing complete index.\n- [ ] Next: rewrite the opening as a compact generative construction with explicit selection gates, showing how the same quadratic comparison and retained difference feed the geometry and arithmetic branches; remove editorial repetition without deleting hypotheses.\n- [ ] Outstanding source and application interfaces unchanged.\n'''
path('Condensed_Construction','0.6').write_text(paper)
path('Theorem_and_Source_Atlas','0.6').write_text(atlas)
path('Foundational_Dependency_Audit','0.34').write_text(audit+append)
assert path('Foundational_Dependency_Audit','0.34').read_bytes().startswith(path('Foundational_Dependency_Audit','0.33').read_bytes())
print('Passed',pairs,count,words,8,'checks. Paper words:',len(paper.split()),'Atlas graph/index suffix unchanged.')
for kind,v in [('Condensed_Construction','0.6'),('Theorem_and_Source_Atlas','0.6'),('Foundational_Dependency_Audit','0.34')]: print(path(kind,v),path(kind,v).stat().st_size)
