from pathlib import Path
from itertools import product, combinations
from fractions import Fraction
D=Path('/mnt/data'); date='2026-11-29'
p0=D/f'GRG_Condensed_Construction_{date}_v0.4.md'; a0=D/f'GRG_Theorem_and_Source_Atlas_{date}_v0.4.md'; d0=D/f'GRG_Foundational_Dependency_Audit_{date}_v0.32.md'
p1=D/f'GRG_Condensed_Construction_{date}_v0.5.md'; a1=D/f'GRG_Theorem_and_Source_Atlas_{date}_v0.5.md'; d1=D/f'GRG_Foundational_Dependency_Audit_{date}_v0.33.md'
# All binary operations on three elements, four inequivalent binary readout partitions.
# Independent reference: enumerate all five equivalence relations and select coarsest congruence.
parts=((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2))
obs_parts=parts[:4]
pairs=list(combinations(range(3),2))
def eqpart(c):return frozenset((i,j) for i,j in pairs if c[i]==c[j])
partrels=[eqpart(c) for c in parts]
def classify(keys):
    lookup={};return tuple(lookup.setdefault(k,len(lookup)) for k in keys)
def context_refine(t,o):
    c=classify(o)
    while True:
        nxt=classify((o[i],*(c[t[3*i+j]] for j in range(3)),*(c[t[3*j+i]] for j in range(3))) for i in range(3))
        if nxt==c:return eqpart(c)
        c=nxt
checks=0; counts={1:0,2:0,3:0}
for t in product(range(3),repeat=9):
    congr=[]
    for c,rel in zip(parts,partrels):
        if all(c[t[3*i+k]]==c[t[3*j+l]] for i,j in product(range(3),repeat=2) for k,l in product(range(3),repeat=2) if c[i]==c[j] and c[k]==c[l]):congr.append(rel)
    for o,orel in zip(obs_parts,partrels):
        eligible=[rel for rel in congr if rel<=orel]
        largest=max(eligible,key=len)
        assert all(rel<=largest for rel in eligible)
        out=context_refine(t,o);assert out==largest
        counts[3-len(out) if len(out)<3 else 1]+=1;checks+=1
assert checks==78732
# E8: doubled root coordinates, inner products rescaled by 1/4.
roots=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        z=[0]*8;z[i]=a;z[j]=b;roots.add(tuple(z))
roots.update(s for s in product((-1,1),repeat=8) if s.count(-1)%2==0)
roots=sorted(roots); assert len(roots)==240
ip=lambda x,y:sum(a*b for a,b in zip(x,y))
profiles={tuple(ip(x,y) for y in roots) for x in roots};assert len(profiles)==240
anchors=[]
for i in range(7):
    z=[0]*8;z[i]=2;z[7]=-2;anchors.append(tuple(z))
z=[0]*8;z[6]=z[7]=2;anchors.append(tuple(z))
assert all(z in roots for z in anchors)
assert len({tuple(ip(x,y) for y in anchors) for x in roots})==240
# In fact a metric with all fixed points as anchors must separate every point.
assert all(ip(x,x)==8 for x in roots)
# History: additive grade + finite quarter-turn evaluation vs exact word contexts.
words=0
for n in range(1,13):
    groups={}
    for w in product((-1,1),repeat=n):
        groups.setdefault(sum(w)%4,[]).append(w);words+=1
    assert len(groups)==2 and all(len(g)==2**(n-1) for g in groups.values())
# Prime valuation: multiplication respects v3, addition can distinguish; all translations recover integers.
def v3(n):
    if n==0:return None
    n=abs(n);k=0
    while n%3==0:k+=1;n//=3
    return k
assert v3(1)==v3(2)==0 and v3(2)==0 and v3(3)==1
ints=range(-25,26)
assert all(v3(x-x)!=v3(y-x) for x,y in combinations(ints,2))
# Linear counterexample: projection O(a,b)=a is not preserved by swap.
assert (0,0)[0]==(0,1)[0] and (0,0)[1]!=(0,1)[1]
print('finite binary-operation/readout systems:',checks,'class counts:',counts)
print('E8 pair readings:',len(roots)**2,'full profiles:',len(profiles),'eight-anchor profiles:',240)
print('history words:',words,'integer translation pairs:',len(list(combinations(ints,2))))
# Condensed paper: retain prior results; integrate a compact extension rather than a ninth theorem.
p=p0.read_text().replace('v0.4 · Pass 54 (canonical relational realization)','v0.5 · Pass 55 (compositional relational realization)',1).replace('GRG_Theorem_and_Source_Atlas_2026-11-29_v0.4.md','GRG_Theorem_and_Source_Atlas_2026-11-29_v0.5.md')
section='''### Completion under joint constructions

A word reading describes a single configuration. To preserve native products and joint comparisons, admit well-typed finite construction contexts C[–], with one distinguished input and fixed carrier elements as parameters. Read any required observation of C[x], and include definedness tests for partial terms. The relational profile \\(\\mathcal R_x\\) consists of all these readings. Equality of profiles is the coarsest observation-preserving congruence for the specified operations: replacing equal-profile inputs one slot at a time in any larger context preserves every reading, including admissibility. Hence every operation descends to the profile classes; every other sufficient congruence refines this one. The word construction is the unary case.

For an E₈ root, norm alone can identify all 240 states, but admitting the inner product against every fixed root distinguishes all 240; even eight independent root anchors suffice. Likewise a prime valuation suffices for multiplication but not addition, and a path's endpoint and grade suffice for concatenation of those readings but not full ordered-history recovery. These examples select the retained structure by the actual operations, not by the apparent simplicity of the current readout. The atlas gives the explicit faithful realizations of T1–T8. Scalar algebra, metric, transformation and analytic estimates remain declared native inputs, not consequences of the encoding. [Atlas T2d; Pass 55]

'''
assert p.count('## II. Continuation and geometric completion')==1
p=p.replace('## II. Continuation and geometric completion',section+'## II. Continuation and geometric completion')
p1.write_text(p)
# Full proof and theorem-level compatibility atlas.
sec=r'''## Compositional relational realization and native compatibility (Pass 55)

**T2d — Context congruence theorem.** Fix a many-sorted carrier with specified finite-arity operations (possibly partial), readout maps and any native relations required as readouts. A context is a well-typed finite term with a distinguished variable of one input sort and arbitrary fixed elements of the carrier as parameters; allow the identity context. A test is a declared observation applied to such a term (possibly with other fixed inputs), or the definedness of a term. Record the separate undefined marker if any required strict subterm is undefined. For a carrier element x, the profile R_x is the function of all tests returning their readings. Define x ≡ y within each sort by equality of profiles. For total operations f, replace the arguments of f(x_1,...,x_n) by their equivalent partners one at a time. For every enclosing test, each replacement is itself a permitted context test with all other arguments fixed. It preserves that test. This proves congruence. For partial f, include the test of definedness of f at the same one-slot replacements; definedness is identical, and when defined the preceding proof applies. Thus there is a well-defined operation on profile classes, with exactly the original domain at the quotient level. Multi-input readouts are preserved by the same substitution argument. Any observation-preserving congruence respecting definedness preserves every test by structural induction on terms, so is contained in ≡. The realized profiles therefore form a canonical coarsest sufficient quotient for the entire declared signature, with the unique surjective factor map from any other such quotient. Fixed parameters name actual carrier elements in tests; they are not automatically extra observable identities. The construction is a generalization of the standard observational congruence/Leibniz-congruence idea, not a priority claim. It is relative to the specified signature, not a proof that all operations follow from one primitive.

### Native compatibility matrix (all eight theorem addresses)

| Address | Faithful representation / permitted tests | Exact retained structure or limitation |
|---|---|---|
| T1 Ordered square | Read s and signed d; admit exchange, real arithmetic and metric comparison | (s,d) is bijective onto s>abs(d); s alone loses orientation; order, positivity and Euclidean perpendicularity are native inputs. |
| T2 Sufficient description | All word tests, or all contexts for multi-input operations | Coarsest sufficient congruence theorem above; definedness included. |
| T3 Golden occurrence | Read positive ratio and apply U; for occurrence use c0 and cn on a nonfixed orbit | c is injective in the ratio; it does not recover absolute scale (P,F); declare scale readout when required. Fixed ratio cannot recover n. |
| T4 E8 completion | Inner products against fixed roots, binary code operations, lattice arithmetic and specified reflections | For eight independent root anchors the profile is injective; norm-only quotient is not sufficient for pairwise inner product. Preserve code/lattice isometry and Euclidean metric, not only orbit counts. |
| T5 Return and retained occurrence | Path concatenation, endpoint evaluation and additive grade; add history readout if demanded | (J exponent mod 4, length) respects concatenation; it does not recover the ordered word. Full recovery at fixed n and endpoint still requires n−1 bits. |
| T6 Ordered comparison and response | Matrix composition and inversion, metric/holonomy and linear probe tests | Preserve group operations, metric and physical calibration separately. On a linear carrier with linear actions T_a and readout O, the sufficient quotient is V/N∞ with N∞=intersection over words w of ker(O T_w). A present null space alone need not be invariant. |
| T7 Retained arithmetic carry | Exact integer product, prime valuations, exponent/grid tests | v_p respects multiplication (with zero valuation ∞); it fails to be a congruence for addition. All translation tests on Z with v_p(0)=∞ separate integers. Keep actual arithmetic domain and laws. |
| T8 Theta-lift comparison | Read local positive parts, composed divisibility bounds, normalized size error and analytic extraction | Context framework retains the already supplied chain/estimate inputs and exact square balance, but does not derive linear lift cost or the analytic criterion. No fresh external proof verification. |

### Concrete separation and recovery proofs

1. Metric: if d is a metric on X and tests include d(x,z) for all z in X, x≠y is separated by z=x. For E8 the inner-product version is enough: all roots have squared norm 2, so x·x=2 while x·y<2 for distinct roots. The eight anchors e_i−e_8 (1≤i≤7) and e_7+e_8 are roots and span R^8: an orthogonal vector has v_i=v_8 for i≤7 and v_7+v_8=0, so is zero. Hence eight anchor readings recover every vector in the ambient space, not just the roots. No assertion that eight anchors are minimal on the finite shell. Norm-only's one class is valid for the prior unary readout task, but not for this enriched context signature.
2. Golden: U(P,F)=(F,P+F) is homogeneous. Positive rescaling does not change any iterated ratio. The fractional-linear c=(x−φ⁻¹)/(x+φ) is strictly increasing on x>0; its inverse recovers x but not absolute scale. Occurrence on a nonfixed orbit is recovered only relative to the declared initial c0.
3. Path: the map w↦(sum of signed quarter-turns modulo four, length) is a monoid homomorphism to Z/4×N. It preserves concatenation, so all contexts made of concatenation and these readings factor. At length n≥1, flipping the first sign exchanges the two possible endpoint fibres, each with 2^(n−1) words. Full-word readout separates those words. Grade is not itself a physical clock calibration.
4. Linear: N∞ is invariant under every T_a by word concatenation; x and y have equal word profiles iff x−y belongs to N∞. It is the largest invariant subspace of ker O. For finite-dimensional V it is found by N_0=ker O, N_{j+1}=N_j∩⋂_a T_a^{-1}(N_j), stabilizing after at most dim V strict decreases. The quotient is linear; additional metric or topology preservation requires its own hypotheses. Counterexample: O(a,b)=a and T(a,b)=(b,a). (0,0) and (0,1) agree now but differ after T. This strengthens T6c where no future operation had been specified, without changing its static result.
5. Arithmetic: v_3(1)=v_3(2)=0 but v_3(1+1)=0 and v_3(2+1)=1. A present multiplicative reading cannot define addition on its classes. On integers, if x≠y, the context t↦t−x produces zero only at x, separated by the valuation of zero. This is a strict proof, not an extrapolation from finite tests. T7's product identity retains the full prime-exponent accounting; T8 has additional quantitative hypotheses, as previously indexed.

'''
sec+=f'''**Fresh checks:** `grg_pass55_build.py` enumerates every binary operation on three elements (3^9) and the four distinct binary-readout partitions (up to relabelling), giving {checks:,} systems. Context partition refinement agrees with exhaustive enumeration of all five candidate equivalence relations and their congruence tests. It enumerates 240 E8 roots, {len(roots)**2:,} ordered inner products, 240 distinct full-anchor profiles and 240 distinct eight-anchor profiles; checks {words:,} signed turn words of lengths 1–12 and 1,275 integer translation pairs. Finite checks support the examples; the general claims follow from the proofs above. All eight theorem addresses and the previous 638-record/41-module/81-edge navigation preserved unchanged. Audit locator: `GRG_Foundational_Dependency_Audit_{date}_v0.33.md`, Pass 55.

'''
a=a0.read_text().replace('v0.4.md` · 29 November 2026 · v0.4 · Pass 54','v0.5.md` · 29 November 2026 · v0.5 · Pass 55',1)
assert a.count('## Theorem gates and outward expansion')==1
a=a.replace('## Theorem gates and outward expansion',sec+'## Theorem gates and outward expansion',1)
a1.write_text(a)
marker='## Original typed dependency graph (preserved)'
assert a.split(marker,1)[1]==a0.read_text().split(marker,1)[1]
assert all(f'**Theorem {i} ' in p for i in range(1,9))
append=f'''\n\n## Pass 55 — Native compatibility and context congruence (29 November 2026)\n\nRead v0.4 condensed paper and theorem atlas and v0.32 audit. Extend T2c's unary word profile to T2d: all finite, typed construction-context tests with fixed carrier parameters, observations and separate definedness markers. Substitution one slot at a time proves that equal profiles are a congruence for the entire admitted signature, including partial operation domains. Structural induction proves every sufficient congruence refines it, so the profile quotient is canonical for these laws. This preserves binary and higher-arity operations rather than assuming the pointwise unary quotient respects them. It does not infer the laws themselves. The paper adds a short paragraph before the golden construction; the atlas holds the complete proof and all-eight-theorem native compatibility matrix. No original source altered.\n\nThree concrete consequences: (1) norm-only E8 readout collapses the shell, but inner-product contexts with eight independent root anchors recover the full ambient vector; (2) the path evaluation/grade pair is a concatenation homomorphism but does not recover full word; (3) prime valuation respects product but not addition; admitting arbitrary integer translation tests makes the valuation profile injective. For T6 the dynamic linear quotient has kernel intersection_w ker(O T_w), the largest invariant subspace in the present kernel; static common-response quotient unchanged. For T3 the ratio profile recovers relative proportion not absolute scale. T8 local and global quantitative inputs remain distinct; no new external proof review or physical calibration.\n\nVerification: {checks:,} finite binary-operation/readout systems, independent equivalence-relation enumeration against context refinement; {len(roots)**2:,} E8 pair readings, 240 full and eight-anchor profiles; {words:,} turn words and 1,275 integer translation pairs. General proofs independent of these finite controls. All eight theorem addresses preserved; original atlas graph and source register tail identical, including 638 records, 41 modules and 81 links. Previous audit retained byte-for-byte as prefix.\n\n- [x] Compositional relational representation (T2d) and congruence proof.\n- [x] All eight native theorem groups reviewed for sufficient data and operations.\n- [x] Explicit metric, scale, history, linear and arithmetic separation/recovery arguments.\n- [x] Condensed paper v0.5 and atlas v0.5.\n- [ ] Next: extract the minimal native signature and independent choices actually used by the four constructions; separate general relational representation from the specific selection of laws; refine the paper without multiplying theorem groups.\n- [ ] Existing primary-source and physical/analytic interfaces unchanged.\n'''
d1.write_bytes(d0.read_bytes()+append.encode());assert d1.read_bytes().startswith(d0.read_bytes())
for f in (p1,a1,d1):print(f, f.stat().st_size)
