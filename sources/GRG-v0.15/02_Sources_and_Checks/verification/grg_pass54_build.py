from pathlib import Path
from itertools import product,combinations
from collections import Counter
D=Path('/mnt/data'); F=D/'files'; date='2026-11-29'
p0=F/f'GRG_Condensed_Construction_{date}_v0.3.md'; a0=F/f'GRG_Theorem_and_Source_Atlas_{date}_v0.3.md'; d0=F/f'GRG_Foundational_Dependency_Audit_{date}_v0.31.md'
p1=D/f'GRG_Condensed_Construction_{date}_v0.4.md'; a1=D/f'GRG_Theorem_and_Source_Atlas_{date}_v0.4.md'; d1=D/f'GRG_Foundational_Dependency_Audit_{date}_v0.32.md'
# Finite behavioural equivalence: independent partition refinement and direct word evaluation.
def classify(keys):
    ids={}; return tuple(ids.setdefault(k,len(ids)) for k in keys)
def refine(obs, maps):
    c=classify(obs)
    while True:
        nxt=classify((obs[i],*(c[t[i]] for t in maps)) for i in range(len(obs)))
        if nxt==c:return c
        c=nxt
def trace_check(n,partial):
    states=range(n); values=range(n+int(partial)); words=[w for k in range(n+1) for w in product(range(2),repeat=k)]
    tables=list(product(values,repeat=n)); checks=0
    for t0,t1 in product(tables,repeat=2):
        maps=(t0+(n,) if partial else t0,t1+(n,) if partial else t1)
        # all word endpoints, independently evaluated from each starting state
        endpoints=[]
        for i in values:
            row=[]
            for w in words:
                j=i
                for a in w:j=maps[a][j]
                row.append(j)
            endpoints.append(row)
        for o in product(range(2),repeat=n):
            obs=o+(-1,) if partial else o
            signatures=[tuple(obs[j] for j in row) for row in endpoints]
            assert classify(signatures)==refine(obs,maps)
            checks+=1
    return checks
ct=trace_check(3,False); cp=trace_check(2,True)
# Doubled root coordinates; pairwise J and S act exactly on the roots.
roots=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        x=[0]*8;x[i]=a;x[j]=b;roots.add(tuple(x))
roots.update(s for s in product((-1,1),repeat=8) if s.count(-1)%2==0)
roots=sorted(roots); index={x:i for i,x in enumerate(roots)}
J=lambda x:tuple(y for a,b in zip(x[::2],x[1::2]) for y in (-b,a))
S=lambda x:tuple(y for a,b in zip(x[::2],x[1::2]) for y in (b,a))
maps=tuple(tuple(index[f(x)] for x in roots) for f in (J,S))
counts=[]
for obs in ([sum(t*t for t in x) for x in roots],[x[0] for x in roots],roots):
    counts.append(len(set(refine(obs,maps))))
assert counts==[1,len(set(x[:2] for x in roots)),240]
print('total systems:',ct,'partial systems:',cp,'E8 classes:',counts)
insert='''### The governing relational object

Write a word aw in execution order: first operation a, then word w. The complete operational description of x is the function B_x(w)=O(T_w x), including B_x(ε)=O(x) at the empty word. For partial operations record a distinct undefined symbol ⊥ whenever the word is inadmissible. Its admissible one-step continuation is the shifted function

$$\\boxed{B_{T_a x}(w)=B_x(aw).}$$

The set of realized functions B={B_x:x∈X}, with evaluation at ε and the admitted shifts, is a single behavioural realization of configuration, comparison and transformation. The map x↦B_x is onto B and its fibres are exactly the sufficient equivalence classes of Theorem 2. Every other observation- and continuation-preserving quotient maps uniquely onto B by sending its class of x to B_x; thus B is canonical for the specified operations and readings. This proves minimal sufficiency in that class, not a minimum number of universal axioms. Comparisons of several objects can be included by making their joint configuration the input and declaring the comparison as a readout. Metrics, algebraic operations and physical dynamics are not inferred from the encoding.

For example, with E₈ pair turns and exchanges, squared norm alone gives just one behavioural class on the 240 roots. Reading the first coordinate instead distinguishes '''+str(counts[1])+''' classes, exactly the possible first coordinate pairs; reading all eight gives 240. The underlying carrier has not changed. The required description has. This is the operational meaning of informational symmetry. [Atlas T2c; Pass 54]

'''
p=p0.read_text().replace('v0.3 · Pass 53 (governing construction compression)','v0.4 · Pass 54 (canonical relational realization)').replace('Atlas_2026-11-29_v0.3.md','Atlas_2026-11-29_v0.4.md')
# place after the common principle, before continuation
assert p.count('## II. Continuation and geometric completion')==1
p=p.replace('## II. Continuation and geometric completion',insert+'## II. Continuation and geometric completion')
p1.write_text(p)
section=f'''## Canonical relational realization (Pass 54)

**T2c — Behavioural realization and minimality.** For deterministic actions with labels in A, let ε denote the empty word, and write aw for a followed by w. B_x:A*→Y∪{{⊥}} takes each word to its observation or the separate inadmissibility marker. For total actions omit ⊥. B_x(ε)=O(x). If a is admitted at x, B_{{T_a x}}(w)=B_x(aw) by associativity of execution, including partial admissibility. Thus B=im(x↦B_x) is closed under the admitted shifts; its observation is evaluation at ε. For a partial action a, the shift is admitted iff B_x(a)≠⊥. This gives a well-defined realization without a hidden choice of representative. The kernel of x↦B_x is exactly T2's future equivalence. If q:X→Q is any surjective observation- and continuation-preserving quotient (including admissibility), then q(x)=q(y) implies B_x=B_y by induction on words. The function Q→B sending q(x)↦B_x is consequently well-defined, surjective, unique and intertwines the actions and observations. This is the canonical coarsest sufficient quotient for fixed operations and readouts. It is not a derivation of those inputs. A metric comparison may be included by admitting joint configurations as inputs and defining their distance as a readout; do not assume a pointwise quotient automatically preserves a two-point metric or an algebraic product.

**Concrete checks:** `grg_pass54_build.py` compares partition refinement against direct observation of every word of length ≤3 for all {ct:,} three-state total two-action binary-readout systems, and length ≤2 for all {cp:,} two-state partial two-action binary-readout systems, using a separate absorbing undefined state. In a system of N states (including any sink), iterative refinement stabilizes by depth N−1, because every strict refinement increases the number of classes and at most N classes exist. Thus the finite checks suffice for these test systems. For all 240 E8 roots with the original simultaneous pair turn J and exchange S, norm, first-coordinate and full-coordinate readouts give {counts[0]}, {counts[1]}, {counts[2]} classes respectively. The first-coordinate reading and one J step recover both first-pair coordinates, and J,S never mix different pairs, so equality of first pairs is precisely behavioural equality in that example. No new physical law or E8 classification asserted. Proof locator: `GRG_Foundational_Dependency_Audit_{date}_v0.32.md`, Pass 54. All T1–T8 addresses and previous claim pointers remain unchanged.

'''
a=a0.read_text().replace('v0.3.md` · 29 November 2026 · v0.3 · Pass 53','v0.4.md` · 29 November 2026 · v0.4 · Pass 54',1)
a=a.replace('## Theorem gates and outward expansion',section+'## Theorem gates and outward expansion',1)
a1.write_text(a)
# Preserve the original graph and complete source-index content exactly.
marker='## Original typed dependency graph (preserved)'
assert a.split(marker,1)[1]==a0.read_text().split(marker,1)[1]
assert all(f'**Theorem {i} ' in p for i in range(1,9))
append=f'''\n\n## Pass 54 — A canonical governing relational realization (29 November 2026)\n\nRead the v0.3 condensed construction, atlas and Pass 53 audit. Keep four governing groups, eight stable result addresses and the square-first E8/time spine. Add T2c to the paper and atlas: one operational description B_x(w)=O(T_w x) for all admitted words, extended by a separate undefined symbol for partial actions. Configuration is represented by the function, comparison by evaluation at the empty word, and continuation by the shift B_x(aw). The image of the description map is canonical: its fibres equal operational equivalence, and every other sufficient quotient admits a unique surjective intertwining map to it. The direct proof and hypotheses are given in the atlas. This is a genuine reduction to a canonical behavioural realization for fixed laws, not a claim that arbitrary metrics, algebraic products or dynamical laws follow from one bare relation. Joint-state readouts can encode multi-object comparisons, with appropriate preservation requirements.\n\nFresh checks: {ct:,} total three-state and {cp:,} partial two-state deterministic two-action binary-readout systems, direct finite word comparison against stable partition refinement; all assertions passed. The finite depth bound follows from strict partition refinement increasing class count. Independently enumerated the 240 doubled-coordinate E8 roots and checked their J,S action; norm-only, first-coordinate and complete-coordinate readouts yield {counts[0]}, {counts[1]}, {counts[2]} sufficient classes. Pair-preservation gives the first-coordinate proof; full coordinates separate all roots. This example shows that the underlying geometric object and its task-sufficient representation are different jobs. All prior graph and source-index bytes preserved, including the 638 source records, 41 modules and 81 edges; all eight theorem addresses retained. No original source changed or newly validated.\n\n- [x] Canonical governing relational realization and minimal-sufficiency proof.\n- [x] Partial admissibility and concrete E8 controls.\n- [x] Condensed paper v0.4 and atlas v0.4; all prior records retained.\n- [ ] Next: test which native square, golden, E8 and arithmetic construction data can be expressed faithfully in the relational realization, and which additional structures must be retained for their exact operations; then refine the compact paper.\n- [ ] Original source gaps and physical/analytic validation remain unchanged.\n'''
d1.write_bytes(d0.read_bytes()+append.encode());assert d1.read_bytes().startswith(d0.read_bytes())
for f in (p1,a1,d1):print(f, f.stat().st_size)
