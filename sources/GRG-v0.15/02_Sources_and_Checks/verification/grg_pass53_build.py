from pathlib import Path
import re
from itertools import product
from fractions import Fraction
from collections import Counter
p=Path('/mnt/data')
base='2026-11-29'
old=p/f'GRG_Condensed_Construction_{base}_v0.2.md'
oldatlas=p/f'GRG_Theorem_and_Source_Atlas_{base}_v0.2.md'
oldaudit=p/f'GRG_Foundational_Dependency_Audit_{base}_v0.30.md'
new=p/f'GRG_Condensed_Construction_{base}_v0.3.md'
newatlas=p/f'GRG_Theorem_and_Source_Atlas_{base}_v0.3.md'
newaudit=p/f'GRG_Foundational_Dependency_Audit_{base}_v0.31.md'
# Use the already refined paper as source, preserving its claims and their atlas addresses.
s=old.read_text()
s=s.replace('v0.2 · Pass 52 (theorem refinement)','v0.3 · Pass 53 (governing construction compression)').replace('GRG_Theorem_and_Source_Atlas_2026-11-29_v0.2.md','GRG_Theorem_and_Source_Atlas_2026-11-29_v0.3.md')
s=s.replace('Each numbered result has an atlas entry containing its hypotheses, detailed derivation locations and links to the wider research. Each theorem states what is preserved, what changes and what must be retained. Additional construction conditions are stated where first used.','Four governing constructions contain eight numbered results (T1–T8), whose stable atlas addresses retain the detailed proofs. The division into four is editorial; the reduction of the common recoverability argument is mathematical. Additional construction conditions are stated where first used.')
s=s.replace('## 1. The whole and its difference','## I. Identity and sufficient description\n\n### The whole and its difference').replace('## 2. The law of sufficient description','### The law of sufficient description').replace('## 3. Continuation without loss of identity','## II. Continuation and geometric completion\n\n### Continuation without loss of identity').replace('## 4. Completion of the carrier','### Completion of the carrier').replace('## 5. Why the past can carry additional weight','## III. Retention and geometric response\n\n### Why the past can carry additional weight').replace('## 6. From retained order to geometric response','### From retained order to geometric response').replace('## 7. Arithmetic continuation and the square-root balance','## IV. Arithmetic resolution and balance').replace('## 8. The construction in one view','## The construction in one view')
s=s.replace('They are not asserted to be a minimum independent axiom set. [Atlas T2]','These roles specify one operational construction (X,O,{T_i}), with metric or other comparison data declared when needed. They need not be separately encoded. The same configuration and transformations admit different observations, and the same configuration and observation admit different transformations; neither choice follows from the other.\n\n**Common recoverability principle.** If a reduced description p is fixed and all required future readings define m distinct classes within a fibre of p, retaining their class label is necessary and sufficient for those readings on that fibre. If m is finite, exactly ⌈log₂m⌉ fixed-length bits suffice and fewer cannot. For a quotient that must itself evolve, include p among the required observations and use all admissible future words. This is the common proof behind the temporal information comparison and the linear response quotient below. [Atlas T2; T5b; T6c; Pass 53]')
s=s.replace('Further, at a fixed reduced state let m be the number of equivalence classes of histories distinguishable by the admitted future readings of Theorem 2. Any sufficient fixed-length binary record requires at least ⌈log₂m⌉ digits; this bound is attained by numbering the classes. The unrounded log₂m is their information capacity.','A positive path grade cannot factor through geometric endpoint or finite group evaluation when a nonempty loop and the empty path have the same evaluation but different grades. This is the fibre obstruction of Theorem 2. Its finite recoverability principle gives the information capacity log₂m and fixed-length cost ⌈log₂m⌉ for m distinguishable history classes.')
s=s.replace('This is the orthogonal representative of the sufficient quotient, now in a linear response setting.','On A the common readout R_1 has kernel N, so two directions give equal common readout exactly when their difference lies in N. The quotient A/N is thus a specific instance of Theorem 2’s fibre factorization (with no additional future operations specified); A⊖N is its unique orthogonal representative.')
s=s.replace('The central optimization is exactly','The central optimization is the same ordered-square difference of Theorem 1 evaluated at a=√(x/m), b=√m, so ab=√x:')
s=s.replace('The linear cost in m is the decisive improvement: a quadratic cost m² balanced against x/m would instead give the x^{2/3} scale.','The linear cost in m is the decisive improvement. More generally for q>0, minimizing x/m+m^q over positive real m gives m=(x/q)^(1/(q+1)) and minimum (q+1)(x/q)^(q/(q+1)); a quadratic cost gives the x^{2/3} scale, a linear cost the x^{1/2} scale. The exponent is set by the supplied accumulation law, not selected by the square alone.')
s=s.replace('Theorems 1–8 supply the compact centre','The four governing constructions and their eight subordinate results supply the compact centre')
# Move repeated exposition to the already indexed atlas; retain hypotheses and results.
s=s.replace('A whole may retain distinctions invisible to its reduced description. We develop that observation through the ordered square, golden recurrence, a rank-eight root carrier, and the distinction between a returned configuration and its realized history. Two independent constructions recover the same E₈ lattice. A finite information comparison quantifies the additional defining relationships of retained paths; ordered transport realizes residual orientation in a curved metric. The same principles of resolution and retention organize arithmetic continuation and a compressed explanation of the theta-lift mechanism for the Riemann hypothesis. The framework separates the mathematics of a sufficient description from the physical laws that choose its continuation. Its central geometric objective is to explain how the past can carry more defining information than the directional future.','A whole may retain distinctions invisible to its reduced description. From the ordered square we develop golden recurrence, two equivalent E₈ constructions and retained occurrence. Sufficient description quantifies the informational weight of the past; ordered transport realizes residual orientation in curved geometry. Arithmetic carry and theta-lift balance provide a separate mathematical application. The conditions selecting physical dynamics remain distinct from these constructions.')
s=s.replace('Take two distinct reference points. Their directed difference has an opposite; their midpoint is the unique point equally displaced in opposite directions. In a Euclidean plane, a perpendicular direction of equal length completes the square reference. Direction is a specified relation; orientation is the configuration of directions around a reference. The mathematics begins by comparing two ordered lengths within that reference.','Two distinct reference points determine opposite directions and their unique midpoint. In a Euclidean plane, an equal perpendicular direction completes the square reference. Direction specifies a relation; orientation describes the configuration of directions.')
s=s.replace('The proof is expansion and inversion, followed by solving A²=1−A. The equal perpendicular square supplies the reference; the extra self-proportion condition selects the golden division. The whole and its signed difference recover the original order. A whole-only reading is not injective. The next question is whether an omitted distinction matters to continuation.','Expansion, inversion and A²=1−A prove the identities. The self-proportion condition selects the golden division. The whole alone loses the signed order; the next question is whether that loss matters. ')
s=s.replace('The original affine history construction represents an integral grade by a split abelian extension of Q(E₈); in the specified affine completion the pure grade is δ, not the additional simple root δ−θ.','An integral grade extends Q(E₈) by a split abelian summand; in the specified affine completion the pure grade is δ, not δ−θ.')
s=s.replace('Arrows in this overview denote construction or explanatory organization; the precise logical dependencies and additional hypotheses are in the atlas. The arithmetic and geometric routes are not asserted to be identical. The governing thread is a description that retains the distinctions required for its continuation. The four governing constructions and their eight subordinate results supply the compact centre from which the source-specific derivations can be expanded outward. Solid arrows are explanatory or construction routes, not implications without the stated conditions. Fluid and Collatz work remain supplemental. No construction is deleted by omission from the compressed narrative.','Arrows organize the construction; they are not unconditional implications. The atlas preserves the precise dependencies, hypotheses and all omitted derivations, including the supplemental fluid and Collatz work.')
new.write_text(s)
# Atlas append, preserving original proof and graph/record index byte-for-byte.
a=oldatlas.read_text()
a=a.replace('GRG_Condensed_Construction_2026-11-29_v0.2.md` · 29 November 2026 · v0.2 · Pass 52','GRG_Condensed_Construction_2026-11-29_v0.3.md` · 29 November 2026 · v0.3 · Pass 53',1).replace('The condensed paper contains eight overarching theorem groups, not eight independent axioms.','The condensed paper contains four governing constructions with eight stable subordinate theorem addresses, not four independent axioms.',1)
index='''## Governing construction reduction (Pass 53)

| Governing construction | Stable result addresses | What is shared | What must still be supplied |
|---|---|---|---|
| I Identity and sufficient description | T1, T2 | Whole/contrast; fibre recoverability and operational congruence | Ordered real scalars, geometry for square, observations and admitted actions |
| II Continuation and geometric completion | T3, T4 | Recoverable update and carrier symmetry | Golden copy rule; separately binary comparison, rank-eight metric and reflection generators |
| III Retention and geometric response | T5, T6 | Fibre obstruction, sufficient history and common-readout quotient | Positive grade, admitted history readings, metric and probe laws |
| IV Arithmetic resolution and balance | T7, T8 | Counting and square-cost balance | Prime-power valuation, external divisibility/size and accumulation estimates, analytic criterion |

**Actual logical reuse:** T5a is a negative instance of T2b (grade differs on the same evaluation fibre). T5b is its finite encoding consequence. T5c specializes T5b to independently chosen turns of T4. T6c is T2b on the constrained common-response domain A, with the additional Hilbert orthogonal splitting. T8's final optimization uses T1b with a=√(x/m), b=√m; the improved linear cost is still an imported premise. T7 and T8 share a positive-part ramp, not a proof of the global estimates. T3 does not entail T4: nonfixed golden contrast contracts and cannot be faithfully conjugated to finite periodic turn dynamics. Neither T1 nor T2 chooses the E8 metric, copy rule, physical clock or external theta-lift estimates. The four groupings are editorial, not a universal minimal axiom count.

**New Pass 53 proof pointers:** D++ = `GRG_Foundational_Dependency_Audit_2026-11-29_v0.31.md`, Pass 53; `grg_pass53_build.py` replays finite operational congruence and ordered-square checks. For an evolving quotient include the reduced readout in O and apply all future words; a fibrewise class label alone suffices for specified readings on that fibre, not necessarily for all successor states. The cost generalization x/m+m^q has a unique minimum at m=(x/q)^(1/(q+1)) for q>0 (derivative sign changes once). These proof pointers supplement, rather than replace, the 23 earlier claim-level entries. The original typed graph and source-record index are unchanged.

'''
a=a.replace('## Theorem gates and outward expansion',index+'## Theorem gates and outward expansion',1)
a=a.replace('The paper remains eight theorem groups. This finer index','The eight stable theorem addresses are retained within the four groups. This finer index',1)
newatlas.write_text(a)
# Verify finite operational equivalence independently against all partitions of a 3-state domain.
X=range(3); maps=list(product(X, repeat=3)); obs=list(product(range(2),repeat=3)); partitions=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def relation(labels): return {(i,j) for i in X for j in X if labels[i]==labels[j]}
checks=0
for f,g in product(maps,repeat=2):
 for O in obs:
  rel=relation(O)
  while True:
   nxt={(i,j) for i,j in rel if (f[i],f[j]) in rel and (g[i],g[j]) in rel}
   if nxt==rel: break
   rel=nxt
  candidates=[]
  for P in partitions:
   r=relation(P)
   if r<=relation(O) and all((f[i],f[j]) in r and (g[i],g[j]) in r for i,j in r): candidates.append(r)
  assert rel in candidates and all(r<=rel for r in candidates)
  checks+=1
# Exact rational square re-use, with x=(ab)^2 and m=b^2.
count=0
for i,j in product(range(1,31),repeat=2):
 a0,b0=Fraction(i,7),Fraction(j,11); x=(a0*b0)**2; m=b0*b0; root=a0*b0
 assert x/m+m-2*root==(a0-b0)**2==(m-root)**2/m
 count+=1
# All original record rows and dependency rows preserved exactly.
marker='## Original typed dependency graph (preserved)'
assert oldatlas.read_text().split(marker,1)[1]==a.split(marker,1)[1]
rows=re.findall(r'^\| ([A-Z][A-Z0-9]*) \|',a.split(marker,1)[1].split('## Complete source-record index',1)[0],re.M)
assert len(rows)==41, len(rows)
record_text=a.split('## Complete source-record index',1)[1].split('## Validation',1)[0]
# Preserve exact source rows rather than infer IDs from variable formats.
record_rows=[line for line in record_text.splitlines() if re.match(r'^\| [A-Z][A-Z0-9]*\d+ \|',line)]
assert len(record_rows)==638, len(record_rows)
assert len(re.findall(r'\[Atlas T[1-8](?:[^\]]*)\]',s))==8
assert checks==5832 and count==900
append=f'''\n\n## Pass 53 — Four governing constructions and shared recoverability (29 November 2026)\n\nAuthor requested reduction of the eight overarching theorem groups. Read the existing v0.2 paper, atlas and v0.30 audit. Created v0.3 of paper and atlas with four governing constructions I identity/description (T1–2), II continuation/carrier (T3–4), III retention/response (T5–6), IV arithmetic/balance (T7–8). Retain all eight addresses and all 23 previous proof pointers. Square-first order, E8 before the temporal application, Riemann as major arithmetic chapter. No original source changed.\n\nActual mathematical compression: T2 fibre factorization proves the obstruction to descending positive occurrence through a closed geometric evaluation (T5a) and finite information capacity (T5b); numbering m classes attains ceil(log2 m) bits. Include the projection among required readings for an evolving quotient, and take all future words, not just the present fibre. T6c reduces to this criterion on the constrained common-response space A: R_1|A has kernel N, and equality of readout is precisely equality modulo N; the Hilbert orthogonal representative is additional structure. The square difference identity of T1b specializes to T8's balance by a=sqrt(x/m), b=sqrt(m), ab=sqrt(x). For q>0 the derivative of x/m+m^q has the sign of q m^(q+1)−x, hence unique minimizer (x/q)^(1/(q+1)) and minimum (q+1)(x/q)^(q/(q+1)). External accumulation cost and extraction estimates remain inputs. These are exact reuse relations, not a derivation of one application from another. The golden recurrence and E8 finite root orbit remain independently selected (nonfixed golden contraction precludes a faithful conjugacy to a periodic permutation).\n\nThree descriptive roles remain: configurations, comparisons/readouts, transformations. A single structured object can package them. On X={{0,1}}, T=identity with O=constant versus O=identity gives different sufficient quotients; on the same X and O=constant, T=identity versus T=swap gives different dynamics. These witnesses show that one specified role does not determine another, not a universal minimum number of primitives. Four theorem groups are a presentation architecture, not a minimal-axiom theorem.\n\nFresh verification: {checks} three-state deterministic two-action binary-readout systems compared with all five partitions; each computed congruence is the coarsest admissible one. {count} exact rational square-root-balance instances. All 41 graph nodes and 638 source rows preserved, and original graph/index bytes unchanged (including 81 original links). All eight atlas addresses present. Prior audit byte-for-byte prefix. No new physical validation or new proof of the external Riemann estimates; prior source gaps remain.\n\n- [x] Four governing groups, stable eight results and original detailed atlas.\n- [x] Exact shared recoverability proof and square-balance specialization.\n- [x] Explicit non-identification of independent laws and conditional hypotheses.\n- [ ] Next: test the governing construction against concrete examples and tighten theorem statement/proof distinction, then refine presentation.\n'''
newaudit.write_bytes(oldaudit.read_bytes()+append.encode())
assert newaudit.read_bytes().startswith(oldaudit.read_bytes())
print('Verified',checks,count,len(rows),len(record_rows));print('Paper words',len(s.split())); print(new,newatlas,newaudit)
