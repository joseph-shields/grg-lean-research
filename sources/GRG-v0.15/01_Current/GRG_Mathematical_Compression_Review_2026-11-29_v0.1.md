# Generative Relational Geometry — Independence and compression review

Pass 43 · 29 November 2026 · v0.1

Inputs: Integrated Dependency Map v0.1 (41 modules, 81 links), governing-role crosswalk v0.1, foundational audit v0.20, original construction ledger v0.21 (638 records), and original `The_Dependency-Closure_Language_v1.0.md`, Chapter 12 and Theorems 4.15–4.22. No change to original source files, mathematical status or native model conditions. This is a module-level deletion and editorial consolidation review, not a proof of a universally unique minimal axiom system.

## 1. Deletion criterion and three roles

A description can be removed relative to a stated task only if the remaining description reconstructs the required operations, invariants and outputs. For a projection p:X→Y and a function f on X, f factors through p (on its image) iff p(x)=p(x') implies f(x)=f(x'). Necessity follows by substitution; sufficiency follows by defining the induced function on each fibre, which is well-defined by the condition. For dynamics require the same implication after every permitted transition, including matching admissibility, and for output preservation require equal output. This is not automatic from one scalar invariant. Full reconstruction of X requires injectivity, but task-specific preservation does not.

C, R and T are provisionally independent *roles in a typed specification*, not an encoding lower bound. For X={0,1}, an identity update with a constant sensor and the same update with a separating sensor yield different observational distinctions; hence the transition does not fix the comparison. With the separating sensor fixed, identity versus swap gives different futures; hence comparison does not fix the update. Bare configurations do not choose either. Domain cardinality and type must also be supplied (or encoded in the maps). A single relational encoding can package all three roles, so counting named objects is not invariant under encoding. The working minimum retains the three jobs, not an unproved universal count of primitives.

Retention: lift a path to an enlarged state (x,h) when the retained h is necessary for a future output or operation. If h is causally irrelevant to the declared task, quotient it out. A positive grade on a closed path cannot descend to the endpoint: empty path and nonempty closed path have the same endpoint but different grades. This preserves the original temporal construction without assuming physical mass or a clock rate from grade alone.

## 2. Exact graph compression versus proof compression

The transitive reduction of the *untyped reachability* DAG contains 71 links, compared with 81 in the original. The ten suppressed drawing links are SQ→GOLD, R→E8, T→TURN, R→WEIGHT, GRADE→TIME, SQ→MIX, R→OBS, C→COLL, T→COLL, R→MATCH. Every ancestor set is unchanged. These arrows may carry direct mathematical inputs (notably metric normalization and model weighting); preserve them in the typed proof map. A chain of mixed exact and conditional links is not a proof of the endpoint. No claim that those ten premises can be omitted. Drawing simplification only.

Original DCL Chapter 12 refutes unique normal forms: a→b and a→c with distinct terminal b,c. Termination alone gives existence, not uniqueness. Newman’s lemma requires local confluence too. In the finite set-valued dependency model, generated closure is unique, while an inclusion-minimal nonempty closed subset need not be unique. Such irreducibles are terminal strongly connected components (Theorem 4.15); closure sets are closed under union and intersection. The review therefore does not confuse unique generated closure with a unique deletion endpoint. A complete invariant preserved by reductions yields equivalence of endpoints, not necessarily identical presentations. This matters when consolidating the independent E8 construction routes.

## 3. Complete module review and publication grouping

The following 12 publication blocks consolidate exposition, not native domains. Each module is reviewed once, all 41 retained. The five open bridge nodes remain separate visible obligations. E8ALT is independent provenance and a possible alternative derivation, not a redundant theorem merely because it has a common target. Shared methods are cited rather than re-proved in each branch.

| Module | Publication block | Compression decision and protected input |
|---|---|---|
| C | 1 Specification | Retain domain and attribution; may encode in map types, not eliminate distinctions. |
| R | 1 Specification | Retain typed comparison/metric/observation, not inferred from T. |
| T | 1 Specification | Retain native rule, admissibility and composition, not inferred from R. |
| SQ | 2 Square and proportion | Prove identity once; ordered lengths and equal perpendicular reference needed for square interpretation. |
| SC | 2 Square and proportion | Merge exposition with SQ via explicit inverse; contrast cannot be discarded. |
| GOLD | 2 Square and proportion | Retain self-proportion condition; arbitrary lengths satisfy SQ without golden ratio. |
| MIX | 2 Square and proportion | Derive from nonnegative normalized pair; retain product premise, not true of all weights. |
| SIGN | 3 Signed carrier | Retain binary encoding, ordered sign pairs and original grid. |
| CODE | 3 Signed carrier | Reuse binary matrix identity and parity proof; selected P not forced by square alone. |
| E8 | 3 Signed carrier | Retain Construction A, normalization and isometry; root count alone insufficient. |
| E8ALT | 3 Signed carrier | Preserve independent diagonal route and additional lattice hypotheses; compare actual isometry. |
| TURN | 3 Signed carrier | Retain chosen compatible operation; roots alone do not choose a trajectory. |
| PATH | 4 Occurrence and time | Generic path composition once; endpoint equivalence does not preserve word. |
| GRADE | 4 Occurrence and time | Retain positive additive grade when supplied; not implied by closed path. |
| WEIGHT | 4 Occurrence and time | Retain declared finite projection and measure; log-cardinality not physical mass. |
| TIME | 4 Occurrence and time | OPEN physical weighting, calibration and coupling; preserve directional/curved construction. |
| INV | 5 Involution | Prove projection decomposition once over characteristic not two; not every sign encoding has this form. |
| QUOT | 6 Observation and memory | Reusable future-equivalence theorem; depends on input alphabet, outputs and admissibility. |
| MEM | 6 Observation and memory | Augment state only for future-relevant distinctions; passive archive is removable. |
| OBS | 6 Observation and memory | Separate invertible shear from singular projection; exact geometry example of quotient. |
| TIDAL | 6 Observation and memory | Retain native Jacobi equation, symmetric T, nonsingular X and conserved skew W; shape alone fails. |
| GRAV | 6 Observation and memory | OPEN physical metric/source identification, not inferred from observation. |
| CLOS | 7 Dependency closure | Reuse recursive propagation and SCC reduction; not interchangeable with dynamical future quotient. |
| ROUTE | 8 Cosmological routing | Reuse GOLD/MIX; retain original routing and sector assignments. |
| VAC | 8 Cosmological routing | Retain root weighting, factorization, A2 area and calibration; no product from marginals alone. |
| COSPH | 8 Cosmological routing | OPEN physical selection, energy and empirical bridges. |
| FLUID | 9 Native fluid models | Reuse state reduction criterion; retain inviscid ansatz and passive readout conditions. |
| AFFINE | 9 Native fluid models | Retain affine equation and domain; determinant and curl not finite-energy singularity proof. |
| SPIN | 10 Quantum and gauge | Reuse involution and quotient; retain Hamiltonian and measurement. |
| CHANNEL | 10 Quantum and gauge | Reuse GOLD and memory; reset model and dilation are separate premises. |
| GAUGE | 10 Quantum and gauge | Retain native phase and action/potential; geometry alone does not set dynamics. |
| DIV | 11 Arithmetic and recurrence | Prove Euclidean division/carry once; native modulus and base specified. |
| REC | 11 Arithmetic and recurrence | Derive quadratic identity from specified Uκ; Fibonacci and modulus selection conditional. |
| RECOVER | 11 Arithmetic and recurrence | Apply fibre/inverse test with actual word width and retained successor. |
| COLL | 11 Arithmetic and recurrence | Reuse ordered history and reflection; retain native parity rule and full integer lift. |
| COLLOPEN | 11 Arithmetic and recurrence | OPEN universal descent; finite prefixes do not close it. |
| REF | 12 Angular cancellation | Reuse DIV; chosen base, reflection versus antipode distinct. |
| ZETA | 12 Angular cancellation | Root-order partition and absolute convergence prove reciprocal zeta without requiring reflection base. |
| POLY | 12 Angular cancellation | Reuse reciprocal symmetry; primitive root product forces central zero, not first-coefficient estimate. |
| MATCH | 12 Angular cancellation | Retain boundary and graph edges; core compression preserves matching, tree restriction not always. |
| RHOPEN | 12 Angular cancellation | OPEN uniform Mertens or sufficient deficiency estimate. |

Note: REF→ZETA in Pass 42 is an expository construction route, not a necessary premise of the divisor-partition proof. INV→POLY is a shared symmetry method rather than a necessary invocation of the linear projectors. Keep original map and annotate these distinctions rather than silently altering arrows. Other arrows still need theorem-level premise checks. Twelve blocks do not assert twelve independent mathematical theories.

## 4. Explicit reconstruction and obstruction witnesses

Sum/contrast: s=a+b,d=a−b gives inverse a=(s+d)/2,b=(s−d)/2. Dropping d loses ordered information, e.g. (1,3) and (3,1). For u,r≥0,u+r=1, L=u²,B=2ur,M=r², recover u=L+B/2 and r=M+B/2, since u²+ur=u. Conversely arbitrary normalized (L,B,M) need not meet B²=4LM (e.g. (1/3,1/3,1/3)). So the three weights can be represented by one scalar on this restricted curve; the product law must stay. GOLD selects one point via an extra constraint.

Closure vs future identity: take mutual dependency 0↔1. Their generated closures are equal, but the separating observation O(0)=0,O(1)=1 makes them dynamically distinguishable even at time zero. Conversely with no dependency edges they have distinct closures; a constant sensor with identity dynamics makes them observationally equivalent. Neither quotient substitutes for the other. Exact observational equivalence depends on the declared task.

Carrier return vs occurrence: a four-turn loop evaluates to I, as does the empty word. A grade assigning one per turn gives 4 and 0. The grade is not recoverable from the evaluated map, but is recoverable from a retained ordered path. This is not a proof of a physical weighting law.

## 5. Verification and handoff

Run `python grg_pass43_verify.py` alongside the original map, crosswalk and this review. It checks module coverage, 638 title/ID preservation, reachability transitive reduction and finite examples of dependency closure and coordinate inverses. The original ledger is untouched. This review is a module-level editorial decision and selected mathematical witness audit, not an individual proof audit of every source. Next: theorem-level mathematical review, beginning with the square–code–E8–temporal spine, original conditions, precise source and derivation links; keep open physical interfaces explicit.
