# Generative Relational Geometry — Integrated dependency map

Pass 42 · 29 November 2026 · v0.1

The original 638-record ledger and Pass 41 crosswalk are immutable. This is a typed module-level dependency graph, not 638 individually established derivations. References are to prior audit pass/section numbers and original ledger IDs. An exact edge presupposes the stated conditions; conditional edges carry additional mathematical or model premises; open bridges are tasks, not accepted deductions. Shared roles or analogies do not create implication arrows. The family index is navigation only; native details and proof status remain in the ledger.

## Typed graph

| Node | Inputs | Type | Mathematical job / additional premises | Audit | Record anchors |
|---|---|---|---|---|---|
| C | — | role | Distinguishable configurations with declared domain and attribution; not a geometry selector. | 41.1 | D01 F01 F03 |
| R | — | role | Specified comparison, metric, dependency or observation relation; these are typed separately. | 41.1 | D06 D16 D17 |
| T | — | role | Specified admissible labelled transformations and composition. | 41.1 | D02 H03 |
| SQ | C R | exact | Positive ordered lengths a,b, perpendicular equal-scale reference for square geometry; (a+b)^2=4ab+(a-b)^2. Equal-side equality iff a=b. | 24; 41.3 | G01 K26 T18 |
| SC | SQ | equivalence | Over real scalars, (a,b) ↔ (a+b,a-b); inverse halves. Contrast cannot be dropped in general. | 24; 41.2 | K18 H30 T09 |
| GOLD | SQ SC | conditional | Declare normalized whole and golden self-proportion; then r=1/(2φ), D=1−2r=4r²=φ⁻². Square alone does not choose this proportion. | 24; 34.1 | G13 J10 M15 |
| SIGN | SQ T | conditional | Retain original ordered signs and paired occupancy; supply binary encoding and original grid. | 25; 27.2 | M01 M02 K27 L11 L12 |
| CODE | SIGN | exact | Select complete one-versus-three P=J4−I4 over F2; P²=I; systematic [I4|P] has weight enumerator 1+14t⁴+t⁸, doubly even self-dual. P choice explicit. | 27.2 | L13 L14 L15 |
| E8 | CODE R | exact | Construction A with Euclidean normalization and explicit coordinate isometry gives 112 integer and 128 half-coordinate roots. | 27.3 | L17 L18 M04 |
| E8ALT | C R | conditional | Independent diagonal/midpoint root construction; lattice uniqueness under positive definite even unimodular rank eight premise, not just count. | 27.3; 28 | L20 L21 OV15 |
| TURN | E8 T | exact | Specified root-compatible J and S; J⁴=I, root cycles; compare alternative root-step walk under its admitted rule. | 27.4 | M18 M19 L24 |
| PATH | C T | exact | Labelled composable paths, evaluation of operations and ordered history. Endpoint equality may identify different paths. | 41.2 | LC01 LC04 M29 M30 |
| GRADE | PATH TURN | conditional | Add declared positive additive traversal grade. Closed carrier turn then has nonzero grade; it cannot factor through endpoint evaluation. Physical duration not fixed. | 26; 41.3 | M31 M33 T24 T26 |
| WEIGHT | GRADE R | conditional | For finite fibres of a specified projection, log2 fibre cardinality measures extra distinction capacity; not a physical mass or time weighting by itself. | 26.3; 41.3 | F24 T19 M29 |
| TIME | GRADE WEIGHT GOLD | open bridge | Original directional-future/curved-past model: establish common physical weight, calibration and coupling to geometry. No implication of physical asymmetry solely from count. | 26; 33; 41.3 | T01 T06 T17 T19 |
| INV | C R T | exact | For a linear involution S over characteristic ≠2, P±=(I±S)/2 decompose into invariant and sign-reversed components. | cross-index; 28 | K08 M11 OV17 |
| QUOT | C R T | exact | For declared deterministic observations and common input alphabet, equality of all finite-word outputs is coarsest transition-compatible output quotient; compare admissibility for partial actions. | 40.2 | F05 H13 O24 RD17 |
| MEM | QUOT PATH | exact | State augmentation can retain active history; passive unused archive can be omitted for future outputs. Distinct continuation after memory erasure witnesses need. | 40.3–4 | DD04 DD06 DD10 DD15 |
| CLOS | C R | exact | Set-valued dependency on finite carrier; repeated adjunction yields least closed superset, equality of single-element closures is mutual reachability. | 40.1 | LC09 LC10 LC11 |
| MIX | SQ SC | exact | For normalized nonnegative product pair (u,r), weights u²,2ur,r² obey W_B²=4W_LW_M. Inverse by square roots. Product premise explicit. | 32.2 | CO05 CO06 CO07 |
| ROUTE | GOLD MIX T | conditional | Given original routing K and sector assignments, Ω_b=D/8, Ω_DM=D(1+D)/2. Model identifications not independent measurements. | 34.1–2 | CO08 CO09 CO10 |
| VAC | ROUTE E8 | conditional | Root-local weight r, 240-fold factorization, A2 primitive area √3, selected topology and boundary calibration imply q=r^240/(2√3). Correlated counterstate defeats factorization from marginals. | 34.2–3 | CO19 CO20 CO23 CO25 M28 |
| COSPH | VAC TIME | open bridge | Physical vacuum selection, energy calibration, dynamics/perturbation response and independent empirical comparison require native premises and tests. | 34; 32 | CO12 CO15 CO16 CO21 CO22 CO30 |
| OBS | QUOT R | exact | Projection (x,y,z)→(x,y,εz) is invertible for ε>0 and loses depth for ε=0; ordinary shear remains invertible. | 29.2 | O12 O13 O14 |
| TIDAL | INV QUOT | conditional | Nonsingular Jacobi Xddot=−TX, symmetric T, fixed parallel axes: G=XᵀX and constant skew W reconstruct X up to initial orthogonal factor, then T. G alone insufficient. | 29.3 | OV16 OV17 OV18 OV19 |
| GRAV | TIDAL OBS | open bridge | Native gravitational dynamics, physical metric/clock calibration and actual source identification not consequences of readout compression alone. | 29.4; 30 | GR04 GR08 GR21 GR29 |
| FLUID | C R T | conditional | Native inviscid shallow-water ansatz gives Hdot=Q−H², Qdot=−4HQ, Q=Ω²+gb; reduced closed state for passive radial response. | 35.2 | HY06 HY07 HY08 |
| AFFINE | C R T | conditional | Specified affine Navier–Stokes solution has unit deformation determinant and growing curl, infinite energy on R³; not admissible finite-energy singularity. | 35.3 | HY11 HY12 HY13 HY14 |
| SPIN | INV QUOT | conditional | Declared two-spin exchange Hamiltonian and local measurements: equal marginals/energy, distinct joint phase produces opposite later polarizations. | 36.2 | AT15 AT16 AT17 AT18 AT19 |
| CHANNEL | GOLD INV MEM | conditional | Specified dephasing λ=−D with involutive dilation; fresh/reused environment yields λ^n vs alternating 1,λ. Partial-reset recurrence requires reset model. | 36.3 | AT23 AT24 AT25 |
| GAUGE | R T | conditional | Native phase, action and potentials; gauge invariance, smooth curvature limit, Schrödinger reconstruction with stated assumptions. | 36.4 | QU04 QU05 QU06 QU07 QU18 |
| DIV | C T | exact | Euclidean division βr=qd+r′, quotient and remainder composition with ordered carries. | 37.1 | RD01 RD02 RD03 |
| REC | DIV R | conditional | Specified Uκ(a,f)=(f,a+κf), det −1; quadratic invariant changes sign; κ=1 Fibonacci. Polynomial residue recurrence conditional on modulus. | 37.2–3 | RD06 RD24 RD25 |
| RECOVER | DIV QUOT | exact | Word width and complementary readings: explicit inverses under injectivity; retain successor or missing coordinate when needed. | 37.4–5 | RD15 RD16 RD26 |
| COLL | C T PATH | conditional | Native shortcut Collatz and shifted integer x=n+1; x=2^a m→3^a m, reflection mod 2^a+3^a; ordered affine parity carry and finite prefix test. | 38.1–3 | CL01 CL03 CL06 CL19 CL22 |
| COLLOPEN | COLL MEM | open bridge | Universal positive eventual descent requires all-history proof; finite compatible prefixes, residue return and finite checks are insufficient. | 38.4 | CL18 CL23 CL25 |
| REF | DIV | exact | Choose β=2q−1: reflected residue and complementary digits. Angular reflection conjugates; antipodal half-turn negates. | 39.1 | RD27 RH01 RH03 |
| ZETA | REF R | exact | Primitive-root divisor partition gives μ; absolute convergence Re(s)>1 gives reciprocal zeta; no extension by square summability. | 39.2 | RH04 RH05 RH07 RH14 |
| POLY | ZETA INV | exact | Finite primitive-root product anti-reciprocal; center coefficient zero, first coefficient −M(X); coefficient hierarchy. | 39.3 | RD29 RH06 |
| MATCH | ZETA R | exact | Odd squarefree dyadic boundary, three-prime replacement and core-flow equivalent matching; restricted tree loses edges. | 39.4–5 | RH20 RD28 |
| RHOPEN | POLY MATCH | open bridge | Required uniform Mertens bound or sufficient matching deficiency bound; local symmetry and finite certificates do not give estimate. | 39.5–6 | RH10 RD30 |

## Reading the graph

The central spine is SQ → SIGN → CODE → E8 → TURN, together with PATH → GRADE → WEIGHT → TIME. GOLD connects to MIX/ROUTE and CHANNEL, with native assumptions. TIME, COSPH, GRAV, COLLOPEN and RHOPEN are unresolved bridges, not theorems derived from their parents. E8ALT is an independent construction route, not an alternative consequence of CODE. QUOT and CLOS are distinct notions of identity. Neither can automatically substitute for the other.

## Source-record navigation (all 638 identifiers)

The family-to-module assignment is deliberately coarse; each source retains its exact original title and individual statement in the source ledger. A module listed below is a candidate location, not a claim that every record is a premise or consequence of it.

| Record | Original title | Candidate module(s) |
|---|---|---|
| D01 | Transformation and Consequence | SQ QUOT |
| D02 | Identity / Anti-Symmetry | SQ QUOT |
| D03 | Intrinsic / Extrinsic | SQ QUOT |
| D04 | Bitrinsic | SQ QUOT |
| D05 | Polytrinsic Description | SQ QUOT |
| D06 | Relative Frame | SQ QUOT |
| D07 | Polytopic Relationship | SQ QUOT |
| D08 | Numerical Certainty / Numerical Classification | SQ QUOT |
| D09 | Fixed units and exchanged pairs | SQ QUOT |
| D10 | Unknown-board / domino counting | SQ QUOT |
| D11 | Directional Collapse (earlier Unitrinsic Direction) | SQ QUOT |
| D12 | Directional Release | SQ QUOT |
| D13 | Scale-Relative Motion | SQ QUOT |
| D14 | Informational Symmetry (IS-001) | SQ QUOT |
| D15 | Complete Uncertainty | SQ QUOT |
| D16 | Direction / Orientation | SQ QUOT |
| D17 | Observation | SQ QUOT |
| D18 | Descriptive and physical constraint | SQ QUOT |
| D19 | Levitas / Gravitas | SQ QUOT |
| G01 | Square-first directional reference | SQ GOLD |
| G02 | Rectangle recovery | SQ GOLD |
| G03 | Triangle / pitch / transmission | SQ GOLD |
| G04 | Circle / sphere / angular closure | SQ GOLD |
| G05 | Rhombus deformation invariant | SQ GOLD |
| G06 | Primitive Powers | SQ GOLD |
| G07 | Ordered quadratic classes | SQ GOLD |
| G08 | Reciprocal Square / Perimeter Powers | SQ GOLD |
| G09 | Replication invariance | SQ GOLD |
| G10 | π readouts and angular refinement | SQ GOLD |
| G11 | Opposite-corner classes | SQ GOLD |
| G12 | Boundary vs remainder vs whole | SQ GOLD |
| G13 | Golden division, Fibonacci and spiral | SQ GOLD |
| M01 | Signed square / Klein four decomposition | SIGN E8 TURN GRADE |
| M02 | OLD/NEW/COMBINED/SUMMED and other matrix versions | SIGN E8 TURN GRADE |
| M03 | Four-slot comparison and Hamming completion | SIGN E8 TURN GRADE |
| M04 | E8 root construction and alternative routes | SIGN E8 TURN GRADE |
| M05 | E8 role exchange and product geometries | SIGN E8 TURN GRADE |
| M06 | Clifford / Pauli / even-spacetime recovery | SIGN E8 TURN GRADE |
| T01 | Directional future / curved past / temporal weighting | PATH GRADE TIME |
| T02 | Two opposed sine waves / phase mismatch | PATH GRADE TIME |
| T03 | Helix / phase vs occurrence / clock | PATH GRADE TIME |
| T04 | Soundtime / canonical continuous carrier | PATH GRADE TIME |
| T05 | Personal Relativity / observer history | PATH GRADE TIME |
| O01 | Parallax / observation / directional compression | OBS QUOT |
| O02 | Simplics and causal reconstruction | OBS QUOT |
| O03 | Holonomy / tidal and source reconstruction | OBS QUOT |
| P01 | Hydrodynamics / transport and deformation | GRAV FLUID SPIN |
| P02 | Motion and history feedback | GRAV FLUID SPIN |
| P03 | Mechanical coupling / hidden-state activation | GRAV FLUID SPIN |
| P04 | Action / admissibility / boundary | GRAV FLUID SPIN |
| P05 | Heat, elasticity, waves and EM | GRAV FLUID SPIN |
| P06 | Quantum phase, joint state, spin, records, Bell | GRAV FLUID SPIN |
| P07 | Hydrogen, molecules and collective modes | GRAV FLUID SPIN |
| P08 | Gravity and universal response | GRAV FLUID SPIN |
| P09 | Light/boundary/matter; coupling and mass | GRAV FLUID SPIN |
| P10 | Black holes, orbital residuals and galaxies | GRAV FLUID SPIN |
| C01 | Cosmological constant and carrier | COSPH VAC |
| C02 | Spacetime / Eversive Space / CCC | COSPH VAC |
| C03 | Expansion and directional recession | COSPH VAC |
| C04 | Cosmic routing / hot universe / perturbations | COSPH VAC |
| N01 | Number Ocean / Residue Dynamics | DIV COLL ZETA CLOS MEM |
| N02 | Collatz | DIV COLL ZETA CLOS MEM |
| N03 | Riemann | DIV COLL ZETA CLOS MEM |
| N04 | Incompleteness / completeness | DIV COLL ZETA CLOS MEM |
| N05 | Cellular dynamics and computational applications | DIV COLL ZETA CLOS MEM |
| F01 | Systemhood / attribution closure | QUOT MEM PATH |
| F02 | Systemhood decomposition | QUOT MEM PATH |
| F03 | Denotational Persistence | QUOT MEM PATH |
| F04 | Equation as operational normal form | QUOT MEM PATH |
| F05 | Context-faithful self-description / one-register no-go | QUOT MEM PATH |
| F06 | Universal incidence / whole-shift | QUOT MEM PATH |
| F07 | Spectral weight / two-sided factor of two | QUOT MEM PATH |
| F08 | Universal Boundary / mixed-sector observation | QUOT MEM PATH |
| F09 | Bounded Possibility / container as relational operator | QUOT MEM PATH |
| F10 | Body Before the Particle | QUOT MEM PATH |
| F11 | Principle of Equivalent Action (PEA) | QUOT MEM PATH |
| F12 | Principle of Logical Action (PLA) | QUOT MEM PATH |
| F13 | Abelian and non-Abelian holonomy reconstruction | QUOT MEM PATH |
| F14 | Admissibility before Informational Least Action | QUOT MEM PATH |
| F15 | Structural Weight Before Probability | QUOT MEM PATH |
| F16 | Weight–phase field reconstruction | QUOT MEM PATH |
| F17 | Self-sculpting terrain field | QUOT MEM PATH |
| F18 | Occurrence order / Cohomological Age | QUOT MEM PATH |
| F19 | System-Preserving Descent / cluster closure | QUOT MEM PATH |
| F20 | Measured causal spacetime / three-space closure | QUOT MEM PATH |
| F21 | Behavioural localization and descent | QUOT MEM PATH |
| F22 | Resolution / Levitas / Gravitas | QUOT MEM PATH |
| F23 | Mechanical observation / persistent receiver record | QUOT MEM PATH |
| F24 | Future-distinction count / retention diagnostic | QUOT MEM PATH |
| F25 | E8 one-reference observer quotient | QUOT MEM PATH |
| F26 | Hysteresis / Preisach retained history | QUOT MEM PATH |
| F27 | Damage / fracture scar | QUOT MEM PATH |
| F28 | E8 topological wound / local seal | QUOT MEM PATH |
| F29 | Quantum local/global boundary | QUOT MEM PATH |
| F30 | Trained response / recurrence test | QUOT MEM PATH |
| H01 | Typed semantic compression | SC QUOT CLOS |
| H02 | Unique frozen footprint / normal form | SC QUOT CLOS |
| H03 | Execution category | SC QUOT CLOS |
| H04 | Quotient execution / universal factorization | SC QUOT CLOS |
| H05 | Order–topology correspondence | SC QUOT CLOS |
| H06 | Infimal path cost | SC QUOT CLOS |
| H07 | Observable reconstruction | SC QUOT CLOS |
| H08 | Absolute reconstruction / diagonal limit | SC QUOT CLOS |
| H09 | Quadratic hinge / closure defect | SC QUOT CLOS |
| H10 | Helmholtz–Vainberg reconstruction | SC QUOT CLOS |
| H11 | Trail / forced chirality | SC QUOT CLOS |
| H12 | Metallic closure branches / cross-sector rigidity | SC QUOT CLOS |
| H13 | Coarsest lossless task quotient | SC QUOT CLOS |
| H14 | Process objects | SC QUOT CLOS |
| H15 | Objecthood and behavioural margin | SC QUOT CLOS |
| H16 | Physical compiler identifiability | SC QUOT CLOS |
| H17 | Superposition / compact phase sector | SC QUOT CLOS |
| H18 | Invariant weight versus statistical record | SC QUOT CLOS |
| H19 | Boundary closure lattice / topological frame | SC QUOT CLOS |
| H20 | Dynamical descent versus selection | SC QUOT CLOS |
| H21 | Temporal separation to phase | SC QUOT CLOS |
| H22 | Realised time / detection depth | SC QUOT CLOS |
| H23 | Oriented two-state cell / Cassini invariant | SC QUOT CLOS |
| H24 | Three-role closure / A2 plane plus normal | SC QUOT CLOS |
| H25 | Two successive readings recover both slots | SC QUOT CLOS |
| H26 | Hidden-half activation / Fibonacci detectability | SC QUOT CLOS |
| H27 | Affine binary record construction | SC QUOT CLOS |
| H28 | Widening-vessel reconstruction | SC QUOT CLOS |
| H29 | Material account / release and flight | SC QUOT CLOS |
| H30 | Total, gap and normalized imbalance | SC QUOT CLOS |
| H31 | General real-linear planar composition | SC QUOT CLOS |
| H32 | Mode normalization crosswalk | SC QUOT CLOS |
| H33 | Signed finite response | SC QUOT CLOS |
| H34 | Coupled-mode kinetic and restoring matrices | SC QUOT CLOS |
| H35 | Reciprocal radius and even dilaton | SC QUOT CLOS |
| H36 | Native Collatz block and additive history | SC QUOT CLOS |
| J01 | Point primitive / mountain summit | SQ GOLD PATH |
| J02 | Biased Direction / functional absence | SQ GOLD PATH |
| J03 | Midpoint configuration / directional exhaustion | SQ GOLD PATH |
| J04 | Equal angular refinement | SQ GOLD PATH |
| J05 | Direction count versus coordinate dimension | SQ GOLD PATH |
| J06 | Loop of Evolution | SQ GOLD PATH |
| J07 | Speedometer–odometer construction | SQ GOLD PATH |
| J08 | Shared-edge square unfolding | SQ GOLD PATH |
| J09 | Geometric Fibonacci tiling | SQ GOLD PATH |
| J10 | Whole–part self-proportion / geometric mean | SQ GOLD PATH |
| J11 | Dyadian / Dyadic Radian | SQ GOLD PATH |
| J12 | Circle minimal sufficiency / equal-arc accounting | SQ GOLD PATH |
| J13 | Lathe isotropy construction | SQ GOLD PATH |
| J14 | Original 64/400/401 notebook approximation | SQ GOLD PATH |
| J15 | Square-distance area refinement | SQ GOLD PATH |
| J16 | Reciprocal boundary contrast | SQ GOLD PATH |
| J17 | Expanding-whole accounting | SQ GOLD PATH |
| J18 | Closure measurement / toroidal return | SQ GOLD PATH |
| J19 | Polytopical frame | SQ GOLD PATH |
| J20 | Common-reference velocity difference | SQ GOLD PATH |
| J21 | Pattern and material frame / Saturn shear | SQ GOLD PATH |
| J22 | Geometric roles of a slingshot | SQ GOLD PATH |
| J23 | One helix, four simultaneous geometric roles | SQ GOLD PATH |
| J24 | Signed square as temporal identity | SQ GOLD PATH |
| K01 | IS-001 original balance proposal | SIGN SQ INV |
| K02 | Orbit and invariant reading | SIGN SQ INV |
| K03 | Complementary information accounting | SIGN SQ INV |
| K04 | Future-invariant symmetry | SIGN SQ INV |
| K05 | Dyadic reciprocal isometry | SIGN SQ INV |
| K06 | Ordered signed pair algebra / Klein four | SIGN SQ INV |
| K07 | Fixed and exchanged signed pairs | SIGN SQ INV |
| K08 | Symmetric/antisymmetric recovery | SIGN SQ INV |
| K09 | Recursive identity expression | SIGN SQ INV |
| K10 | Four-pair parity classification | SIGN SQ INV |
| K11 | Empty zero versus resolved zero | SIGN SQ INV |
| K12 | OLD eight-coordinate chain | SIGN SQ INV |
| K13 | Balanced-cycle completion | SIGN SQ INV |
| K14 | X/Y summary and 130 route | SIGN SQ INV |
| K15 | Side-to-area normalization | SIGN SQ INV |
| K16 | Dimensionless boundary-to-area witness | SIGN SQ INV |
| K17 | Corrected NEW eight-coordinate grid | SIGN SQ INV |
| K18 | Pairwise branch sum/difference | SIGN SQ INV |
| K19 | RED SUMMED grid | SIGN SQ INV |
| K20 | Symmetric endpoint CUT | SIGN SQ INV |
| K21 | Centred four-by-five OLD/NEW | SIGN SQ INV |
| K22 | DIFFERENCE cancellation overlay | SIGN SQ INV |
| K23 | COMBINED reinforcement view | SIGN SQ INV |
| K24 | Whole-branch matching principle | SIGN SQ INV |
| K25 | Repeated perimeter record | SIGN SQ INV |
| K26 | One-square governing structure | SIGN SQ INV |
| K27 | Four-slot record versus four sign labels | SIGN SQ INV |
| K28 | Discovery chronology versus proof order | SIGN SQ INV |
| L01 | Staircase / black cut / red corner | CODE E8 E8ALT TURN |
| L02 | Local four-unit balance | CODE E8 E8ALT TURN |
| L03 | Nine-plus/nine-minus normalization | CODE E8 E8ALT TURN |
| L04 | Distinct normalization histories | CODE E8 E8ALT TURN |
| L05 | Area-to-side strip conversion | CODE E8 E8ALT TURN |
| L06 | The 360 normalization | CODE E8 E8ALT TURN |
| L07 | Retained perimeter traversal | CODE E8 E8ALT TURN |
| L08 | Ordered 130 readout | CODE E8 E8ALT TURN |
| L09 | OLD+NEW integer-root generation | CODE E8 E8ALT TURN |
| L10 | Even self-dual completion | CODE E8 E8ALT TURN |
| L11 | Occupancy vs sign encoding | CODE E8 E8ALT TURN |
| L12 | CUT paired-channel block | CODE E8 E8ALT TURN |
| L13 | Complete one-versus-three binary comparison | CODE E8 E8ALT TURN |
| L14 | Binary parity complement operation | CODE E8 E8ALT TURN |
| L15 | Systematic code completion | CODE E8 E8ALT TURN |
| L16 | Affine record equivalence | CODE E8 E8ALT TURN |
| L17 | Construction A lattice and short-vector count | CODE E8 E8ALT TURN |
| L18 | Four-pair Hadamard isometry | CODE E8 E8ALT TURN |
| L19 | Corner permutations as lattice symmetries | CODE E8 E8ALT TURN |
| L20 | Diagonal and balanced midpoint root generation | CODE E8 E8ALT TURN |
| L21 | Single-seed minimal reflection system | CODE E8 E8ALT TURN |
| L22 | Local triangular turn / finite copy conjugacy | CODE E8 E8ALT TURN |
| L23 | Root geometry to Lie algebra | CODE E8 E8ALT TURN |
| L24 | Number Ocean root-step selection | CODE E8 E8ALT TURN |
| L25 | Three squares / two update rules | CODE E8 E8ALT TURN |
| L26 | Langton turn-spacing / retained visit parity | CODE E8 E8ALT TURN |
| M07 | Antipodal root-axis quotient | SIGN E8 TURN GRADE |
| M08 | Two-role square over one axis | SIGN E8 TURN GRADE |
| M09 | Burnside exchange normalization | SIGN E8 TURN GRADE |
| M10 | Weyl-equivariant exchange quotient | SIGN E8 TURN GRADE |
| M11 | Symmetric/alternating square | SIGN E8 TURN GRADE |
| M12 | Local sl2 root triple | SIGN E8 TURN GRADE |
| M13 | Quarter-turn normalization of compaction | SIGN E8 TURN GRADE |
| M14 | Exchange quotient continuation test | SIGN E8 TURN GRADE |
| M15 | Golden signed internal difference | SIGN E8 TURN GRADE |
| M16 | Alternating projective correction | SIGN E8 TURN GRADE |
| M17 | Polar flip/stretch | SIGN E8 TURN GRADE |
| M18 | Root-compatible pair exchange and quarter-turn | SIGN E8 TURN GRADE |
| M19 | Sixty four-step root cycles | SIGN E8 TURN GRADE |
| M20 | Reciprocal carrier presentation | SIGN E8 TURN GRADE |
| M21 | Two orthogonal E8 sectors | SIGN E8 TURN GRADE |
| M22 | Distinct role and sector involutions | SIGN E8 TURN GRADE |
| M23 | Direct-product commuting control | SIGN E8 TURN GRADE |
| M24 | Cross-sector exchange commutator | SIGN E8 TURN GRADE |
| M25 | Relative connection and curvature | SIGN E8 TURN GRADE |
| M26 | E8 construction comparison shelf | SIGN E8 TURN GRADE |
| M27 | Coxeter-plane golden rings | SIGN E8 TURN GRADE |
| M28 | Forty A2 hexagons | SIGN E8 TURN GRADE |
| M29 | Retained resolution occurrence | SIGN E8 TURN GRADE |
| M30 | Positive monoid and integer grade | SIGN E8 TURN GRADE |
| M31 | Cohomological age period | SIGN E8 TURN GRADE |
| M32 | Finite E8 dual obstruction | SIGN E8 TURN GRADE |
| M33 | Split carrier/history completion | SIGN E8 TURN GRADE |
| M34 | Conditional affine history representation | SIGN E8 TURN GRADE |
| M35 | Dual null history completion | SIGN E8 TURN GRADE |
| M36 | Reciprocal quantum transport candidate | SIGN E8 TURN GRADE |
| T06 | Directional future / curved past | PATH GRADE TIME |
| T07 | Indistinguishably descriptive flow | PATH GRADE TIME |
| T08 | Globality and local distinguishability | PATH GRADE TIME |
| T09 | Whole-plus-contrast recovery | PATH GRADE TIME |
| T10 | Metric stress background | PATH GRADE TIME |
| T11 | Distinguished time coordinate and emergent spatial depth | PATH GRADE TIME |
| T12 | Local completeness and multiple return tests | PATH GRADE TIME |
| T13 | Opposed-wave temporal phase convention | PATH GRADE TIME |
| T14 | Separation rather than fixed magnitude | PATH GRADE TIME |
| T15 | Triangle transmission role | PATH GRADE TIME |
| T16 | Symmetric doubling and unmatched third | PATH GRADE TIME |
| T17 | Future proportion relative to retained history | PATH GRADE TIME |
| T18 | Journal's normalized signed square | PATH GRADE TIME |
| T19 | Temporal weight comparison | PATH GRADE TIME |
| T20 | Slingshot separation and throughput | PATH GRADE TIME |
| T21 | Four-shape simultaneous presentation | PATH GRADE TIME |
| T22 | Helical side envelope versus unrolled triangle | PATH GRADE TIME |
| T23 | Phase-depth decomposition | PATH GRADE TIME |
| T24 | Helical Traversal Lift Theorem | PATH GRADE TIME |
| T25 | Gödel circular CTC occurrence lift | PATH GRADE TIME |
| T26 | No single-valued strictly increasing record on closed loop | PATH GRADE TIME |
| T27 | Admissibility before informational least action | PATH GRADE TIME |
| T28 | Constant-pitch history minimizer | PATH GRADE TIME |
| T29 | Helical Bubble Field | PATH GRADE TIME |
| T30 | Atomic Web history coordinate | PATH GRADE TIME |
| O04 | Three structural roles of observation | OBS QUOT |
| O05 | Descriptive operation | OBS QUOT |
| O06 | Descriptive versus physical constraint | OBS QUOT |
| O07 | Polytopical frame | OBS QUOT |
| O08 | Common-frame relative velocity | OBS QUOT |
| O09 | Orientation-dependent relative speed | OBS QUOT |
| O10 | Scale-relative traversal | OBS QUOT |
| O11 | Angular projection and parallax | OBS QUOT |
| O12 | Directional compression map | OBS QUOT |
| O13 | Informational shear | OBS QUOT |
| O14 | Jacobian sensitivity and conditioning | OBS QUOT |
| O15 | Straight-path directional collapse | OBS QUOT |
| O16 | Conditional directional straightening | OBS QUOT |
| O17 | Transverse directional fraction | OBS QUOT |
| O18 | Effective directional dimension | OBS QUOT |
| O19 | Saturn relative-pattern frame | OBS QUOT |
| O20 | Causal highway and finite reach | OBS QUOT |
| O21 | Gravitational intimacy | OBS QUOT |
| O22 | Accumulated traversal versus instantaneous readout | OBS QUOT |
| O23 | Strong Physical Question Normal Form | OBS QUOT |
| O24 | Future-behaviour quotient | OBS QUOT |
| O25 | Answer-profile geometry | OBS QUOT |
| O26 | Registration graph and operational latency | OBS QUOT |
| O27 | Operational object and local field | OBS QUOT |
| O28 | Simplic hierarchy | OBS QUOT |
| O29 | Simplic distance geometry | OBS QUOT |
| O30 | Dual-probe solar readout | OBS QUOT |
| O31 | Tidal reconstruction from distance history | OBS QUOT |
| O32 | Homogeneity, isotropy and boundary distinction | OBS QUOT |
| SP01 | Causal propagation relation | OBS GRAV TIME |
| SP02 | Causal reconstruction of conformal geometry | OBS GRAV TIME |
| SP03 | Conformal rescaling | OBS GRAV TIME |
| SP04 | Projective reconstruction | OBS GRAV TIME |
| SP05 | Integrable Weyl scale | OBS GRAV TIME |
| SP06 | Scale calibration | OBS GRAV TIME |
| SP07 | Signed-interval Gram reconstruction | OBS GRAV TIME |
| SP08 | Cross-time material calibration | OBS GRAV TIME |
| SP09 | Material Gram evolution | OBS GRAV TIME |
| SP10 | Jacobi–Riccati bridge | OBS GRAV TIME |
| SP11 | Logarithmic expansion | OBS GRAV TIME |
| SP12 | Thermal scale readouts | OBS GRAV TIME |
| SP13 | Rank-one homogeneous thermal scaling | OBS GRAV TIME |
| SP14 | Finite remaining conformal duration | OBS GRAV TIME |
| SP15 | Reciprocal metric matching | OBS GRAV TIME |
| SP16 | Residual conformal gauge | OBS GRAV TIME |
| SP17 | Scalar curvature transformation | OBS GRAV TIME |
| SP18 | Reciprocal radiation parameters | OBS GRAV TIME |
| SP19 | Invariant radiation–Λ product | OBS GRAV TIME |
| SP20 | Fixed-Λ global branch obstruction | OBS GRAV TIME |
| SP21 | Reciprocal null-traversal calibration | OBS GRAV TIME |
| SP22 | Directional crossover continuity | OBS GRAV TIME |
| SP23 | Orientation versus clock calibration | OBS GRAV TIME |
| SP24 | Metric transport versus actual deformation | OBS GRAV TIME |
| SP25 | Orientation-reversing closed geometry (Eversive Space) | OBS GRAV TIME |
| GR01 | Observable algebra of a sufficient quotient | TIDAL GRAV |
| GR02 | Descent of evolution | TIDAL GRAV |
| GR03 | Local comparison and connection | TIDAL GRAV |
| GR04 | Common direct response | TIDAL GRAV |
| GR05 | Universal curvature sector | TIDAL GRAV |
| GR06 | Connected to direct response | TIDAL GRAV |
| GR07 | Conditional massless spin-two closure | TIDAL GRAV |
| GR08 | Inverse-variational gravitational action | TIDAL GRAV |
| GR09 | Connected relative information | TIDAL GRAV |
| GR10 | Newtonian potential readouts | TIDAL GRAV |
| GR11 | Tidal gradient | TIDAL GRAV |
| GR12 | Symmetric sample recovery | TIDAL GRAV |
| GR13 | Proper-time integration | TIDAL GRAV |
| GR14 | Schwarzschild multi-readout | TIDAL GRAV |
| GR15 | Exterior observer quotient and gravitational charges | TIDAL GRAV |
| GR16 | Compactness–capacity inequality | TIDAL GRAV |
| GR17 | Horizon mass inversion | TIDAL GRAV |
| GR18 | Sgr A* historical measurement | TIDAL GRAV |
| GR19 | Orbital-equivalent mass and central subtraction | TIDAL GRAV |
| GR20 | Conserved oriented history current | TIDAL GRAV |
| GR21 | Coupled field feedback (self-sculpting terrain) | TIDAL GRAV |
| GR22 | Positive orbital winding | TIDAL GRAV |
| GR23 | Golden fixed-point coherence | TIDAL GRAV |
| GR24 | Pairwise distinction and potential integrability | TIDAL GRAV |
| GR25 | Covariant world-tube carrier | TIDAL GRAV |
| GR26 | Bilinear equilibrium closure | TIDAL GRAV |
| GR27 | Low-acceleration asymptotics | TIDAL GRAV |
| GR28 | Nonlocal whole-shape reservoir | TIDAL GRAV |
| GR29 | Central boundary condition and empirical cross-validation | TIDAL GRAV |
| GR30 | Equilibrium benchmark and scale provenance | TIDAL GRAV |
| GR31 | Boundary-state residual and non-additivity | TIDAL GRAV |
| CO01 | Inverse cosmological discovery route | MIX ROUTE VAC COSPH |
| CO02 | Independent structural route | MIX ROUTE VAC COSPH |
| CO03 | Original straight integer power | MIX ROUTE VAC COSPH |
| CO04 | Dimensionless convention conversion | MIX ROUTE VAC COSPH |
| CO05 | Two-part reconstruction from squared whole | MIX ROUTE VAC COSPH |
| CO06 | Labelled scale-product geometry | MIX ROUTE VAC COSPH |
| CO07 | Quadratic sector weights | MIX ROUTE VAC COSPH |
| CO08 | One-registration routing matrix | MIX ROUTE VAC COSPH |
| CO09 | Routed model fractions | MIX ROUTE VAC COSPH |
| CO10 | Elimination of golden parameter | MIX ROUTE VAC COSPH |
| CO11 | Cubic response equation of state | MIX ROUTE VAC COSPH |
| CO12 | Common energy calibration | MIX ROUTE VAC COSPH |
| CO13 | Continuous routing semigroup | MIX ROUTE VAC COSPH |
| CO14 | Routing generator | MIX ROUTE VAC COSPH |
| CO15 | Background/perturbation nonuniqueness | MIX ROUTE VAC COSPH |
| CO16 | Perturbation transfer interface | MIX ROUTE VAC COSPH |
| CO17 | Maximal contraction projector | MIX ROUTE VAC COSPH |
| CO18 | Internal first-shell suppression | MIX ROUTE VAC COSPH |
| CO19 | Correlated counterstate | MIX ROUTE VAC COSPH |
| CO20 | Conditional completion-record factor | MIX ROUTE VAC COSPH |
| CO21 | Determinant vs effective action | MIX ROUTE VAC COSPH |
| CO22 | Nonperturbative vacuum-weight bridge | MIX ROUTE VAC COSPH |
| CO23 | Boundary-normalized vacuum readout | MIX ROUTE VAC COSPH |
| CO24 | Exact ratio between readouts | MIX ROUTE VAC COSPH |
| CO25 | Internal vacuum–routing crosswalk | MIX ROUTE VAC COSPH |
| CO26 | Acoustic-angle prototype | MIX ROUTE VAC COSPH |
| CO27 | Earlier local-Hubble closure variants | MIX ROUTE VAC COSPH |
| CO28 | Probe-conditioned response | MIX ROUTE VAC COSPH |
| CO29 | Bounded structure diagnostic | MIX ROUTE VAC COSPH |
| CO30 | One history, multiple observation pipelines | MIX ROUTE VAC COSPH |
| CO31 | Expansion versus directional information | MIX ROUTE VAC COSPH |
| HY01 | Information hydrodynamics / task-relative state template | FLUID AFFINE |
| HY02 | Conservation and production | FLUID AFFINE |
| HY03 | Molecular coarse-graining | FLUID AFFINE |
| HY04 | Constitutive stress | FLUID AFFINE |
| HY05 | Free shallow-water dome | FLUID AFFINE |
| HY06 | Affine water coefficient matching | FLUID AFFINE |
| HY07 | Water dome scale | FLUID AFFINE |
| HY08 | Missing driver in spreading-rate state | FLUID AFFINE |
| HY09 | Energy scaling and pressure | FLUID AFFINE |
| HY10 | Vacuum offset hidden from normalized readout | FLUID AFFINE |
| HY11 | Affine rotating strain | FLUID AFFINE |
| HY12 | Inversion parity of vector and curl | FLUID AFFINE |
| HY13 | Particle trajectory under strain and rotation | FLUID AFFINE |
| HY14 | Vortex-stretching/enstrophy balance | FLUID AFFINE |
| HY15 | Localized divergence-free initial field | FLUID AFFINE |
| HY16 | Finite-energy numerical test | FLUID AFFINE |
| HY17 | Material regime crossover | FLUID AFFINE |
| HY18 | Material threshold inverse | FLUID AFFINE |
| HY19 | Physical model hierarchy | FLUID AFFINE |
| HY20 | Frustum / variable-area volume | FLUID AFFINE |
| HY21 | Source discharge history | FLUID AFFINE |
| HY22 | Transport delay and in-flight account | FLUID AFFINE |
| HY23 | Coupled geometry and flow | FLUID AFFINE |
| HY24 | Finite-step geometric remainder | FLUID AFFINE |
| HY25 | Dimensionless coupled-flow solution | FLUID AFFINE |
| HY26 | Fine-structure identity and missing selection | FLUID AFFINE |
| HY27 | Pattern versus material velocity | FLUID AFFINE |
| HY28 | Wave-mode curvature cancellation | FLUID AFFINE |
| HY29 | Directionality test and controls | FLUID AFFINE |
| HY30 | Shared operations across domains | FLUID AFFINE |
| QU01 | Configuration-space weight | SPIN CHANNEL GAUGE |
| QU02 | Additivity and normalization | SPIN CHANNEL GAUGE |
| QU03 | Phase-sensitive addition | SPIN CHANNEL GAUGE |
| QU04 | Weight-phase action | SPIN CHANNEL GAUGE |
| QU05 | Variation and quantum potential | SPIN CHANNEL GAUGE |
| QU06 | Madelung recombination | SPIN CHANNEL GAUGE |
| QU07 | Gauge invariance of relative phase | SPIN CHANNEL GAUGE |
| QU08 | Standard quantum checkpoints | SPIN CHANNEL GAUGE |
| QU09 | Classical versus coherent transport | SPIN CHANNEL GAUGE |
| QU10 | Transport scaling | SPIN CHANNEL GAUGE |
| QU11 | Interference with path records | SPIN CHANNEL GAUGE |
| QU12 | Common versus differential coupling | SPIN CHANNEL GAUGE |
| QU13 | Quantum instrument and conditioning | SPIN CHANNEL GAUGE |
| QU14 | Joint versus marginal observability | SPIN CHANNEL GAUGE |
| QU15 | Abelian holonomy | SPIN CHANNEL GAUGE |
| QU16 | Non-Abelian pulse order | SPIN CHANNEL GAUGE |
| QU17 | Exchange/opposed rotation loop | SPIN CHANNEL GAUGE |
| QU18 | Infinitesimal holonomy | SPIN CHANNEL GAUGE |
| QU19 | Controlled unitary loop | SPIN CHANNEL GAUGE |
| QU20 | Entanglement generated by relation | SPIN CHANNEL GAUGE |
| QU21 | Canonical lift of copy update | SPIN CHANNEL GAUGE |
| QU22 | Reciprocal quantum squeezing | SPIN CHANNEL GAUGE |
| QU23 | Quantum physical-geometry identification | SPIN CHANNEL GAUGE |
| QU24 | General real-linear channel map | SPIN CHANNEL GAUGE |
| QU25 | Pauli representation and update | SPIN CHANNEL GAUGE |
| QU26 | Compact-group heat-kernel transfer | SPIN CHANNEL GAUGE |
| QU27 | Dobrushin neighbour bound | SPIN CHANNEL GAUGE |
| QU28 | Poincaré-to-Hamiltonian gap | SPIN CHANNEL GAUGE |
| QU29 | Continuum and spectral equivalence | SPIN CHANNEL GAUGE |
| QU30 | Information versus specific physical field | SPIN CHANNEL GAUGE |
| AT01 | Paired-state representation | SPIN CHANNEL |
| AT02 | Atomic identity and address | SPIN CHANNEL |
| AT03 | Quantum-state indexing | SPIN CHANNEL |
| AT04 | Nuclear composition and decay graph | SPIN CHANNEL |
| AT05 | Distinct depth coordinates | SPIN CHANNEL |
| AT06 | Atomic coupling scale | SPIN CHANNEL |
| AT07 | Complete coupled atom | SPIN CHANNEL |
| AT08 | Bound Coulomb symmetry | SPIN CHANNEL |
| AT09 | Scalar/vector decomposition | SPIN CHANNEL |
| AT10 | D₄ finite sampling | SPIN CHANNEL |
| AT11 | H₄ finite sampling | SPIN CHANNEL |
| AT12 | Paired angular scale | SPIN CHANNEL |
| AT13 | Atomic transitions and information | SPIN CHANNEL |
| AT14 | Orbital dynamics versus carrier | SPIN CHANNEL |
| AT15 | Spin addition and exchange Hamiltonian | SPIN CHANNEL |
| AT16 | Fifteen-component two-spin state | SPIN CHANNEL |
| AT17 | Free electron observability | SPIN CHANNEL |
| AT18 | Same marginals and energy, different futures | SPIN CHANNEL |
| AT19 | Four-setting minimum | SPIN CHANNEL |
| AT20 | Finite tomography and conditioning | SPIN CHANNEL |
| AT21 | Golden spin preparation | SPIN CHANNEL |
| AT22 | Detuned two-state inverse | SPIN CHANNEL |
| AT23 | Copy channel and unitary environment | SPIN CHANNEL |
| AT24 | Partial-reset recurrence | SPIN CHANNEL |
| AT25 | Independent third-update prediction | SPIN CHANNEL |
| AT26 | Finite observable closure | SPIN CHANNEL |
| AT27 | E₈ graph internal modes | SPIN CHANNEL |
| AT28 | Visible and hidden gauge sectors | SPIN CHANNEL |
| AT29 | Gauge-invariant cycle coupling | SPIN CHANNEL |
| AT30 | Common-object comparison | SPIN CHANNEL |
| RH01 | Modular successor and digit | ZETA POLY MATCH RHOPEN |
| RH02 | Unit residue permutation | ZETA POLY MATCH RHOPEN |
| RH03 | Character readout | ZETA POLY MATCH RHOPEN |
| RH04 | Divisor identity | ZETA POLY MATCH RHOPEN |
| RH05 | Exact cancellation proof | ZETA POLY MATCH RHOPEN |
| RH06 | Cyclotomic polynomial | ZETA POLY MATCH RHOPEN |
| RH07 | Orbit-to-Dirichlet bridge | ZETA POLY MATCH RHOPEN |
| RH08 | Restricted summatory inversion | ZETA POLY MATCH RHOPEN |
| RH09 | Inverse geometric sum | ZETA POLY MATCH RHOPEN |
| RH10 | RH-equivalent target | ZETA POLY MATCH RHOPEN |
| RH11 | Base-change negative control | ZETA POLY MATCH RHOPEN |
| RH12 | Orbit certificate | ZETA POLY MATCH RHOPEN |
| RH13 | Summatory certificate | ZETA POLY MATCH RHOPEN |
| RH14 | Reciprocal convergence test | ZETA POLY MATCH RHOPEN |
| RH15 | Finite dynamical zeta | ZETA POLY MATCH RHOPEN |
| RH16 | Local words versus spectral sums | ZETA POLY MATCH RHOPEN |
| RH17 | Weighted logarithmic rotation | ZETA POLY MATCH RHOPEN |
| RH18 | Completed zeta symmetry | ZETA POLY MATCH RHOPEN |
| RH19 | Phase/weight geometric interpretation | ZETA POLY MATCH RHOPEN |
| RH20 | Cross-modulus research frontier | ZETA POLY MATCH RHOPEN |
| LC01 | Traversal and retention | CLOS PATH |
| LC02 | Retained successor | CLOS PATH |
| LC03 | Local completion, indefinite continuation | CLOS PATH |
| LC04 | Counts and ordered history | CLOS PATH |
| LC05 | Bounded-language decision procedure | CLOS PATH |
| LC06 | Traversal distance | CLOS PATH |
| LC07 | Distinction of completeness notions | CLOS PATH |
| LC08 | Descriptive adequacy test | CLOS PATH |
| LC09 | Dependency system | CLOS PATH |
| LC10 | Joint dependency obstruction | CLOS PATH |
| LC11 | Generated closure and identity | CLOS PATH |
| LC12 | Self-description and uncertainty | CLOS PATH |
| RD01 | Euclidean division as state update | DIV REC RECOVER REF POLY |
| RD02 | Composition and weighted carries | DIV REC RECOVER REF POLY |
| RD03 | Block concatenation | DIV REC RECOVER REF POLY |
| RD04 | Addition carry | DIV REC RECOVER REF POLY |
| RD05 | Complement under reflection | DIV REC RECOVER REF POLY |
| RD06 | Polynomial evaluation normal form | DIV REC RECOVER REF POLY |
| RD07 | Kernel, image and state comparisons | DIV REC RECOVER REF POLY |
| RD08 | Exact first valid recurrence step | DIV REC RECOVER REF POLY |
| RD09 | Acquired recurrence witness | DIV REC RECOVER REF POLY |
| RD10 | Transient and periodic factors | DIV REC RECOVER REF POLY |
| RD11 | Cycle shells and mirror synchronization | DIV REC RECOVER REF POLY |
| RD12 | Rational-coordinate representation and homomorphisms | DIV REC RECOVER REF POLY |
| RD13 | Arithmetic vs graph symmetry | DIV REC RECOVER REF POLY |
| RD14 | Oriented integer-pair geometry | DIV REC RECOVER REF POLY |
| RD15 | Instantaneous word resolution | DIV REC RECOVER REF POLY |
| RD16 | Complementary modular readings | DIV REC RECOVER REF POLY |
| RD17 | Future-sufficient quotient | DIV REC RECOVER REF POLY |
| RD18 | Compatible history lifting | DIV REC RECOVER REF POLY |
| RD19 | Local language versus actual histories | DIV REC RECOVER REF POLY |
| RD20 | Carry transfer to visible digits | DIV REC RECOVER REF POLY |
| RD21 | Full-cycle Fourier transfer | DIV REC RECOVER REF POLY |
| RD22 | Mirror spectral cancellation | DIV REC RECOVER REF POLY |
| RD23 | Rational periodic word and complete local vocabulary | DIV REC RECOVER REF POLY |
| RD24 | Quadratic ring continuation | DIV REC RECOVER REF POLY |
| RD25 | Scalar evaluation of quadratic carrier | DIV REC RECOVER REF POLY |
| RD26 | Dual readings and triangular repair | DIV REC RECOVER REF POLY |
| RD27 | Universal reflection engine | DIV REC RECOVER REF POLY |
| RD28 | Synchronized CRT orbit tensor | DIV REC RECOVER REF POLY |
| RD29 | Cyclotomic coefficient hierarchy | DIV REC RECOVER REF POLY |
| RD30 | Average versus pointwise cancellation and verification | DIV REC RECOVER REF POLY |
| CL01 | Shortcut and accelerated odd dynamics | COLL COLLOPEN |
| CL02 | Shifted and fractional coordinates | COLL COLLOPEN |
| CL03 | Binary–ternary row | COLL COLLOPEN |
| CL04 | Thirteen-cell reflection | COLL COLLOPEN |
| CL05 | Modular orbit inventory | COLL COLLOPEN |
| CL06 | Universal odd-run mirror hierarchy | COLL COLLOPEN |
| CL07 | Concrete projected return | COLL COLLOPEN |
| CL08 | Binary handoff after exactly two odd steps | COLL COLLOPEN |
| CL09 | Branch-specific residue dynamics and loss | COLL COLLOPEN |
| CL10 | Repeating decimal period | COLL COLLOPEN |
| CL11 | Period evolution along a row | COLL COLLOPEN |
| CL12 | Full forward odd-to-odd phase | COLL COLLOPEN |
| CL13 | Exact descent threshold | COLL COLLOPEN |
| CL14 | Pure binary–ternary subfamily | COLL COLLOPEN |
| CL15 | Arbitrarily expanding first complete phase | COLL COLLOPEN |
| CL16 | Canonical representative | COLL COLLOPEN |
| CL17 | Canonical return and common future | COLL COLLOPEN |
| CL18 | Binary–ternary transducer and height | COLL COLLOPEN |
| CL19 | Ordered affine carry | COLL COLLOPEN |
| CL20 | Finite parity cylinder | COLL COLLOPEN |
| CL21 | No fixed finite-modulus quotient | COLL COLLOPEN |
| CL22 | Finite-prefix descent certificate | COLL COLLOPEN |
| CL23 | Infinite history admissibility | COLL COLLOPEN |
| CL24 | Native logarithmic comparison | COLL COLLOPEN |
| CL25 | Archived verification scopes and proof frontier | COLL COLLOPEN |
| DD01 | Controlled modular dynamics | MEM QUOT |
| DD02 | Compatible-state filtering | MEM QUOT |
| DD03 | Observation and intervention order | MEM QUOT |
| DD04 | Retained policy state | MEM QUOT |
| DD05 | Goal-directed recurrent graph | MEM QUOT |
| DD06 | Unread history control | MEM QUOT |
| DD07 | Local cyclic register | MEM QUOT |
| DD08 | Eulerian rotor tour | MEM QUOT |
| DD09 | Unbounded local counters | MEM QUOT |
| DD10 | Coupled local registers | MEM QUOT |
| DD11 | Injective full-state encoding | MEM QUOT |
| DD12 | Controlled long-run comparison | MEM QUOT |
| DD13 | Finite-window diversity | MEM QUOT |
| DD14 | Frequency-preserving shuffled control | MEM QUOT |
| DD15 | Late memory divergence | MEM QUOT |
| DD16 | No-change and independent memory controls | MEM QUOT |
| DD17 | Product state and projected phase | MEM QUOT |
| DD18 | Same bitmap different rules | MEM QUOT |
| DD19 | Visit-parity turn generator | MEM QUOT |
| DD20 | Translating highway certificate | MEM QUOT |
| DD21 | Parity matching under translation | MEM QUOT |
| DD22 | Finite support of matching check | MEM QUOT |
| DD23 | Alternate seed and local gateway | MEM QUOT |
| DD24 | Controller-free angular selection | MEM QUOT |
| DD25 | Active vs unread growth memory | MEM QUOT |
| DD26 | Cross-domain implementation boundary | MEM QUOT |
| HF01 | Historical primitive audit | QUOT SC |
| HF02 | Normal form versus observable quotient | QUOT SC |
| HF03 | Explicit physical representation bridge | QUOT SC |
| HF04 | Local-condition selection | QUOT SC |
| HF05 | Six-stage physical observation chain | QUOT SC |
| HF06 | Operational self-description | QUOT SC |
| HF07 | Provisional classification and competing reconstructions | QUOT SC |
| HF08 | Complementary compression and realization | QUOT SC |
| HF09 | Physical role typing before symmetric square | QUOT SC |
| HF10 | Nested anchor and recovery basin | QUOT SC |
| HF11 | Systemhood and declared continuation domain | QUOT SC |
| HF12 | Whole-shift initial realization | QUOT SC |
| HF13 | Orientation-neutral retained split | QUOT SC |
| HF14 | Physical type as exchange-class invariant | QUOT SC |
| HF15 | Complete future image and descent | QUOT SC |
| HF16 | Phase visibility witness | QUOT SC |
| HF17 | Recursive throughput and capacity mismatch | QUOT SC |
| HF18 | Ordered readout versus overwrite | QUOT SC |
| HF19 | Causal transfer and record accounting | QUOT SC |
| HF20 | Unread domain and scale-factor bridge | QUOT SC |
| HF21 | Symmetric finite-difference readings | QUOT SC |
| HF22 | Three-sample lossless encoding | QUOT SC |
| HF23 | Interpolant versus prediction | QUOT SC |
| HF24 | Accumulation and refinement | QUOT SC |
| HF25 | Truncated Taylor multiplication | QUOT SC |
| HF26 | Recovery promise taxonomy | QUOT SC |
| OV01 | Whole-word division | RECOVER TIDAL SQ |
| OV02 | Termination and periodic printing | RECOVER TIDAL SQ |
| OV03 | Family of modular projections | RECOVER TIDAL SQ |
| OV04 | Continued-fraction matrix | RECOVER TIDAL SQ |
| OV05 | Independent golden input | RECOVER TIDAL SQ |
| OV06 | Independent circular input | RECOVER TIDAL SQ |
| OV07 | Rational representation versus irrationality | RECOVER TIDAL SQ |
| OV08 | Bounded approximation | RECOVER TIDAL SQ |
| OV09 | Integer comparison predicate | RECOVER TIDAL SQ |
| OV10 | General successor determinant | RECOVER TIDAL SQ |
| OV11 | Opposed directions versus perpendicularity | RECOVER TIDAL SQ |
| OV12 | Equal-length triangular closure | RECOVER TIDAL SQ |
| OV13 | Circular chord bisection | RECOVER TIDAL SQ |
| OV14 | Machin–Pell relation | RECOVER TIDAL SQ |
| OV15 | Cardinality versus root geometry | RECOVER TIDAL SQ |
| OV16 | Tidal probe data | RECOVER TIDAL SQ |
| OV17 | Conserved skew record | RECOVER TIDAL SQ |
| OV18 | Complete tidal inverse | RECOVER TIDAL SQ |
| OV19 | Missing motion parameter count | RECOVER TIDAL SQ |
| OV20 | Orbital quadrupole readout | RECOVER TIDAL SQ |
| OV21 | Complementary orbital components | RECOVER TIDAL SQ |
| OV22 | Plane-turn null space | RECOVER TIDAL SQ |
| OV23 | Two complete orbit readings | RECOVER TIDAL SQ |
| OV24 | Preferred orientation depends on readout | RECOVER TIDAL SQ |
| OV25 | Positive quadrupole source | RECOVER TIDAL SQ |
| OV26 | Hidden internal mechanical state | RECOVER TIDAL SQ |
| OV27 | Eliminated oscillatory memory | RECOVER TIDAL SQ |
| OV28 | Local scale factor and cosmological factor | RECOVER TIDAL SQ |
| OV29 | Proposed causal scalar background | RECOVER TIDAL SQ |

## Validation

41 modules; 81 parent links; 26 record families; all 638 IDs/titles reconciled. Type totals: role: 3, exact: 17, equivalence: 1, conditional: 15, open bridge: 5. All explicit anchors resolve; the graph is acyclic in declared derivation order. Structural validation is not a proof checker.
