# Background structure — research recovery (Pass 60)

29 November 2026 · Companion to Generative Relational Geometry v0.13

## Recovery objective

Recover the structural mathematics developed during the author's earlier attempts to characterize the background of space. Do not adopt a particular medium, scalar field, or cosmological interpretation merely because it motivated a construction. The names BG1–BG6 are proposed editorial addresses; the historical names and source records remain available. The existing T1–T8 spine is retained.

## BG1. Relational visibility (T2)

Sources: `Continuance_Mechanism_First_Reference_2026-10-17.pdf`, §5 (retrieved excerpt); `Ductus_Textbook_v0_1.md`, chapters 23–24 (full Markdown source available); prior HF20 and R1–R2.

The original black-space thought experiment compares two equally featureless views, one black and one white. Brightness by itself does not supply landmarks or recover distance. The original structural job is to identify the distinctions available to a particular readout. For a map P, the fibre P^{-1}(P(x)) contains every configuration consistent with the present observation. The complete contextual profile of T2 refines this fibre by subsequent admitted readings. This is a distinction between the geometry of a body, the geometry of transmission and the information a receiver can recover. It connects directly to parallax and directional recoverability. Historical name: black space / unresolved propagation context. Proposed standard-facing name: relational visibility.

## BG2. Signal-based metric reconstruction (T2, T6)

Source: `The_Universe_in_a_Drop.md`, Part II, “How a flow can become a ruler,” and source reference D6 to `Simplics: Light-Derived Relational Geometry Without a Primitive Metric` (28 September 2026). The recovered text describes its earlier twelve-point synthetic reconstruction from calibrated light travel delays. The original Simplics paper and test package are follow-through sources; their original computations are not rerun here.

For stationary points in a common Euclidean frame with synchronized clocks and fixed propagation speed c, a calibrated one-way delay Δt_ij determines d_ij=cΔt_ij. Alternatively, calibrated round-trip time for a stationary reflector gives d_ij=cΔt_round/2. The distances are the relational data; coordinates are a realization. Put D²=(d_ij²), H=I−11ᵀ/n. The centered Gram matrix is G=−HD²H/2. Indeed, d_ij²=||x_i||²+||x_j||²−2x_i·x_j; double centering removes the first two terms. A positive semidefinite G factors as XXᵀ, recovering the centered geometry up to orthogonal transformation. Its rank gives the Euclidean embedding dimension. This is a standard distance-geometry derivation, newly written here to make the earlier reconstruction explicit. The calibrated propagation model determines the meaning of the distances; curved or time-dependent settings require the corresponding native signal model. Historical name: Simplics. Proposed name: signal-based metric reconstruction.

## BG3. Causal shape and scale (T2, T6)

Primary source: `Physical_Geometry_from_Conformal_Data_Ductus_CCC_v0_2.tex`, Results, “Null structure reaches only a conformal class,” “A metricity gate separates free fall from a metric,” and “One scale-bearing observable can select a representative.” The source organizes the EPS-type sequence: null structure → conformal class → free-fall/projective data → compatible connection → independent scale → physical metric → curvature response. The original conformal-cosmology interpretation is not a prerequisite for this construction.

For a Lorentzian metric g and a positive rescaling g̃=e^{2σ}g, a vector v is null for one precisely when it is null for the other. The unparameterized null geodesics agree; timelike proper-time normalization generally changes. Thus preserving the directions of light does not fix the full metric. This gives an exact physical example of T2: the readout preserves a class of geometries. Under the appropriate causality and smoothness hypotheses causal information determines the conformal class; compatible freely falling trajectories provide further connection data, with metricity and torsion assumptions declared. Proposed name: causal–metric reconstruction ladder.

## BG4. Independent scale recovery (T2, T6)

Primary sources: the same CCC v0.2 source, equations `weighted-Q`, `sigma-recovery`, `sigma-i`, `calibrator-consistency`; `BLACK_SPACE_SCALE_LAW.md`, SCALE RECOVERY. For a fixed representative g₀, positive observable Q with known nonzero homogeneous weight w, and independently calibrated Q_phys,

Q_phys = e^{-wσ} Q[g₀],
σ = (1/w) log(Q[g₀]/Q_phys).

This is an algebraic inverse; multiple independently calibrated readings require equal recovered σ at the same event (within measurement uncertainties in physical use). A weight-zero observable is invariant under rescaling and cannot resolve it. In particular, for a two-dimensional surface the area element transforms as dÃ=e^{2σ}dA, while proper-time element along a fixed timelike path scales by e^σ. At constant σ, a Gaussian curvature scales as e^{-2σ}K, so the areal holonomy product KA is invariant. A loop-turn reading alone cannot select the metric scale: this recovers the earlier R4 example with a concrete conformal explanation. For variable σ curvature also contains derivatives; the constant-scale identity is not applied to arbitrary varying σ. Historical name: CCC weighted scale recovery / black-space ruler. Proposed name: scale-bearing comparison.

## BG5. Common expansion and local variation (T3, T6)

Primary source: `BLACK_SPACE_SCALE_LAW.md` (15 October 2026), OPEN and SCALE RECOVERY. The archived split S_BG(x,t)=a(t)e^{b(x,t)} separates a common positive cosmological scale a from a dimensionless local logarithmic deviation b. Along a specified curve,

 d(log S_BG)/dt = H + db/dt, H=ȧ/a.

This is an exact product-rule identity and a useful structural distinction between common expansion and local variation. It pairs with the earlier shear/expansion separation (R5) and the use of dimensionless contrast in T3. The split is relative to a chosen baseline; replacing a by a e^f(t) and b by b−f(t) leaves S_BG unchanged. Fixing the baseline or independently measuring it makes the separation identifiable. The historical source also proposed a causal massive scalar response and a Yukawa exterior profile with an unknown coupling α. Its Pilot 01 explicitly recorded no fitted b or α. The extra field law is preserved in that source, not incorporated as a premise of the paper. Proposed name: common-scale and local-deviation decomposition.

## BG6. Propagation geometry and ordered response (T5, T6)

Sources: `Ductus_Textbook_v0_1.md`, chapters 21–24; `The_Universe_in_a_Drop.md`, “The exact acoustic connection”; existing R4, R6 and R8. Ordered neighbour comparisons around a closed route yield the curvature of the chosen connection. Under the stated inviscid, barotropic, irrotational fluid assumptions, the linear sound-potential equation has an effective acoustic Lorentzian geometry, up to a positive factor,

 ds_ac² ∝ −(c_s²−|u|²)dt²−2u·dx dt+|dx|².

This is a concrete example in which the background enters the propagation law and delay/arrival directions can reveal its structure. The mathematical job is to infer geometry from the propagation mechanism and then use transport to compare it. The water model and the spacetime metric retain their own governing laws. Historical names: causal highway, water lens, background flow, black space. Proposed name: propagation geometry.

## Integration

T2: append BG1–BG2 immediately after directional recoverability; T6: insert BG3–BG6 after areal holonomy and before relative motion. Keep the six full addresses in the atlas, not six new theorems in the study paper. These constructions connect directly to the earlier parallax, Jacobian, area, curvature, relative-motion and reciprocal-transfer work. A distinct task remains to recover the original spectral-intimacy equations and the full Simplics source package, not to replace them with newly invented formulas. No new physical measurements or historical source tests are claimed in this pass.

## Verification

`_grg_pass60.py` passed 108 synthetic numerical controls: 24 distance/Gram and rank reconstructions, 42 weighted-scale inversions, 21 constant-scale curvature–area products, 21 common/local baseline invariances. These test the stated identities, not a physical measurement or a rerun of the archived Simplics test.
