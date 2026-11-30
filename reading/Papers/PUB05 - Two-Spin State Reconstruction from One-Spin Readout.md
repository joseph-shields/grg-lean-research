---
title: "Two-Spin State Reconstruction from One-Spin Readout"
paper_id: PUB05
author: Joseph Shields
version: "0.1c"
date: 2026-10-14
content_type: scientific-manuscript
status: author-review
reading_edition: proof-package-working-copy
tags: [continuance, scientific-paper, pub05]
---

# Two-Spin State Reconstruction from One-Spin Readout

*A Four-Preparation Minimum under Isotropic Exchange*

> [!info] Proof and status
> [[PUB05 - Proof Package|Result map, readable proofs and current verification]] · [[PUB05 - Verification Supplement|Verification Supplement]]

## Abstract
Two interacting spins can carry correlations that no complete free-evolution record of either individual spin reveals. For a fixed isotropic exchange Hamiltonian, the analysis classifies the information in the first spin's vector readout and the additional information supplied by a known local rotation before each free interval. Free histories determine nine real combinations of an arbitrary two-spin density matrix; six symmetric correlations remain hidden. Within the protocol class of one fixed first-spin pre-rotation followed by free exchange and first-spin readout, any three preparation settings leave a physical ambiguity. Four suffice, and an explicit schedule reconstructs the fifteen state coefficients from fifteen scalar expectation values. An angle-resolved identity characterizes the hidden directions, including half-turn degeneracies, and proves a quarter-turn optimum for the weakest symmetric-sector sensitivity with three orthogonal axes. The analysis gives deterministic calibration bounds, an exact sampling covariance, a fixed-inverse minimax shot allocation, and three redundant-readout consistency relations. The conclusions are theoretical properties of the specified controls and observables, not a laboratory realization or a universal tomography minimum.

## Exchange dynamics and retained correlations
The model comprises two coupled spin-$1/2$ systems, with direct readout restricted to the first spin. The detector estimates its polarization along a chosen axis. A controlled local rotation precedes a fixed interval of isotropic exchange. The reconstruction problem uses this declared sequence: one chosen local preparation, one free-exchange interval and a first-spin measurement.

A concrete pair makes the distinction visible. Let $\sigma_x,\sigma_y,\sigma_z$ be the Pauli matrices and put 

$$
\rho_\pm=\frac14\left[I_4\pm\epsilon
 (\sigma_x\otimes\sigma_x+\sigma_y\otimes\sigma_y-\sigma_z\otimes\sigma_z)\right],
 \qquad \epsilon=\frac15.\tag{1}
$$
^eq-openingstates

 Both density matrices are positive and both individual spins are maximally mixed. With no pre-rotation, every first-spin vector mean is zero throughout exchange. The same is true after a quarter-turn about $x$ or $y$. A quarter-turn about $z$, however, gives opposite first-spin signals, 

$$
a_{z,\pm}(\tau)=\pm\epsilon\sin\tau,\qquad \tau=At/\hbar.\tag{2}
$$
^eq-openingsignal

 Here $A$ is the fixed coupling energy and $t$ is elapsed physical time. The fourth preparation changes which relation the same interaction can read. It does not change the state being estimated: each trial begins with a fresh copy of the unknown $\rho_+$ or $\rho_-$.

![[Figures/PUB05-fourth_preparation.png]]

*Figure caption:* A physical state-space witness for the restricted preparation minimum. For the mixed states in [[#^eq-openingstates|Eq. (1)]], identity and $x$- or $y$-quarter-turn preparations give identical zero vector histories. A $z$-quarter-turn separates them through [[#^eq-openingsignal|Eq. (2)]]. These are calculated ensemble expectations, not measured atom trajectories. The Hamiltonian and coupling are the same in every comparison.


### Relation to existing tomography

The use of exchange interactions and local spin operations to reconstruct multiqubit states is established. Liu, Wei and Nori give Heisenberg-, $XXZ$- and $XY$-based constructions using local measurements [[#^ref-liu2004|Liu et al. (2004)]]. D'Alessandro characterizes indistinguishable quantum states through observable spans, with later extensions to general measurements [[#^ref-dalessandro2003|D’Alessandro (2003), Theorem 1]][[#^ref-dalessandro2006|D’Alessandro (2006)]]. Yang and collaborators demonstrate reconstruction of an electron--nuclear system by driving and measuring only the electron, using a time-dependent random field and a different control class [[#^ref-yang2020|Yang et al. (2020)]]. None of those broad capabilities is being proposed as a new invention here.

A count of four settings is also not distinctive by itself. Li and collaborators obtain minimal readout-operation sets for specified NMR measurement tasks, including a four-operation two-spin instance [[#^ref-li2017|Li et al. (2017)]]. Their available measurements and operations are not the one-pre-rotation/free-isotropic-exchange task defined below. A minimum must be compared together with its resource definition.

The starting free-readout classification, four-setting argument and explicit inverse were developed in a prior project note [[#^ref-shieldsPass06|Shields (2026), Sections 2--5]]. This manuscript makes that restricted protocol self-contained and adds the angle-resolved sensitivity identity, its orthogonal-axis optimum, a complete calibration bound, and explicit redundant-readout tests. The shot-allocation calculation is a specialization of classical optimal experiment design for tomography [[#^ref-nunn2010|Nunn et al. (2010)]]; the positivity projection follows established nearest-density-matrix methods [[#^ref-smolin2012|Smolin et al. (2012)]]. The contribution is this combined classification and usable inverse, with no claim of exhaustive historical priority.

## The system and the measurement contract
Consider two distinguishable spin-$1/2$ factors. Write $\mathsf S$ for their slot-swap operator, satisfying $\mathsf S^2=I_4$. The adopted Hamiltonian is 

$$
H=\frac A4\sum_{i=x,y,z}\sigma_i\otimes\sigma_i
   =\frac A2\mathsf S-\frac A4I_4,\qquad A>0.\tag{3}
$$
^eq-H

 The singlet has energy $-3A/4$ and the triplet energy $A/4$. The swap representation of the evolution, up to its irrelevant global phase, is 

$$
U(\tau)=\cos(\tau/2)I_4-i\sin(\tau/2)\mathsf S.\tag{4}
$$
^eq-U

 Partial-swap dynamics have a prior role in quantum-information transfer [[#^ref-ziman2001|Ziman et al. (2001)]]. Here the same operation is used to obtain an exact inverse problem for an arbitrary joint input, not a repeatedly reset bath.

One physical interpretation is an electron--proton pair restricted to a specified hydrogen $nS$ manifold. Its magnetic hyperfine interaction motivates [[#^eq-H|Eq. (3)]]; orbital and nuclear structure are then represented by the independently supplied effective $A$ [[#^ref-nistHyperfine|National Institute of Standards and Technology]]; [[#^ref-shieldsAtomic|Shields (2026)]]. This interpretation assumes that external fields, dissipation and orbital changes are negligible during the free interval. Electron-selective rotations and readout must be calibrated separately. No claim is made that a zero-field selective pulse apparatus has been built or that $A$ follows from a dimensionless structural weight.

The unknown input is any positive, unit-trace $4$-by-$4$ density matrix, 

$$
\rho=\frac14\left[I_4+\sum_i a_i\sigma_i\otimes I_2
 +\sum_i b_iI_2\otimes\sigma_i+\sum_{ij}T_{ij}\sigma_i\otimes\sigma_j\right].\tag{5}
$$
^eq-rho

 The vectors $a,b\in\mathbb R^3$ are marginal Bloch vectors; $T\in\mathbb R^{3\times3}$ contains the joint correlations. All coefficients are dimensionless. Let $v\in\mathbb R^{15}$ collect them in the order 

$$
v=(a_x,a_y,a_z,b_x,b_y,b_z,T_{xx},T_{xy},T_{xz},T_{yx},T_{yy},T_{yz},T_{zx},T_{zy},T_{zz})^T.\tag{6}
$$
^eq-ordering

 Positivity constrains the possible coefficients but leaves a full-dimensional neighborhood of $v=0$. In particular, for every nonzero traceless Hermitian $D$, the states $(I_4\pm\epsilon D)/4$ are positive when $0<\epsilon<\left\lVert D\right\rVert_2^{-1}$. Thus a linear null direction really gives indistinguishable physical states near $I_4/4$.

A *preparation setting* is a fixed unitary $V_R$ applied to the first spin only, represented on Bloch vectors by $R\in SO(3)$. It is applied before free exchange; there are no controls during that interval. The retained measurements are single-first-spin binary measurements along chosen axes after chosen durations. Changing the final readout axis or duration is counted as a different scalar measurement configuration, but not as a new pre-rotation. A full vector mean requires separate copies when its components do not commute. The four-setting statement below is not a four-shot statement and does not include ancillas, joint detectors, arbitrary pulse trains or a pure-state restriction.

## Free-readout equivalence
Define the oriented correlation record 

$$
\mathfrak{c}(T)=\frac12(T_{zy}-T_{yz},\ T_{xz}-T_{zx},\ T_{yx}-T_{xy})^T.\tag{7}
$$
^eq-c

 It is the axial-vector encoding of the antisymmetric part of $T$ under this sign convention. In particular $T_{xy}=S_{xy}-c_z$ when $S=(T+T^T)/2$ and $c=\mathfrak{c}(T)$.

#### Proposition 3.1 — Complete free-readout class
Under [[#^eq-H|Eq. (3)]], the first-spin Bloch vector is 

$$
a(\tau)=\frac{1+\cos\tau}{2}a+\frac{1-\cos\tau}{2}b+\sin\tau\,c.\tag{8}
$$
^eq-free

 Two initial states have identical first-spin vector histories at every free time if and only if they have the same $a,b,c$. The unobserved linear sector is exactly the six-dimensional symmetric part of $T$.

**Proof.** Put $C=\cos(\tau/2)$, $S_\tau=\sin(\tau/2)$ and $O_i=\sigma_i\otimes I_2$. Expanding [[#^eq-U|Eq. (4)]] gives 

$$
U^\dagger O_iU=C^2O_i+S_\tau^2\mathsf SO_i\mathsf S
                 +iCS_\tau[\mathsf S,O_i].
$$

 The middle term is $I_2\otimes\sigma_i$. Using the Pauli products in the commutator gives $2c_i$ after taking the expectation of $i[\mathsf S,O_i]$. Hence [[#^eq-free|Eq. (8)]]. Conversely, three phases recover 

$$
a=a(0),\qquad b=a(\pi),\qquad
 c=a(\pi/2)-\tfrac12[a(0)+a(\pi)].\tag{9}
$$
^eq-freeinverse

 Their equality is therefore necessary as well as sufficient. Symmetric $T$ differences are precisely the kernel of [[#^eq-c|Eq. (7)]], and the positive perturbations described above realize all its directions.

An equal marginal state does not imply an equal exchange history. For example, $(|01\rangle\pm i|10\rangle)/\sqrt2$ have identical maximally mixed marginals, equal mean energy $-A/4$ and equal singlet/triplet populations. They nevertheless give $a_z(\tau)=\pm\sin\tau$. The joint phase enters through $c_z=\pm1$. Total $z$ polarization stays zero while the two individual polarizations change oppositely.

## The precise preparation minimum
The pre-rotation sends $a\mapsto Ra$, $b\mapsto b$ and $T\mapsto RT$. Thus the vector history becomes 

$$
a_R(\tau)=\frac{1+\cos\tau}{2}Ra+\frac{1-\cos\tau}{2}b
                  +\sin\tau\,\mathfrak{c}(RT).\tag{10}
$$
^eq-rotated

 Every preparation supplies three possible new correlation combinations. Counting three per setting is not enough, because their null directions intersect in a geometrically constrained way.

#### Lemma 4.1 — An angle-resolved hidden direction
Let $S=S^T$ and let $R$ rotate about a unit vector $n$ through angle $\theta$. Then 

$$
\left\lVert \mathfrak{c}(RS)\right\rVert^2=
 \frac{1-\cos\theta}{2}\left\lVert (I_3-nn^T)Sn\right\rVert^2
 +\frac{\sin^2\theta}{4}(\operatorname{tr} S-n^TSn)^2.\tag{11}
$$
^eq-angle

 If $\sin\theta\ne0$, $\mathfrak{c}(RS)=0$ is equivalent to $Sn=(\operatorname{tr} S)n$. For a half-turn it requires only that $Sn$ be parallel to $n$; an identity rotation imposes no condition.

**Proof.** Take $n=e_z$ and write 

$$
S=\begin{pmatrix}x&y&u\\y&z&v\\u&v&w\end{pmatrix}.
$$

 The components of $\mathfrak{c}(RS)$ are 

$$
\tfrac12[-\sin\theta\,u+(1-\cos\theta)v],\quad
 \tfrac12[(\cos\theta-1)u-\sin\theta\,v],\quad
 \tfrac12\sin\theta(x+z).
$$

 Squaring and adding proves [[#^eq-angle|Eq. (11)]]. A simultaneous proper change of axes preserves both norms and gives the formula for any $n$. With both displayed coefficients positive, the mixed component vanishes and the plane trace is zero, giving the stated eigenvector condition. The endpoint cases follow without division by $\sin\theta$.

#### Theorem 4.2 — Four pre-rotations are necessary and sufficient
For arbitrary two-spin states and the measurement contract of 2, no collection of at most three fixed first-spin pre-rotations is informationally complete, even when all vector histories are retained. Four suffice: identity and rotations with nonzero sine about three linearly independent axes. For identity followed by quarter-turns about $x,y,z$, the successive identifiable dimensions are $9,12,14,15$.

**Proof.** Let $R_0$ be the first setting. Use $\widetilde T=R_0T$ as the correlation variable and relative rotations $R_jR_0^T$. The first full history determines $a,b$ and the skew part of $\widetilde T$, so an undetectable difference has $\widetilde T$ difference $S=S^T$.

At most two additional rotation axes lie in a plane. Choose a unit normal $n$ to that plane and set $S=I_3-2nn^T$. Its trace is one and every vector in the plane is its eigenvector with eigenvalue one. shows that rotations about either axis leave this nonzero $S$ hidden, including identity and half-turn endpoints. The corresponding nonzero Hermitian correlation perturbation produces two positive states for sufficiently small amplitude. This proves impossibility for three settings, without a numerical rank assumption.

For three independent nondegenerate additional axes $n_j$, invisibility requires $Sn_j=(\operatorname{tr} S)n_j$ for all $j$. Hence $S=sI_3$ with $s=\operatorname{tr} S=3s$, forcing $S=0$. One such axis leaves a three-dimensional symmetric kernel. Two independent axes leave one: in their plane $S$ has eigenvalue $\operatorname{tr} S$ and in the normal direction its eigenvalue is the negative of that trace. Three independent axes leave none. Adding the six known marginal quantities and the three originally known skew combinations gives the rank ladder.

The construction of [[#^eq-openingstates|Eq. (1)]] is the one-dimensional obstruction for axes $x,y$, with $S=\operatorname{diag}(1,1,-1)$. The next rotation about $z$ violates its hidden-direction condition. By contrast, identity plus half-turns about all three coordinate axes leaves every diagonal correlation hidden and reaches only twelve state combinations.

## A finite fifteen-mean inverse
Write $R_x,R_y,R_z$ for positive quarter-turns. Use the scalar configurations in 1; each mean lies in $[-1,1]$. The order is part of the inverse, not a notation to be changed without updating its matrix.


| Indices | Pre-rotation | Exchange phase | First-spin axes |
| --- | --- | --- | --- |
| $1$--$3$ | Identity | $0$ | $x,y,z$ |
| $4$--$6$ | Identity | $\pi$ | $x,y,z$ |
| $7$--$9$ | Identity | $\pi/2$ | $x,y,z$ |
| $10$--$12$ | $R_x$ | $\pi/2$ | $x,y,z$ |
| $13$--$14$ | $R_y$ | $\pi/2$ | $x,y$ |
| $15$ | $R_z$ | $\pi/2$ | $z$ |

  : Fifteen binary-observable means across four pre-rotation settings. One mean requires repeated copies. Final readout-axis changes are separate scalar measurement configurations; no simultaneous measurement of noncommuting spin components is assumed.

Let $m=a_I(\pi/2)$. First recover $a,b,c$ from [[#^eq-freeinverse|Eq. (9)]]. Subtract the marginal terms from the remaining means to obtain 

$$
u=\mathfrak{c}(R_xT),\qquad (v_x,v_y)=\mathfrak{c}(R_yT)_{x,y},
 \qquad w_z=\mathfrak{c}(R_zT)_z.\tag{12}
$$
^eq-contrasts

 The symbols $v_x,v_y$ in this local display denote two contrast values; they are not coordinates of the full fifteen-vector $v$.

#### Theorem 5.1 — Explicit state inverse
The data in 1 determine all of [[#^eq-rho|Eq. (5)]]. The diagonal correlations are 

$$
\begin{aligned}
 T_{xx}&=v_y+w_z-u_x,\\
 T_{yy}&=u_x+w_z-v_y,\\
 T_{zz}&=u_x+v_y-w_z.
\end{aligned}
$$
^eq-diaginverse

 For $S=(T+T^T)/2$, its off-diagonal entries are 

$$
\begin{aligned}
 S_{xz}&=u_y-u_z+c_z,\\
 S_{xy}&=c_y-u_y-u_z,\\
 S_{yz}&=-2v_x-S_{xy}+c_z+c_x.
\end{aligned}
$$
^eq-offinverse

 The vector $c$ then separates the ordered entries of $T$ by [[#^eq-c|Eq. (7)]]. The real matrix $y=\mathcal{M} v$ in this ordering satisfies $\det\mathcal{M}=-1/128$ and $\left\lVert \mathcal{M}^{-1}\right\rVert_F^2=131/2$.

**Proof.** Multiplying each quarter-turn into $T$ gives 

$$
2u_x=T_{yy}+T_{zz},\quad
 2v_y=T_{xx}+T_{zz},\quad 2w_z=T_{xx}+T_{yy},
$$

 which invert to [[#^eq-diaginverse|Eq. (13)]]. Its other required entries give 

$$
2u_y=T_{xz}-T_{yx},\quad 2u_z=-T_{zx}-T_{xy},
 \quad 2v_x=-T_{xy}-T_{yz}.
$$

 Substitution of $T_{xy}=S_{xy}-c_z$, $T_{yx}=S_{xy}+c_z$ and the other two skew pairs proves [[#^eq-offinverse|Eq. (14)]], including its signs. Together with the exact marginal subtractions this constructs both a left and a right inverse of $\mathcal{M}$. Exact rational assembly of these displayed formulas gives the determinant and Frobenius value; the full matrices and a symbolic recomputation are supplied with the paper.

The fifteen-vector space has interior physically admissible states. Fewer than fifteen scalar linear means therefore have a nonzero kernel and cannot distinguish every input. The construction attains this scalar-mean lower bound. Its condition number, approximately $9.3191$, also shows that minimum measurement count is not the same as perfect numerical conditioning.

## Rotation-angle sensitivity
The preparations in [[#Theorem 4.2 — Four pre-rotations are necessary and sufficient|Theorem 4.2 — Four pre-rotations are necessary and sufficient]] need not be quarter-turns for noiseless completeness. Angle affects sensitivity, however. Consider the symmetric remainder $S$ after the free combinations are known, and the linear map 

$$
\mathcal L(S)=\bigl(\mathfrak{c}(R_xS),\mathfrak{c}(R_yS),\mathfrak{c}(R_zS)\bigr).\tag{15}
$$
^eq-symmetricmap

 The input uses the Frobenius norm; the output uses the unweighted Euclidean norm of its nine contrasts. This assumes equal contrast-noise weighting. It is not the complete covariance of raw means after shared marginal subtractions.

#### Proposition 6.1 — Exact common-angle spectrum
When all three rotations have angle $\theta$, the eigenvalues of $\mathcal L^*\mathcal L$ on the six-dimensional symmetric space are 

$$
\frac{\sin^2\theta}{4}\ (\text{twice}),\qquad
 \frac{1-\cos\theta}{2}\ (\text{three times}),\qquad
 \sin^2\theta\ (\text{once}).\tag{16}
$$
^eq-anglespectrum

 The three subspaces are diagonal trace-free, symmetric off-diagonal, and scalar matrices, respectively.

**Proof.** Summing [[#^eq-angle|Eq. (11)]] over the coordinate axes gives 

$$
\left\lVert \mathcal L(S)\right\rVert^2=(1-\cos\theta)\sum_{i<j}S_{ij}^2
 +\frac{\sin^2\theta}{4}\left[(\operatorname{tr} S)^2+\sum_iS_{ii}^2\right].\tag{17}
$$
^eq-anglenorm

 These three subspaces are orthogonal in the Frobenius inner product. On an off-diagonal basis vector that norm includes both equal entries, producing the factor one half. On a scalar matrix the squared trace is three times its squared Frobenius norm. The coefficients in [[#^eq-anglespectrum|Eq. (16)]] follow.

#### Corollary 6.2 — Orthogonal-axis weakest-sensitivity optimum
For three fixed mutually orthogonal axes, even allowing a different angle on each axis, the smallest eigenvalue of $\mathcal L^*\mathcal L$ cannot exceed $1/4$. Quarter-turns attain this bound. For a common angle the minimum is exactly $\sin^2\theta/4$.

**Proof.** For any diagonal trace-free $S$, [[#^eq-angle|Eq. (11)]] gives $\left\lVert \mathcal L(S)\right\rVert^2=\sum_i\sin^2\theta_i\,S_{ii}^2/4
\leq\left\lVert S\right\rVert_F^2/4$. The minimum Rayleigh quotient on the full symmetric space is no larger. At quarter-turns [[#^eq-anglespectrum|Eq. (16)]] gives $(1/4,1/4,1/2,1/2,1/2,1)$, attaining the bound. For a common angle, $(1-\cos\theta)/2-\sin^2\theta/4=(1-\cos\theta)^2/4\geq0$, so the smallest coefficient is the stated one.

![[Figures/PUB05-angle_sensitivity.png]]

*Figure caption:* Exact sensitivity spectrum of [[#^eq-symmetricmap|Eq. (15)]]. The angle is shown in units of $\pi$; a quarter-turn is $1/2$ on this axis. Identity and half-turn endpoints leave hidden directions. The quarter-turn maximizes the weakest symmetric-sector sensitivity with orthogonal axes and the stated norm. It is not a claim of globally optimal experimental shot noise or optimality over arbitrary control sequences.


An independently acquired opposite-phase contrast can avoid marginal subtraction: 

$$
\tfrac12[a_R(\pi/2)-a_R(3\pi/2)]=\mathfrak{c}(RT).\tag{18}
$$
^eq-phasecontrast

 It requires additional copies and a longer evolution, so its statistical and coherence costs differ from the minimum-count schedule. Subtracting the known skew contribution leaves [[#^eq-symmetricmap|Eq. (15)]]; uncertainty in that known contribution must still be propagated.

## Noise, physical estimates and calibration
Let $s_*=s_{\min}(\mathcal{M})\simeq0.1913898344$. An observed fifteen-mean vector need not correspond to a positive state, even when it lies in $[-1,1]^{15}$. Define the raw inverse by $\widehat v=\mathcal{M}^{-1}\widehat y$ and [[#^eq-rho|Eq. (5)]]. Do not silently clip each coefficient to manufacture positivity.

#### Theorem 7.1 — Readout and control-matrix error bound
Suppose the actual calibrated mean map is $\mathcal{M}+D$, the true input is physical, and $\widehat y=(\mathcal{M}+D)v+e$. The raw inverse using nominal $\mathcal{M}$ satisfies 

$$
\tfrac12\left\lVert \widehat\rho-\rho\right\rVert_1
 \leq\frac{\left\lVert e\right\rVert_2+\sqrt3\left\lVert D\right\rVert_2}{2s_*}.\tag{19}
$$
^eq-error

 If the actual map is known and $\left\lVert D\right\rVert_2<s_*$, it remains invertible with smallest singular value at least $s_*-\left\lVert D\right\rVert_2$. Its calibrated inverse has the same bound with no systematic term and that smaller denominator.

**Proof.** Pauli orthogonality gives $\left\lVert \Delta\rho\right\rVert_F=\left\lVert \Delta v\right\rVert_2/2$ and $\operatorname{tr}\rho^2=(1+\left\lVert v\right\rVert_2^2)/4\leq1$, hence $\left\lVert v\right\rVert_2\leq\sqrt3$. Also $\Delta v=\mathcal{M}^{-1}(Dv+e)$. In dimension four, $\left\lVert \Delta\rho\right\rVert_1/2\leq\left\lVert \Delta\rho\right\rVert_F$, which proves [[#^eq-error|Eq. (19)]]. The lower singular bound follows from $\left\lVert (\mathcal{M}+D)x\right\rVert\geq\left\lVert \mathcal{M} x\right\rVert-\left\lVert Dx\right\rVert$ for every unit vector $x$.

#### Corollary 7.2 — Positivity without enlarging the Frobenius guarantee
Let $\widehat\rho_+$ be the Frobenius-nearest positive unit-trace matrix to the raw Hermitian estimate. Then $\left\lVert \widehat\rho_+-\rho\right\rVert_F\leq\left\lVert \widehat\rho-\rho\right\rVert_F$, so the right side of [[#^eq-error|Eq. (19)]] is also a valid trace-distance bound for the projected estimate, capped at one.

**Proof.** Density matrices form a closed convex set in the real Hilbert space of Hermitian matrices. If $p$ is the metric projection of $x$ onto that set, minimizing along the segment from $p$ to any admissible $z$ gives $\langle x-p,z-p\rangle\leq0$. Expanding $\left\lVert x-z\right\rVert^2$ yields $\left\lVert p-z\right\rVert\leq\left\lVert x-z\right\rVert$. Apply this with the true $\rho$ as $z$ and the same four-dimensional norm inequality.

In exact arithmetic, the projection is obtained by projecting the Hermitian eigenvalues onto the probability simplex [[#^ref-smolin2012|Smolin et al. (2012)]]. The numbered projection guarantees concern this exact mathematical operation. It is a least-squares physicality operation, not a claim of maximum likelihood for unequal binary-outcome noise. There is no assertion that projection always decreases the actual trace distance relative to the raw estimate.

The stored floating-point return and a certified physical candidate are distinguished. For a Hermitian input $A$, a candidate $P\succeq0$ with $\operatorname{tr} P=1$ and a real scalar $t$ has the positive-slack certificate

$$
 Z=tI-(A-P)\succeq0,\qquad
 g=t-\operatorname{Re}\operatorname{tr}((A-P)P).
$$

It implies $g\geq0$ and $\lVert P-P_*\rVert_F\leq\sqrt{2g}$, where $P_*$ is the exact physical projection. For any target $\rho$, the numerical allowance is

$$
 \lVert P-\rho\rVert_F\leq\lVert P_*-\rho\rVert_F+\sqrt{2g}.
$$

For a possibly non-Hermitian stored input $M$, the target is the projection of $H=(M+M^*)/2$; every Hermitian competitor has the same additional skew-part loss. Exact rational factor identities, trace and error budgets certify admitted numerical records. The source's raw numerical return need not be exactly trace one. The supplement records the measured failure, the quantitative certificate and the admission/rejection policy; success on every input or backend is not assumed.

[[PUB05 - Spectral simplex projection proof|Exact projection proof]] · [[PUB05 - Hermitian input tolerance proof|Numerical admission and tolerance proof]].

For $N_i$ independent $\pm1$ outcomes in configuration $i$, the exact raw coefficient covariance is 

$$
\operatorname{Cov}(\widehat v)=K\operatorname{diag}\!\left(\frac{1-y_i^2}{N_i}\right)K^T,
 \qquad K=\mathcal{M}^{-1}.\tag{20}
$$
^eq-covariance

 It is the covariance of the unbiased linear estimator before positivity projection. For equal $N$ and a failure probability $\delta$, the bounded-outcome tail estimate and a union bound give, simultaneously, 

$$
\max_i|\widehat y_i-y_i|\leq
 \epsilon_N=\sqrt{\frac{2\log(30/\delta)}{N}}\tag{21}
$$
^eq-confidence

 with probability at least $1-\delta$ under ideal controls. The resulting projected trace-distance radius is $\min(1,\sqrt{15}\epsilon_N/(2s_*))$. The bound is conservative; it is not an empirical coverage claim. The bounded-sum inequality is classical [[#^ref-hoeffding1963|Hoeffding (1963)]], and a direct binary-variable derivation is included in the supplement.

This confidence statement concerns the exact mathematical projection. A certified numerical candidate requires its additional deterministic error allowance. Admission of only some numerical outcomes does not establish unconditional $1-\delta$ coverage for that selected subset.

#### Proposition 7.3 — Minimax allocation for the fixed linear inverse
Let $w_i=\left\lVert K_{:i}\right\rVert_2^2$, and permit positive real allocations with $\sum_iN_i=B$. The worst-case mean squared Frobenius error of the raw estimate is 

$$
\sup_\rho\mathbb{E}\left\lVert \widehat\rho-\rho\right\rVert_F^2
 =\frac14\sum_i\frac{w_i}{N_i}.
$$

 It is minimized by 

$$
N_i=\frac{B\sqrt{w_i}}{\sum_j\sqrt{w_j}},\qquad
 \min\sup_\rho\mathbb{E}\left\lVert \widehat\rho-\rho\right\rVert_F^2
 =\frac{(\sum_i\sqrt{w_i})^2}{4B}.\tag{23}
$$
^eq-allocation


**Proof.** Taking the trace of [[#^eq-covariance|Eq. (20)]] and dividing by four gives the error. Every $1-y_i^2\leq1$; the maximally mixed state makes all $y_i=0$ and attains the bound simultaneously. Cauchy--Schwarz gives $(\sum_i\sqrt{w_i})^2\leq(\sum_i w_i/N_i)(\sum_iN_i)$, with equality at the stated allocation.

The inverse has exact weights 

$$
w=(11/4,11/4,19/4,11/4,11/4,19/4,4,6,6,3,6,6,8,3,3).\tag{24}
$$
^eq-weights

 At $B=30{,}000$, equal allocation gives worst-case squared Frobenius error $0.0081875$, while [[#^eq-allocation|Eq. (23)]] gives approximately $0.00791287$, a $3.35\%$ reduction for this loss and fixed inverse. The supplied integer rounding has essentially the same value at this budget but is not advertised as an exact integer optimum. This is a modest allocation benefit, not a new general principle of quantum experiment design [[#^ref-nunn2010|Nunn et al. (2010)]].

## Linear consistency and calibration
Fifteen independent linear means determine fifteen coefficients, so every unrestricted fifteen-vector has an exact linear fit. A small coherent calibration error can therefore be misread as a change of state. Positivity can reject some records, but small errors around interior states can remain positive. Reproducing the fitted fifteen numbers is not a test of the Hamiltonian or pulse calibration.

Three more scalar means provide an explicit independent check: measure $z$ after $R_y$ and $x,y$ after $R_z$, all at phase $\pi/2$. No new pre-rotation setting is needed. Let $E$ be their $3$-by-$15$ coefficient matrix and order the full data as $z=(y^T,y_{\rm extra}^T)^T$. Define 

$$
C=(-E\mathcal{M}^{-1}\ \ I_3),\qquad r=Cz.\tag{25}
$$
^eq-residual


#### Proposition 8.1 — Complete linear consistency relations
The matrix $C$ has rank three. Its kernel is exactly the column space of the eighteen-mean model matrix $\widetilde{\mathcal{M}}=(\mathcal{M}^T,E^T)^T$. Thus $r=0$ is necessary and sufficient for consistency with an unrestricted linear model state. Physical-state consistency additionally requires the recovered density matrix to be positive. For independent shot means with covariance $\Sigma$, the residual covariance is $C\Sigma C^T$.

**Proof.** Direct multiplication gives $C\widetilde{\mathcal{M}}=0$. The identity block makes $C$ rank three, while $\widetilde{\mathcal{M}}$ has rank fifteen because its first fifteen rows are invertible. Both $\ker C$ and that column space have dimension fifteen, so containment is equality. The covariance is the ordinary covariance of a fixed linear map.

![[Figures/PUB05-calibration_control.png]]

*Figure caption:* A specified calibration failure. The three preparation angles are $\pi/2+(1,-0.7,0.5)e$ and the nonzero free phases have an added $0.4e$, with $e$ in radians. For one fixed simulated mixed state, ideal-control inversion produces a biased state and the three redundant means give a nonzero consistency residual. Inverting the known actual matrix restores noiseless recovery to numerical precision. These deterministic model curves are not experimental error bars.


The residual is not a universal detector of every modelling error. A shift $\Delta z=\widetilde{\mathcal{M}}\Delta v$ is invisible to it, and sufficiently small $\Delta v$ can leave an interior state physical. The residual tests departure from the specified measurement column space, not every cause of that departure or every error within it. Actual pulse shapes and residual coupling during finite-duration controls must be included in their measured or computed effective operators before applying the test.

## Physical interpretation and a preparation example
The state-reconstruction result concerns two spin factors in a known effective model. It does not reconstruct the full atom--field state, determine the hyperfine coefficient from state probabilities, or verify a microscopic model of matter. The same formula applies to a realized partial-swap gate when its state space, control order and readout match the contract. Electron-only experimental tomography in other Hamiltonians is relevant precedent, not evidence that this ideal sequence has already been performed [[#^ref-yang2020|Yang et al. (2020)]].

A separate product-state calculation illustrates what a local preparation changes. Let $|\chi\rangle=\sqrt u|0\rangle+e^{i\gamma}\sqrt r|1\rangle$, with $u+r=1$. The identical product $|\chi\rangle\otimes|\chi\rangle$ lies in the triplet and is stationary as a density matrix under [[#^eq-H|Eq. (3)]]. Rotate only the first spin about $z$ through $\vartheta$. The antisymmetric projector $(I_4-\mathsf S)/2$ gives 

$$
p_S=\frac{1-|\langle\chi|V_z(\vartheta)|\chi\rangle|^2}{2}
     =2ur\sin^2(\vartheta/2).\tag{26}
$$
^eq-singlet

 A half-turn therefore places $2ur$ in the singlet. At the project choice $r=1/(2\varphi)$, this is approximately $0.4270509831$. The theorem and inverse do not require that choice: all input states in [[#^eq-rho|Eq. (5)]] remain admitted. This is an explicit realization of an inherited preparation weight [[#^ref-shieldsPass06|Shields (2026), Section 6]], not an independent derivation of an atomic frequency or an additional tomography theorem.

The environmental reset recurrence, orbital sampling, detuned restricted sector and atomic spectral calculations developed elsewhere in the project answer different questions. They have not been added to this paper to enlarge its apparent scope.

## Verification and conclusion
The dedicated suite passed 32 named methods in normal and optimized Python. Checks include 400 independent Hamiltonian-exponential comparisons, 240 state reconstructions, 100 arbitrary three-setting ambiguity witnesses, exact inverse and residual matrices, and the angle identities and bounds. The raw covariance was compared with 20,000 simulated shot batches. The largest recorded state-entry reconstruction residual was $1.31\times10^{-16}$: an implementation residual, not experimental uncertainty.

Eighteen selected unchanged Pass06 methods were replayed separately, with overlap explicit. Atomic, environmental and orbital suites were not rerun for this paper. The supplement records the exact scopes, commands, source hashes, development errors and figure data.

The central conclusion is that an apparently incomplete local detector has a precise, controllable information boundary. Free exchange exposes nine combinations; any three allowed pre-rotations leave a positive-state ambiguity; four specified preparations and fifteen scalar means recover the full two-spin state. Angle choice affects the weakest remaining sensitivity, and redundant means distinguish reconstruction from a test of the assumed controls. Those statements are strongest when their measurement contract travels with them.

## Reproducibility

The source edition, proof coverage and computational evidence are indexed in [[PUB05 - Proof Package]].

## References

- **liu2004** — Yu-xi Liu, L. F. Wei, Franco Nori. **Quantum tomography for solid-state qubits**. *Europhysics Letters*. 67, 874-880. 2004. [DOI](https://doi.org/10.1209/epl/i2004-10154-1).
^ref-liu2004
- **dalessandro2003** — Domenico D’Alessandro. **On quantum state observability and measurement**. *Journal of Physics A: Mathematical and General*. 36, 9721-9735. 2003. [DOI](https://doi.org/10.1088/0305-4470/36/37/310).
^ref-dalessandro2003
- **dalessandro2006** — Domenico D’Alessandro, Raffaele Romano. **Further results on the observability of quantum systems under general measurement**. *Quantum Information Processing*. 5, 139-160. 2006. [DOI](https://doi.org/10.1007/s11128-006-0022-5).
^ref-dalessandro2006
- **yang2020** — Pengcheng Yang, Min Yu, Ralf Betzholz, Christian Arenz, Jianming Cai. **Complete quantum-state tomography with a local random field**. *Physical Review Letters*. 124. 2020. [DOI](https://doi.org/10.1103/PhysRevLett.124.010405).
^ref-yang2020
- **li2017** — Jun Li, Shilin Huang, Zhihuang Luo, Keren Li, Dawei Lu, Bei Zeng. **Optimal experiment design for quantum state tomography**. *Physical Review A*. 96. 2017. [DOI](https://doi.org/10.1103/PhysRevA.96.032307).
^ref-li2017
- **nunn2010** — J. Nunn, B. J. Smith, G. Puentes, I. A. Walmsley, J. S. Lundeen. **Optimal experiment design for quantum state tomography: Fair, precise, and minimal tomography**. *Physical Review A*. 81. 2010. [DOI](https://doi.org/10.1103/PhysRevA.81.042109).
^ref-nunn2010
- **smolin2012** — John A. Smolin, Jay M. Gambetta, Graeme Smith. **Efficient method for computing the maximum-likelihood quantum state from measurements with additive gaussian noise**. *Physical Review Letters*. 108. 2012. [DOI](https://doi.org/10.1103/PhysRevLett.108.070502).
^ref-smolin2012
- **hoeffding1963** — Wassily Hoeffding. **Probability inequalities for sums of bounded random variables**. *Journal of the American Statistical Association*. 58, (301), 13-30. 1963. [DOI](https://doi.org/10.1080/01621459.1963.10500830).
^ref-hoeffding1963
- **ziman2001** — M. Ziman, P. Stelmachovic, V. Buzek, M. Hillery, V. Scarani, N. Gisin. **Quantum homogenization**. 2001. [Source](https://arxiv.org/abs/quant-ph/0110164).
^ref-ziman2001
- **nistHyperfine** — National Institute of Standards and Technology. **Atomic spectroscopy: Atomic states, shells, and configurations**. [Source](https://www.nist.gov/pml/atomic-spectroscopy-compendium-basic-ideas-notation-data-and-formulas/atomic-spectroscopy-10).
^ref-nistHyperfine
- **shieldsPass06** — Joseph Shields. **The atomic relation, its readable state, and the environment that remains**. 2026.
^ref-shieldsPass06
- **shieldsAtomic** — Joseph Shields. **Relational information time: Exact copy dynamics, spinorial completion, and atomic frequency ratios**. 2026.
^ref-shieldsAtomic
---

**Related notes:** [[PUB05 - Verification Supplement]] · [[00 - Papers Index]]
