---
title: "Stability and Low-Energy Signatures of an $E_8$-Indexed Abelian Gauge Theory"
author: "Joseph Shields"
date: "20 September 2026"
lang: en-AU
fontsize: 11pt
papersize: a4
geometry:
  - top=24mm
  - bottom=25mm
  - left=25mm
  - right=25mm
colorlinks: false
numbersections: true
---

# Abstract {.unnumbered}

A connected network of Abelian gauge fields can support one long-range collective mode and a massive relative-mode sector. We study a definite effective theory whose interaction graph is the 240-root first shell of $E_8$, with equal edge stiffness and the positive kinetic form $Z=I+\eta L$. For sources carrying charge on the same internal vertex, the exact quadratic response is a Coulomb pole plus four screened terms. We establish three results. First, the short-distance Coulomb strength determines a sharp stability boundary for the spinless semirelativistic two-body Hamiltonian. With the electromagnetic fine-structure constant supplied as the long-range calibration, the unmixed point-source extrapolation is unstable; the strict two-body stability domain begins at $\eta>0.0067441498$. Second, a Schur bound and interval-evaluated Temple inequality enclose nonrelativistic ground energies, excluding an unobserved deeper state in the specified mathematical model. Third, kinetic mixing changes both mediator residues and ranges but leaves the zero-momentum screened response fixed. Eliminating its two parameters yields an exact relation among the first three low-momentum coefficients. The same response determines static forces, matter-wave phases and leading atomic level shifts. The paper specifies a physical model, its approximation domains and its independently checkable predictions; no new experimental likelihood is fitted.

**Keywords:** Abelian gauge networks; $E_8$ root graph; screened interaction; spectral stability; kinetic mixing; atomic spectroscopy.

# Introduction

A long-range field need not expose every degree of freedom of its source. If a collection of coupled internal channels has one common mode and a gapped relative complement, a local source excites several sectors while only the common sector remains long-ranged. Gauge theories defined on graphs supply an established realization of this mechanism: an incidence matrix determines a vector mass matrix, while cycles account for additional scalar degrees of freedom [1].

The principal question is not whether such a field can be drawn. It is whether one specified interaction has a consistent short-distance regime and makes mutually constrained predictions. The source, kinetic form and mass stiffness must remain the same when a force calculation is converted into a phase or a bound-state calculation.

We examine an $E_8$-indexed Abelian model in the Unified Mechanics research programme. The lattice supplies an internal interaction graph, not eight physical spatial dimensions and not an $E_8$ gauge group. Ordinary flat spacetime and conserved source currents are part of the model definition. The graph selects a finite spectrum, but a positive kinetic coefficient remains a physical parameter. Including it is important because kinetic mixing is permitted in multi-$U(1)$ theories [2].

The analysis distinguishes three spectral questions. A positive field kinetic form excludes negative-norm free vector modes. A semirelativistic two-body bound excludes point-source collapse in that effective Hamiltonian. A nonrelativistic eigenvalue enclosure excludes a hidden deep ground state at a stated parameter setting. None of these questions is answered by the other two. Their combination yields a definite admissible domain and a set of response identities that can be tested independently of the stability calculation.

# Definition of the theory

## Internal graph and physical source

Let $\Phi$ contain the 240 roots of squared norm two in the conventional $E_8$ realization. The 112 integer roots have two entries $\pm1$ and six zero entries. The remaining 128 roots have entries $\pm1/2$ and even sign parity. Two vertices are adjacent when their root inner product is one. With adjacency matrix $A$, define

$$
L=56I_{240}-A.
$$

For an arbitrary edge orientation, let $B$ be the vertex-edge incidence matrix. Then $L=BB^T$. The graph has 6,720 edges and 60,480 triangles. Its spectrum is

$$
\operatorname{spec}L=
\{0^{(1)},28^{(8)},48^{(35)},58^{(112)},60^{(84)}\}.
$$

The superscripts denote multiplicities, not exponents. We write $d_\lambda$ for these multiplicities and $P_\lambda$ for the orthogonal projectors. The exact construction

$$
P_\lambda=\prod_{\rho\ne\lambda}
\frac{L-\rho I}{\lambda-\rho}
$$

uses rational matrices. The connected uniform sector is

$$
P_0=\frac{\mathbf1\mathbf1^T}{240}.
$$

Transitivity implies $(P_\lambda)_{ii}=d_\lambda/240$ at every vertex $i$. Thus a source at one internal vertex has fixed residues in the five sectors. The graph spectrum is recomputed from the root coordinates in the accompanying program.

Physical position is $x\in\mathbb R^{3,1}$. An internal label $i$ is independent of that position. A prescribed conserved current localized at vertex $i$ has the form

$$
J_\alpha^\mu(x)=Q\,\delta_{\alpha i}
\int d\tau\,\dot x^\mu(\tau)\delta^{(4)}(x-x(\tau)).
$$

This paper studies the pair response of sources on the same internal vertex. Their masses, signs of charge and physical preparation are specified independently of the graph. A vertex-labelled source need not preserve the permutation symmetry of the source-free equations.

## Local action and independent parameters

Use signature $(+---)$ and $\hbar=c=1$ in the action. Let $A_{\alpha\mu}$ denote site gauge potentials, $\theta_e$ real edge Stückelberg coordinates, and $C$ the edge-triangle boundary matrix. Define

$$
F_{\alpha\mu\nu}=\partial_\mu A_{\alpha\nu}-\partial_\nu A_{\alpha\mu},
\qquad
D_\mu\theta=\partial_\mu\theta-gB^TA_\mu.
$$

The theory considered here is the quadratic effective model

$$
\begin{aligned}
\mathcal L={}&-\frac14 F_{\mu\nu}^T ZF^{\mu\nu}
+\frac{f^2}{2}(D_\mu\theta)^T(D^\mu\theta)\\
&-\frac{f^2\nu^2}{2}\theta^TCC^T\theta
-g(J^\mu)^TA_\mu,
\qquad Z=I+\eta L,
\end{aligned}
$$

with $g,f,\nu>0$ and $\eta\ge0$. The local gauge algebra is $\mathfrak u(1)^{240}$, as in an Abelian $U(1)^{240}$ network. The calculation uses real fluctuation coordinates and does not specify the compact global completion. Gauge invariance follows from

$$
A_\mu\mapsto A_\mu+\partial_\mu\omega,
\qquad
\theta\mapsto\theta+gB^T\omega,
\qquad BC=0,
$$

and $\partial_\mu J_\alpha^\mu=0$. Gauge fixing leaves positive physical kinetic terms and nonnegative vector mass squares.

The extra kinetic term is local on internal edges:

$$
F^TLF=\sum_{\{i,j\}\in E}(F_i-F_j)^2.
$$

Consequently, $Z=I+\eta L$ is an explicit nearest-neighbour kinetic model, not a conclusion from Weyl symmetry alone. That symmetry permits more general functions of $L$. We retain this two-parameter static response family and test its predictions against a broader kinetic countermodel below. The numerical examples do not promote $\eta=0.05$ to a universal constant.

The long-range charge calibration and vector inverse-length scale are

$$
\alpha=\frac{g^2}{4\pi\,240},\qquad \mu=gf.
$$

After $\alpha$ is calibrated, the static vector response depends on $\mu$ and $\eta$. The scalar scale $\nu$ does not enter the tree-level conserved-current response studied here. All quantities in the action have their ordinary field-theoretic dimensions: $A,f,\mu,\nu$ have mass dimension one, $\theta,\eta,g$ are dimensionless, and $J$ has dimension three.

## The scalar complement is retained

Only 239 edge combinations can be absorbed by the relative vector fields. There are therefore $6720-239=6481$ independent cycle coordinates. The triangle boundaries span this real cycle space. The certificate constructs a spanning tree and then obtains rank 6,481 by exact elimination modulo two. A nonzero maximal minor modulo two is a nonzero integer minor; together with $BC=0$, this proves

$$
\operatorname{im}C=\ker B\quad\text{over }\mathbb R.
$$

For $\nu>0$, $CC^T$ is strictly positive on $\ker B$. The cycle scalars are gapped in the quadratic vacuum. The free content is one massless vector, 239 massive vectors and 6,481 massive cycle scalars. This is the usual distinction between absorbed link modes and physical cycle modes in graph gauge theory [1]. The real-coordinate action does not assert a classification of compact, topologically distinct vacua.

# Solve the field and retain its normalization

In a static conserved-source sector,

$$
[-Z\nabla^2+\mu^2L]\Phi=g\rho.
$$

Define, for $\lambda>0$,

$$
z_\lambda=1+\eta\lambda,
\qquad
w_\lambda=\frac{d_\lambda}{z_\lambda},
\qquad
\kappa_\lambda=\mu\sqrt{\frac{\lambda}{z_\lambda}}.
$$

The $\kappa_\lambda$ are inverse ranges; the corresponding particle mass, if that representation is used, is $\hbar\kappa_\lambda/c$. The massless pole retains $z_0=1$. Fourier inversion gives the equal-label potential

$$
\boxed{
V(R)=\frac{Q_1Q_2\alpha\hbar c}{R}
\left[1+\sum_{\lambda>0}w_\lambda e^{-\kappa_\lambda R}\right].
}
$$

It is a vector interaction: equal signs repel and opposite signs attract. This is not a universal gravitational potential. For unequal labels, the multiplicity $d_\lambda$ is replaced by $240(P_\lambda)_{ij}$; the equal-label positive-residue results below do not automatically extend to those signed combinations.

Two useful limiting quantities are

$$
\mathcal C(\eta)=1+\sum_{\lambda>0}\frac{d_\lambda}{1+\eta\lambda},
\qquad
\alpha_{\rm UV}=\alpha\mathcal C(\eta).
$$

The potential approaches Coulomb at large $R$, whereas near the origin

$$
V(R)=\frac{Q_1Q_2\alpha_{\rm UV}\hbar c}{R}+O(1).
$$

Kinetic normalization therefore changes the short-distance strength as well as the mediator masses. It is inconsistent to change the masses but retain the old residues.

# A sharp point-source stability boundary

## The semirelativistic comparison problem

For two finite positive constituent masses, define the spinless instantaneous Hamiltonian

$$
H_{\rm SR}=
\sqrt{c^2p^2+m_1^2c^4}
+\sqrt{c^2p^2+m_2^2c^4}
-(m_1+m_2)c^2+V(R),
$$

with opposite unit charges on the same internal label. This is a specific semirelativistic two-body approximation, not a solution of a Dirac or many-body quantum field theory. Relativistic Coulomb singularities and their critical couplings are standard spectral problems [3,4].

**Theorem 1 — Stability and collapse.** For any finite $\mu>0$ and $\eta\ge0$, $H_{\rm SR}$ has a semibounded closed quadratic form when

$$
\alpha_{\rm UV}<\frac4\pi.
$$

If $\alpha_{\rm UV}>4/\pi$, its point-source quadratic form is unbounded below. The equality case is not used in the numerical admissible domain.

*Proof.* In natural units, the sharp Coulomb form inequality is

$$
\frac1R\le\frac\pi2|p|.
$$

Since $e^{-\kappa R}\le1$, $V(R)\ge-\alpha_{\rm UV}/R$. For $\alpha_{\rm UV}<4/\pi$, put $s=\pi\alpha_{\rm UV}/4<1$. Each function $\sqrt{p^2+m_i^2}-s|p|$ is bounded below by $m_i\sqrt{1-s^2}$. Thus

$$
\boxed{
H_{\rm SR}\ge(m_1+m_2)c^2
\left[\sqrt{1-(\pi\alpha_{\rm UV}/4)^2}-1\right].
}
$$

The Coulomb form bound is strictly smaller than the kinetic form, giving the semibounded realization. Conversely,

$$
0\le V(R)+\frac{\alpha_{\rm UV}}R
=\alpha\sum_\lambda w_\lambda\frac{1-e^{-\kappa_\lambda R}}R
\le\alpha\sum_\lambda w_\lambda\kappa_\lambda.
$$

The screened potential differs from the supercritical Coulomb potential by a bounded multiplication operator. For $\psi_a(x)=a^{3/2}\psi(ax)$, the leading kinetic form is $2a\langle|p|\rangle$, and the leading potential form is $-a\alpha_{\rm UV}\langle1/R\rangle$. Sharpness of the Coulomb inequality supplies a trial function with negative leading coefficient when $\alpha_{\rm UV}>4/\pi$. Letting $a\to\infty$ proves unboundedness. $\square$

The analogous static-source, one-body square-root Hamiltonian has threshold $2/\pi$. Taking a source mass to infinity before taking the short-distance limit changes the kinetic coefficient; the two thresholds must not be interchanged.

## Numerical boundary after electromagnetic calibration

For numerical illustration only, set $\alpha$ to the CODATA 2022 fine-structure constant, $7.2973525643\times10^{-3}$ [7]. Then

$$
\alpha_{\rm UV}(0)=240\alpha=1.751364615432.
$$

Because $\mathcal C'(\eta)<0$, each threshold has a unique crossing. The numerical thresholds below hold the central calibration value fixed; the displayed digits describe computation, not independent experimental precision:

| Effective spectral problem | Strictly stable parameter domain |
|:--|:--|
| Two finite masses | $\eta>0.00674414982488$ |
| One particle with an externally fixed source | $\eta>0.03186224990248$ |

The chosen example $\eta=1/20$ has

$$
\alpha_{\rm UV}=0.469551067490,
$$

below both thresholds. The graph, source labels and long-range coupling have not changed. The kinetic term is an independently measurable parameter of the defined action.

![Short-distance strength and the two distinct semirelativistic thresholds. The supplied long-range calibration is the CODATA fine-structure constant. The vertical line marks a theoretical example, not a fitted value.](figures/stability_thresholds.pdf){width=94%}

## An explicit collapse witness for the unmixed theory

The instability at $\eta=0$ can also be exhibited without an extremizing sequence for the sharp inequality. For

$$
\psi_a(R)=\sqrt{a^3/\pi}\,e^{-aR},
$$

Fourier integration gives

$$
\langle|p|\rangle=\frac{8a}{3\pi},\qquad
\left\langle\frac{e^{-\kappa R}}R\right\rangle
=\frac{4a^3}{(2a+\kappa)^2}.
$$

The rest-subtracted kinetic energy of two particles is no greater than $2|p|$. Hence

$$
\langle H_{\rm SR}\rangle
\le\frac{16a}{3\pi}
-\alpha\left[a+4a^3\sum_\lambda
\frac{w_\lambda}{(2a+\kappa_\lambda)^2}\right].
$$

As $a\to\infty$, the coefficient of $a$ is $16/(3\pi)-\alpha_{\rm UV}$. The unmixed value exceeds $16/(3\pi)=1.6976527\ldots$, so this particular upper bound already tends to $-\infty$. Increasing every mediator mass does not cure the arbitrarily short-distance point singularity. A finite source radius or a cutoff changes this extrapolation and defines a different effective problem.

![Analytic upper bounds from shrinking exponential trial states. The negative divergent branch is a constructive instability witness for the unmixed point-source Hamiltonian. The positive curve by itself proves no lower bound; the mixed model's lower bound comes from Theorem 1.](figures/collapse_witness.pdf){width=94%}

# Controlled nonrelativistic binding

## A form bound before numerical diagonalization

Let $m_r=m_1m_2/(m_1+m_2)$, and introduce the reduced-mass Coulomb scales

$$
a_H=\frac{\hbar}{m_rc\alpha},\qquad
E_H=m_rc^2\alpha^2,\qquad
x=R/a_H,\qquad \chi=\mu a_H.
$$

For opposite equal-label charges,

$$
\frac{H_{\rm NR}}{E_H}=T-\frac1x-W(x),
\quad T=-\tfrac12\nabla_x^2,
\quad W(x)=\sum_\lambda w_\lambda\frac{e^{-\beta_\lambda x}}x,
\quad\beta_\lambda=\chi\sqrt{\lambda/z_\lambda}.
$$

All Coulomb-plus-screened nonrelativistic Hamiltonians here are bounded below; the relativistic collapse result is not a claim of nonrelativistic unboundedness. A separate question is whether an ordinary atomic state conceals a much deeper state.

**Theorem 2 — Uniform nonrelativistic enclosure.** Define

$$
\epsilon(\chi,\eta)=2\sum_\lambda\frac{w_\lambda}{\beta_\lambda}
=\frac2\chi\sum_\lambda\frac{d_\lambda}
{\sqrt{\lambda(1+\eta\lambda)}}.
$$

Then $0\le W\le\epsilon T$ as quadratic forms. If $\epsilon<1$, the ordered discrete spectrum obeys the corresponding Coulomb comparison, and in particular

$$
E_0/E_H\ge-\frac1{2(1-\epsilon)},
\qquad
E_1/E_H\ge-\frac1{8(1-\epsilon)}.
$$

*Proof.* The zero-energy Green kernel of $T$ is $(2\pi|x-y|)^{-1}$. Apply the Schur test to

$$
K(x,y)=\frac{\sqrt{W(x)W(y)}}{2\pi|x-y|}
$$

with weight $h(x)=\sqrt{W(x)}$. The Schur bound is the supremum of $T^{-1}W$. For radial nonnegative $W$, Newton's integral formula shows that this supremum is attained at the origin and equals

$$
2\int_0^\infty rW(r)\,dr
=2\sum_\lambda w_\lambda/\beta_\lambda=\epsilon.
$$

The resulting Birman–Schwinger norm bound is equivalent to $W\le\epsilon T$. Therefore $H_{\rm NR}/E_H\ge(1-\epsilon)T-1/x$. A coordinate dilation gives that comparison operator's levels $-1/[2(1-\epsilon)n^2]$. The min–max principle gives the asserted bounds. $\square$

For $\eta=1/20$, $\epsilon=33.1692857576/\chi$. This bound controls the entire Hilbert space rather than only the basis used in a numerical solver.

## Interval-certified ground energies

A variational estimate alone is an upper bound and does not exclude an unseen deeper state. We combine it with a spectral-gap bound. For a normalized trial state, let

$$
\bar E=\langle H\rangle,\qquad
\sigma^2=\|(H-\bar E)\psi\|^2.
$$

If $b$ is a rigorous lower bound for the first excited energy and $\bar E<b$, the Temple inequality is

$$
\boxed{\bar E-\frac{\sigma^2}{b-\bar E}\le E_0\le\bar E.}
$$

This follows by averaging $(H-E_0)(H-b)\ge0$ over the spectral measure. Residual-based eigenvalue bounds are standard tools; here the residual is that of the full radial differential operator, not just the finite generalized eigenproblem [5].

We use normalized radial functions $u_a(x)=2a^{3/2}xe^{-ax}$ with positive exponents. All overlap, Hamiltonian and differential-residual integrals are analytic. Floating-point optimization chooses a trial state; its stored binary coefficients then define exact rational inputs for an outward interval evaluation at 60 decimal digits. Final endpoints are rounded outward to 12 decimal places by exact rational floor and ceiling operations. Details and reproducible trial coefficients are supplied in Appendix A and the data files.

At the exact model value $\eta=1/20$, the dimensionless ground energies satisfy

| $\chi$ | Lower bound on $E_0/E_H$ | Upper bound on $E_0/E_H$ | Enclosure width |
|--:|--:|--:|--:|
| 100 | $-0.502098427119$ | $-0.502098421783$ | $5.336\times10^{-9}$ |
| 1000 | $-0.500017663747$ | $-0.500017661435$ | $2.312\times10^{-9}$ |

These are enclosures of the actual ground energy of the stated nonrelativistic point-source operator. They exclude a hidden much deeper state at these settings. They do not include radiative, spin, recoil beyond the reduced-mass approximation, or nuclear-structure corrections, and are not measured hydrogen levels.

![Ground-state binding compared with first-order perturbation. The unmixed and mixed models are distinct specified kinetic choices. The squares identify settings with full-operator interval enclosures; their widths are smaller than the symbols. The curve is a nonrelativistic spectrum, so it must not be used to infer semirelativistic stability.](figures/ground_state_control.pdf){width=94%}

# A response coefficient that kinetic mixing cannot remove

## Static momentum response

Let $q$ denote the magnitude of the spatial wave number. Remove the common Coulomb pole and the overall charge factor from the equal-label static propagator. The remaining response is

$$
\boxed{
\mathcal A(q)=\sum_{\lambda>0}
\frac{d_\lambda}{\mu^2\lambda+z_\lambda q^2}.
}
$$

It has dimensions of length squared. Although both $w_\lambda$ and $\kappa_\lambda$ depend on $\eta$,

$$
\frac{w_\lambda}{\kappa_\lambda^2}
=\frac{d_\lambda}{\mu^2\lambda}.
$$

Thus the zero-momentum coefficient depends on the mass stiffness but not on the kinetic normalization.

**Theorem 3 — Fixed-stiffness contact invariant.** For the stated action,

$$
\boxed{
\mathcal A(0)=\frac{S_1}{\mu^2},\qquad
S_1=\sum_{\lambda>0}\frac{d_\lambda}{\lambda}
=\frac{211733}{48720}.
}
$$

More generally, this statement holds for any positive kinetic form diagonal in the same spectral projectors with $z_0=1$, while the mass stiffness remains $\mu^2L$. It is an algebraic tree-level identity, not an all-order nonrenormalization theorem.

The inverse-range limit and a large-$\eta$ limit must not be exchanged. At fixed $\mu$, sufficiently large $\eta$ makes the massive poles light as well as weak. A contact approximation requires $q\ll\min\kappa_\lambda$; outside that domain, $\mathcal A(0)$ is not the response at finite $q$.

![The screened momentum response with its massless pole removed. Kinetic normalization changes the finite-momentum shape. Every curve has the same zero-momentum limit $\mu^2\mathcal A(0)=S_1$ at fixed mass stiffness.](figures/contact_response.pdf){width=94%}

## A two-parameter model with a parameter-independent consistency relation

Expand

$$
\mathcal A(q)=\mathcal C_0-\mathcal C_1q^2
+\mathcal C_2q^4+O(q^6).
$$

Define the inverse spectral moments

$$
S_j=\sum_{\lambda>0}d_\lambda\lambda^{-j}.
$$

The first three are

| Moment | Exact value | Decimal value |
|:--|:--|--:|
| $S_1$ | $211733/48720$ | 4.34591543514 |
| $S_2$ | $194690771/2373638400$ | 0.0820220851668 |
| $S_3$ | $190098318677/115643662848000$ | 0.00164382823923 |

For $Z=I+\eta L$,

$$
\mathcal C_0=\frac{S_1}{\mu^2},\qquad
\mathcal C_1=\frac{S_2+\eta S_1}{\mu^4},\qquad
\mathcal C_2=\frac{S_3+2\eta S_2+\eta^2S_1}{\mu^6}.
$$

The first two coefficients determine the model parameters:

$$
\boxed{
\mu^2=\frac{S_1}{\mathcal C_0},\qquad
\eta=\frac{\mathcal C_1\mu^4-S_2}{S_1}.
}
$$

Consequently the third coefficient is not another fit freedom.

**Theorem 4 — Three-coefficient consistency relation.** The pole-subtracted response of every member of this two-parameter family obeys

$$
\boxed{
\mathcal C_0\mathcal C_2-\mathcal C_1^2
=\mathcal K\mathcal C_0^4,
\qquad
\mathcal K=\frac{S_1S_3-S_2^2}{S_1^4}.
}
$$

In exact arithmetic,

$$
\mathcal K=
\frac{2345590995862800}{2009806303237007897521}
=1.1670731612717976\times10^{-6}.
$$

*Proof.* Substitute the three expressions above. The linear and quadratic powers of $\eta$ cancel from $\mathcal C_0\mathcal C_2-\mathcal C_1^2$, leaving $(S_1S_3-S_2^2)/\mu^8$. Use $\mu^{-8}=\mathcal C_0^4/S_1^4$. $\square$

Cauchy–Schwarz gives $S_1S_3>S_2^2$, because the positive spectral support contains distinct eigenvalues. The nonzero coefficient therefore encodes a spectral spread. It would vanish for one effective massive pole. Its numerical value is a prediction of this graph and kinetic family, not a consequence of normalization alone. Agreement would be necessary for this model, not a unique identification of the graph: other spectra can share the same first moments.

The domain $\eta\ge0$ also requires

$$
\mathcal C_1\ge\frac{S_2}{S_1^2}\mathcal C_0^2.
$$

The stability requirement strengthens this inequality by replacing $S_2$ with $S_2+\eta_{\rm crit}S_1$ for the chosen two-body approximation. Parameter inference can therefore be checked for both spectral consistency and stability without consulting a desired atomic answer.

## Remainder and model discrimination

For $q\ge0$, each denominator is positive and

$$
0\le\mathcal A(q)-[\mathcal C_0-\mathcal C_1q^2]
\le\mathcal C_2q^4.
$$

This follows from the exact identity $(1+t)^{-1}=1-t+t^2/(1+t)$. It supplies an error control when extracting low-momentum coefficients. Recovering $\mathcal K$ can be experimentally demanding because it is a small difference of larger positive terms; algebraic identifiability is not a claim of achievable measurement precision.

As a noise-free reproducibility exercise, the code sets $\mu=3$ in one declared inverse-length unit and $\eta=1/20$, reconstructs these values from $\mathcal C_0,\mathcal C_1$, and correctly predicts $\mathcal C_2$. No measured data are used in that exercise.

A broader positive kinetic form $Z=I+\eta L+\zeta L^2$ still preserves the contact coefficient, but generally violates Theorem 4. For $\zeta=0.001$, the corresponding normalized combination is $7.62015658\times10^{-7}$ rather than $\mathcal K$. The additional term couples graph-distance-two sites and lies outside the stated nearest-neighbour kinetic law. This control demonstrates that the relation can distinguish models; it is not an identity obeyed by every positive response.

# Linked force, phase and spectroscopy

## Force and interferometric phase

Set $\mathcal F(R)=1+\sum w_\lambda e^{-\kappa_\lambda R}$. Direct differentiation gives the force coefficient

$$
\boxed{
\frac{F_R}{Q_1Q_2\alpha\hbar c/R^2}
=1+\sum_\lambda w_\lambda
(1+\kappa_\lambda R)e^{-\kappa_\lambda R}.
}
$$

For a stationary source and a coherent charged probe held for the same calibrated duration $T$ at radii $R_1,R_2$, after cancellation of common apparatus phases,

$$
\Delta\phi=-\frac{T}{\hbar}[V(R_1)-V(R_2)].
$$

This is the quasistatic limit of a closed-path source-probe phase, with the endpoint convention fixed. It assumes negligible recoil, emission and retained which-path information. An ideal balanced recombiner gives $P_+=(1+\cos\Delta\phi)/2$. Once the source charges, $\alpha$, $\mu$ and $\eta$ are set, the force and phase have no separate internal gate parameter.

![Force and potential departures for $\eta=1/20$. They are outputs of the same response, but differentiation changes their fractional corrections. The plotted distances are in units of $\mu^{-1}$, not assigned laboratory separations.](figures/force_response.pdf){width=94%}

## Analytic atomic shifts

For weak screened corrections on Coulomb states, let $t_\lambda=1+\beta_\lambda$. The first-order level shifts in reduced-mass Hartree units are

$$
\frac{\delta E_{1S}}{E_H}
=-4\sum_\lambda\frac{w_\lambda}{(2+\beta_\lambda)^2},
$$

$$
\frac{\delta E_{2S}}{E_H}
=-\sum_\lambda w_\lambda
\left[\frac1{2t_\lambda^2}-\frac1{t_\lambda^3}
+\frac3{4t_\lambda^4}\right],
\qquad
\frac{\delta E_{2P}}{E_H}
=-\sum_\lambda\frac{w_\lambda}{4t_\lambda^4}.
$$

These are integrals over specified unperturbed states, not a claim of exact interacting eigenvalues. Their difference is

$$
\frac{\delta(E_{2S}-E_{2P})}{E_H}
=-\sum_\lambda\frac{w_\lambda\beta_\lambda^2}
{2(1+\beta_\lambda)^4}.
$$

When all $\beta_\lambda\gg1$, the leading short-range terms are

$$
\frac{\delta E_{nS}}{E_H}
=-\frac{4S_1}{n^3\chi^2}+o(\chi^{-2}),
\qquad
\delta E_{nP}=o(\chi^{-2}).
$$

At fixed finite $\eta$, the Coulomb integrals have a further inverse-range expansion. The leading coefficient is independent of kinetic normalization because it is the same $\mathcal C_0$ already obtained from the propagator. First-order spectroscopic shifts then satisfy

$$
\boxed{
\frac{\delta(E_{2S}-E_{2P})}
{\delta(E_{2S}-E_{1S})}\longrightarrow-\frac17.
}
$$

The $-1/7$ ratio is a generic leading contact signature for these Coulomb states; it does not uniquely identify $E_8$. The graph-specific information is in $S_1$, the finite-range corrections and the higher response-coefficient relation. Weak binding and short range must be checked separately before using the first-order formula as a measured-level prediction.

![First-order spectroscopic ratios approaching the contact limit. Different kinetic coefficients change the finite-range approach but not the leading ratio. Ordinary electromagnetic, recoil and nuclear contributions are not included in these plotted new-interaction shifts.](figures/spectroscopic_ratio.pdf){width=94%}

# Experimental interpretation and parameter discipline

The theory is specified before comparison. The long-range charge calibration fixes $\alpha$. Two independent pieces of screened-response information determine $\mu$ and $\eta$. A third coefficient, the force at another separation, or a spectroscopic quantity then becomes a prediction rather than another independent adjustment. Whether a real dataset resolves those quantities depends on its momentum window and covariance.

Atomic spectroscopy is an established way to test additional screened interactions [6]. A necessary complication is degeneracy with ordinary fitted parameters. In the contact limit, the new potential for opposite charges is

$$
\delta V=-4\pi\alpha\hbar c\frac{S_1}{\mu^2}\delta^{(3)}(R).
$$

The leading finite-charge-radius correction has the form

$$
\delta V_{\rm radius}=\frac{2\pi}{3}\alpha\hbar c\,r_N^2\delta^{(3)}(R).
$$

Thus, at this order alone, the new interaction is equivalent to the shift

$$
\boxed{\delta r_N^2=-\frac{6S_1}{\mu^2}.}
$$

An apparent contact signal can be absorbed into a fitted radius. A radius determined from the same affected observables is not an independent null test. A defensible likelihood must jointly treat charge-radius information, the Rydberg calibration, standard electromagnetic corrections, source form factors and covariance, or obtain independent finite-momentum or different-source information. The coefficient relations derived above constrain that comparison but do not replace it.

The static equal-label response also does not establish that electrons and nuclei occupy the same internal vertex. That source assignment is part of this model's experimental hypothesis. Other charge profiles predict different screened residues and must be compared as different models.

Finally, the action is a quadratic effective description at a stated matching scale. Generic radiative and higher-derivative corrections can enlarge its kinetic and mass operators [2]. No all-order symmetry protection is claimed for $Z=I+\eta L$. The three-coefficient relation is the exact tree-level prediction of that law; applying it at higher accuracy requires matching the corresponding effective operators. Stability of $H_{\rm SR}$ does not establish stability of the full field-theory vacuum, while its supercritical collapse identifies failure of an uncut point-source instantaneous extrapolation rather than an experimental exclusion of the entire gauge theory.

# Conclusions

A connected $E_8$-root interaction graph yields one collective long-range vector and four massive spectral multiplets. Its static response becomes a definite two-parameter family after the long-range coupling is calibrated. Positive nearest-neighbour kinetic mixing leaves that collective mode intact and permits a semirelativistically stable point-source domain. In contrast, the unmixed electromagnetic normalization is supercritical in the specified spinless two-body Hamiltonian, independently of mediator range.

The nonrelativistic ground states can be enclosed rather than inferred from small perturbative shifts. At two explicit stable-kinetic examples, full-operator Temple bounds rule out a hidden deep state and provide reproducible numerical intervals. These conclusions are mathematical properties of the defined physical approximations, with their domains stated.

The same kinetic normalization that controls the short-distance strength cannot eliminate the leading contact response while the mass stiffness is fixed. Two measured response coefficients determine $\mu$ and $\eta$; the third must obey a graph-specific exact relation. Static forces, phase differences and atomic shifts are therefore linked consequences of one action, not independently selected formulas. The resulting model has explicit stability criteria, parameter-identification equations and observables capable of rejecting its nearest-neighbour kinetic law.

# Appendix A: Full-operator eigenvalue verification {.unnumbered}

For unnormalized radial basis elements $xe^{-ax}$ and $xe^{-bx}$, with $t=a+b$,

$$
S_{ab}=\frac2{t^3},\qquad
T_{ab}=\frac{ab}{t^3},\qquad
V_{ab}=-\frac1{t^2}-\sum_\lambda\frac{w_\lambda}{(t+\beta_\lambda)^2}.
$$

The program first solves the generalized Ritz problem with an explicit overlap cutoff. A finite-matrix residual alone does not certify the differential equation. For a trial energy $e$,

$$
(H-e)[xe^{-ax}]
=\left[(a-1)-\left(\frac{a^2}{2}+e\right)x
-\sum_\lambda w_\lambda e^{-\beta_\lambda x}\right]e^{-ax}.
$$

Products of these residuals integrate to sums of $1/t$, $1/t^2$, $2/t^3$ and corresponding shifted denominators. All trial coefficients and exponents are stored as exact hexadecimal binary floats. They are converted into rational interval inputs before square roots and integrals are evaluated. This fixes a genuine trial function regardless of the optimization accuracy.

The certificate includes the norm interval, Rayleigh interval, full differential-residual variance, first-excited lower bound, final outward-rounded energy enclosure and independent larger-basis comparison. The interval widths certify only the stated operator at the stated parameters. Physical-model uncertainties are separate and not represented by these numerical widths.

# Appendix B: Reproducibility and attribution {.unnumbered}

The source package contains the paper in Markdown and LaTeX, the PDF, six numerical figures, the model functions, an executable verification suite, exact graph-cycle data, analytic coefficient tables and the binary trial states used for interval spectral bounds. The calculations use Python, NumPy, SciPy and mpmath; Matplotlib generates the figures. No network connection is required to rerun them.

```text
python src/verify.py --out .
python src/check_enclosures.py --out . --precision 80
python src/figures.py --out .
```

The verification suite checks 78 grouped assertions, including graph enumeration, exact boundary and spectral identities, direct matrix-resolvent comparisons, rational parameter elimination, analytic radial integrals, stability thresholds, the explicit collapse witness and the Temple enclosures. The finite cycle calculation is exhaustive for the declared graph. Random sampling is not used to infer its rank.

All plotted curves are calculated theoretical responses. The only empirical numerical calibration in the examples is the cited CODATA fine-structure constant. No spectroscopic or scattering dataset is fitted and no new experimental exclusion is reported. Standard graph-gauge, spectral-bound and spectroscopy methods are attributed below. AI-assisted symbolic, numerical and editorial tools were used in preparing the manuscript; the accompanying equations, inputs and executable checks make the calculations independently inspectable.

# References {.unnumbered}

[1] N. Kan and K. Shiraishi, “Divergences in QED on a Graph,” *Journal of Mathematical Physics* **46**, 112301 (2005). arXiv:hep-th/0409268. DOI: 10.1063/1.2109687.

[2] K. R. Dienes, C. Kolda and J. March-Russell, “Kinetic Mixing and the Supersymmetric Gauge Hierarchy,” *Nuclear Physics B* **492**, 104–118 (1997). arXiv:hep-ph/9610479. DOI: 10.1016/S0550-3213(97)00173-9.

[3] I. W. Herbst, “Spectral theory of the operator $(p^2+m^2)^{1/2}-Ze^2/r$,” *Communications in Mathematical Physics* **53**, 285–294 (1977). DOI: 10.1007/BF01609852.

[4] W. Lucha and F. F. Schöberl, “The Spinless Relativistic Yukawa Problem,” *International Journal of Modern Physics A* **29**, 1450195 (2014). arXiv:1410.5241. DOI: 10.1142/S0217751X14501954.

[5] P. Zhu, M. E. Argentati and A. V. Knyazev, “Bounds for the Rayleigh quotient and the spectrum of self-adjoint operators,” *SIAM Journal on Matrix Analysis and Applications* **34**, 244–256 (2013). arXiv:1207.3240. DOI: 10.1137/120884468.

[6] J. Jaeckel and S. Roy, “Spectroscopy as a test of Coulomb's law: A probe of the hidden sector,” *Physical Review D* **82**, 125020 (2010). arXiv:1008.3536. DOI: 10.1103/PhysRevD.82.125020.

[7] National Institute of Standards and Technology, *2022 CODATA adjustment: Fundamental Physical Constants, Extensive Listing*, fine-structure constant entry. Numerical value retrieved 20 September 2026.
