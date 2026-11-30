---
title: "Source Selection and Range Tests in an $E_8$-Indexed Gauge Theory"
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

A prediction for a force requires both a propagator and a source. We determine how source preparation and finite spatial extent affect the observable response of an Abelian gauge network indexed by the 240 roots of $E_8$. The gauge kinetic and mass operators are fixed to $Z=I+\eta L$ and $\mu^2L$. A gauge-covariant vectorlike matter action with homogeneous internal hopping selects a unique lightest internal profile. Its elastic coupling to every massive vector vanishes, while its inelastic transition strengths and virtual polarizability are calculable. A single local defect produces a continuously localized stationary source with an exact resolvent wavefunction, replacing an assigned charge profile by a specified preparation mechanism. For extended sources, the first three point-pole-subtracted coefficients depend on spatial charge moments through order six. An exact positive-density counterexample demonstrates the resulting local non-identifiability. We then derive two source-independent ratios of differences of squared interaction ranges, $29/7$ and $25/4$, that survive unknown compact spherical source sizes whenever the relevant modes remain visible. A quasistatic matter-wave phase likelihood and a multiprecision information calculation quantify the severe conditioning of one illustrative range measurement. The analysis supplies source-selection rules, nuisance-corrected observables and explicit criteria for testing the fixed interaction law.

**Keywords:** source preparation; Abelian gauge networks; $E_8$ root graph; finite-size form factors; interaction ranges; statistical identifiability.

# Introduction

The internal spectrum of an interaction does not determine which of its modes a physical source excites. Nor does an algebraic relation among point-source response coefficients automatically become a relation among measured coefficients. A stationary source can project out entire spectral sectors, while finite spatial extent can mix the remaining interaction coefficients with ordinary charge moments.

The gauge-network studies [1,2] describe a connected internal graph with one massless common vector, four massive vector multiplets and a gapped cycle-scalar complement. Their propagator yields linked potential, force, phase and bound-state responses. The static kinetic law $Z=I+\eta L$ has an exact three-coefficient identity for sources on the same internal vertex. This paper determines which parts of that identity depend on the source and develops a different test using the interaction ranges themselves.

Graph gauge fields and link-covariant matter couplings are established constructions [3,4]. We use them to make a particular source model explicit. The lightest homogeneous source is not a root-localized state. A root-localized preparation therefore needs a retaining mechanism or a specified short-time protocol. An elementary local defect provides a stationary realization and permits its spectral residues to be calculated without assigning four independent weights.

Finite-source analysis is then performed at the level of the complete propagator, including the massless pole. This order is essential: the finite-size correction to the Coulomb term contributes at the same orders as the screened force. Form-factor extraction and correlated calibration are well-established difficulties in scattering and spectroscopy [5,6]; here they are evaluated for the exact graph response. Finally, the pole positions provide two invariant range relations that do not require knowledge of the source residues. Their algebraic identifiability and their statistical precision are assessed separately.

# Fixed interaction and measurement domain

## Internal graph and propagator

Let $\Phi$ be the 240 roots of squared norm two in the conventional $E_8$ realization. Two roots are adjacent when their inner product is one. The graph Laplacian and its spectrum are

$$
L=56I_{240}-A,\qquad
\operatorname{spec}L=
\{0^{(1)},28^{(8)},48^{(35)},58^{(112)},60^{(84)}\}.
$$

Write $P_\lambda$ for its orthogonal spectral projectors and $d_\lambda$ for their ranks. The superscripts above denote multiplicities. With $N=240$ and $\mathbf1$ the all-ones column,

$$
P_0=\frac{\mathbf1\mathbf1^T}{N},\qquad
P_\lambda=\prod_{\rho\ne\lambda}\frac{L-\rho I}{\lambda-\rho}.
$$

The projectors are rational matrices. The source package reconstructs them from the root coordinates and checks the integer minimal-polynomial identity.

We keep the gauge action of [2] fixed. In natural units $\hbar=c=1$, with metric signature $(+---)$,

$$
\begin{aligned}
\mathcal L_{\rm g}={}&-\frac14F_{\mu\nu}^{T}ZF^{\mu\nu}
+\frac{f^2}{2}(D_\mu\theta)^T(D^\mu\theta)
-\frac{f^2\nu^2}{2}\theta^TCC^T\theta,\\
Z={}&I+\eta L,\qquad D_\mu\theta=\partial_\mu\theta-gB^TA_\mu,
\qquad \mu=gf.
\end{aligned}
$$

Here $B$ is the vertex-edge incidence matrix, $C$ the edge-triangle boundary matrix, and $BC=0$. The positive triangle term gaps the physical cycle coordinates in the quadratic vacuum [1]. Physical spacetime is flat $3+1$-dimensional spacetime; the internal label is not a spatial coordinate. The local gauge algebra is $\mathfrak u(1)^{240}$, not $\mathfrak e_8$. The independent constants satisfy $g,f,\nu>0$ and $\eta\ge0$.

For conserved external currents the static propagator is

$$
\widetilde G(q)=\frac{P_0}{q^2}
+\sum_{\lambda>0}\frac{P_\lambda}
{\mu^2\lambda+(1+\eta\lambda)q^2}.
$$

After common-charge calibration, $\alpha=g^2/(4\pi N)$. Each nonzero sector has inverse range

$$
\boxed{\kappa_\lambda^2=\frac{\mu^2\lambda}{1+\eta\lambda}.}
$$

The results below use this tree-level quadratic response. Matter-loop matching, noninstantaneous exchange and nonlinear source backreaction are not incorporated into that operator.

## What counts as a source profile

A prescribed source of total signed charge $Q$ has an internal profile $p\in\mathbb R^N$ satisfying $\mathbf1^Tp=1$. For an elastic one-particle mass eigenstate $\psi$ with canonical site-current coupling, the corresponding profile is $p_i=|\psi_i|^2$. A prepared ensemble of vertex labels is a different object: the joint distribution of the two source labels can matter even when their mean profiles coincide.

This paper distinguishes three measurement regimes. A static mean interaction uses prescribed profiles and specified pair statistics. An elastic scattering amplitude uses a current matrix element between the same internal source states. An inclusive transition measurement sums squared amplitudes over accessible final internal states. Replacing one of these objects by another changes the observable.

# Source profiles and spectral residues

## The general static response

For profiles $p,s$ of unit total charge, remove the common Coulomb pole and the overall charge normalization. The screened response is

$$
\boxed{
\mathcal A_{p,s}(q)=\sum_{\lambda>0}
\frac{w_\lambda(p,s)}{\mu^2\lambda+(1+\eta\lambda)q^2},
\quad w_\lambda(p,s)=N p^TP_\lambda s.
}
$$

For identical profiles, $w_\lambda(p,p)=N\|P_\lambda p\|^2\ge0$, and

$$
\boxed{\sum_{\lambda>0}w_\lambda(p,p)=N\|p\|^2-1.}
$$

This follows immediately from $\sum_{\lambda>0}P_\lambda=I-P_0$ and $p^TP_0p=1/N$. For nonnegative $p_i$, the total screened residue lies between zero and $N-1=239$. The lower endpoint is the uniform profile; the upper endpoint is a single vertex.

The source dependence is already visible in

$$
p_\epsilon=(1-\epsilon)\frac{\mathbf1}{N}+\epsilon e_i,
\qquad 0\le\epsilon\le1.
$$

Transitivity gives $(P_\lambda)_{ii}=d_\lambda/N$, hence

$$
w_\lambda(p_\epsilon,p_\epsilon)=\epsilon^2d_\lambda.
$$

The long-range charge is unchanged, while the massive response can be reduced continuously to zero. A null screened-force measurement alone therefore does not distinguish short interaction range from weak excitation of the relative internal modes.

## Pair correlations cannot be inferred from marginal charges

Consider two preparations with individually uniform random vertex labels. If the sources share the same random label, the mean screened coefficients are $d_\lambda$. If their labels are independently sampled, the mean screened coefficients vanish. In both cases the marginal charge profile is $\mathbf1/N$.

The distinction is the joint matrix

$$
\mathbb E[p s^T]=\frac{I}{N}
\quad\hbox{or}\quad
\mathbb E[p s^T]=\frac{\mathbf1\mathbf1^T}{N^2}.
$$

It enters the mean interaction through $N\operatorname{Tr}(P_\lambda\mathbb E[sp^T])$. These conclusions concern the *mean potential*, not an averaged cross section or fringe probability. For independent random labels the interaction still fluctuates. With

$$
K_R=P_0+\sum_{\lambda>0}f_\lambda(R)P_\lambda,
\qquad f_\lambda(R)=\frac{e^{-\kappa_\lambda R}}{1+\eta\lambda},
$$

uniform independent vertices $i,j$ give

$$
\mathbb E[N(K_R)_{ij}]=1,\qquad
\operatorname{Var}[N(K_R)_{ij}]=\sum_{\lambda>0}d_\lambda f_\lambda(R)^2.
$$

The variance identity follows from the Frobenius norm of $K_R$. It provides a direct check against averaging the charge before computing a nonlinear detector statistic.

# A dynamical matter realization

## Gauge-covariant homogeneous hopping

Introduce one vectorlike Dirac field $\Psi_i$ at each internal vertex. For an oriented edge $e:i\to j$, set $U_e=e^{-i\theta_e}$ and

$$
\nabla_e\Psi=\Psi_j-U_e\Psi_i.
$$

The matter action is

$$
\boxed{
\mathcal L_{\rm m}=
\sum_i\overline\Psi_i(i\gamma^\mu D_{i\mu}-m)\Psi_i
-t_{\rm s}\sum_{e:i\to j}
(\overline\Psi_j-\overline\Psi_iU_e^\dagger)
(\Psi_j-U_e\Psi_i),
}
$$

with $D_{i\mu}=\partial_\mu+igA_{i\mu}$ and $m,t_{\rm s}>0$. The additional coefficient $t_{\rm s}$ is a matter hopping energy, not the gauge inverse-range parameter $\mu$.

Under

$$
A_{i\mu}\mapsto A_{i\mu}+\partial_\mu\omega_i,
\quad \Psi_i\mapsto e^{-ig\omega_i}\Psi_i,
\quad \theta_e\mapsto\theta_e+g(\omega_j-\omega_i),
$$

$\nabla_e\Psi$ transforms with the phase at its terminal vertex. Each hopping term is therefore gauge invariant. Equal coefficients implement graph-edge locality and Weyl symmetry. The matter action is vectorlike rather than the chiral vertex-edge assignment of [3]; left and right charges are paired at every site. The compact global completion is not needed for this local fluctuation analysis.

Hopping transfers site charge. Its site fermion currents must not be constrained individually to obey the external-current condition used for prescribed sources. Their exchange is accompanied by the link-field current; the combined gauge Ward identity and total diagonal charge remain conserved. Coupling the matter through $D_i$ replaces, rather than duplicates, an external current term.

In the trivial-link vacuum $\theta=0$, the mass matrix is

$$
\boxed{M_{\rm m}=mI+t_{\rm s}L.}
$$

This is an explicit matter-sector postulate. It fixes a family of source states and masses once $m,t_{\rm s}$ are supplied; it does not assign those parameters to observed particle species.

## The lightest source is elastically selective

**Theorem 1 — Homogeneous source-selection rule.** For $m,t_{\rm s}>0$, the matter mass matrix has a unique lightest internal state

$$
|0\rangle=\frac{\mathbf1}{\sqrt N},\qquad M_0=m.
$$

Its diagonal coupling to every massive vector mode vanishes. Its diagonal coupling to the common vector is $g/\sqrt N$. A normalized vector eigenmode $v_{\lambda a}$ in a nonzero graph sector couples the lightest source only to the corresponding matter sector, with squared internal matrix element $g^2/[N(1+\eta\lambda)]$.

*Proof.* Connectivity gives the unique kernel of $L$, and every other eigenvalue is positive. The canonically normalized vector mode couples through the internal charge operator

$$
Q_{\lambda a}=\frac{g}{\sqrt{1+\eta\lambda}}
\operatorname{diag}(v_{\lambda a}).
$$

For $\lambda>0$, $\mathbf1^Tv_{\lambda a}=0$, so

$$
\langle0|Q_{\lambda a}|0\rangle=0,
\qquad
Q_{\lambda a}|0\rangle=
\frac{g}{\sqrt{N(1+\eta\lambda)}}|v_{\lambda a}\rangle.
$$

The common normalized vector has every component $1/\sqrt N$ and therefore acts as $gI/\sqrt N$. Orthogonality completes the transition statement. $\square$

Summing the squared internal matrix elements over the $d_\lambda$ matched mode pairs gives

$$
\boxed{
\mathcal W_\lambda=\frac{g^2d_\lambda}{N(1+\eta\lambda)},
\qquad \Delta_\lambda=t_{\rm s}\lambda.
}
$$

$\Delta_\lambda$ is the rest-energy gap of the matter state. These are reduced internal strengths and thresholds, not complete cross sections: source kinematics, polarization, recoil and the production of the incident mode must also be specified.

For two lightest sources, one-vector exchange has only the common Coulomb contribution in an elastic ground-to-ground matrix element. The massive fields have not been removed. They remain in inelastic channels and virtual corrections. A uniform classical charge profile and a uniform quantum state agree on this elastic mean but are not interchangeable for all final-state measurements.

A single-vertex matter state is not stationary when $t_{\rm s}>0$. At a vertex,

$$
\langle L\rangle=56,\qquad
\langle L^2\rangle=3192,\qquad
\operatorname{Var}(t_{\rm s}L)=56t_{\rm s}^2.
$$

A sustained root-local source thus requires localization, a short-time preparation, or a different source Hamiltonian. It cannot be treated as the homogeneous ground state.

## Virtual response remains calculable

Fix a stationary link gauge and an externally sustained, weak relative electrostatic potential $\Phi$. In the internal positive-energy rest-state reduction, the perturbation is $V=g\operatorname{diag}(\Phi_i)$. Ordinary nondegenerate perturbation theory gives

$$
\boxed{
\Delta E=g\overline\Phi
-\frac{g^2}{Nt_{\rm s}}\Phi^TL^+\Phi+O(V^3/\Delta_{28}^2),
\quad L^+=\sum_{\lambda>0}\frac{P_\lambda}{\lambda}.
}
$$

The first-order term is the mean potential. The second-order term follows by summing transitions with energy denominators $t_{\rm s}\lambda$. It depends only on the relative part of $\Phi$ and is unchanged by $\Phi\mapsto\Phi+a\mathbf1$. The internal polarizability tensor in the convention $\Delta E^{(2)}=-\Phi^T\mathsf P\Phi/2$ is

$$
\mathsf P=\frac{2g^2}{Nt_{\rm s}}L^+.
$$

This is a response to a specified relative background, not a new diagonal massive charge or a complete two-source force at the next exchange order. In the stationary link gauge, a relative $A_0$ corresponds to the gauge-invariant link combination $D_0\theta$; a change of gauge also changes the link clock. The background must be supplied by a compatible external source.

![Internal polarizability of the homogeneous source. A relative field in the graph level 28 is applied with a specified normalized spatially constant internal profile. The solid curve diagonalizes the internal Hamiltonian; the dashed curve uses its quadratic weak-field response. The bare mass is an additive constant and is not fitted.](figures/source_polarizability.pdf){width=91%}

# A stationary localized source from one defect

## Exact resolvent wavefunction

A gauge-invariant mass defect on vertex $i$ replaces the internal mass matrix by

$$
M_i=mI+t_{\rm s}L-\Delta|i\rangle\langle i|,
\qquad \Delta>0.
$$

Choosing $m>\Delta$ is sufficient for positive masses. The defect selects an internal label; it is a physical preparation parameter. It does not alter the gauge kinetic or mass operators.

**Theorem 2 — Defect-selected stationary profile.** There is a unique ground eigenvalue $m-t_{\rm s}a$ below $m$, where $a>0$ solves

$$
\boxed{
\frac{\Delta}{t_{\rm s}}=
\frac{N}{\displaystyle\sum_\lambda d_\lambda/(\lambda+a)}.
}
$$

The normalized ground state and its elastic charge profile are

$$
|\psi_a\rangle=
\frac{(L+aI)^{-1}|i\rangle}
{\sqrt{\langle i|(L+aI)^{-2}|i\rangle}},
\qquad p_j(a)=|\langle j|\psi_a\rangle|^2.
$$

*Proof.* An eigenvector at $-a$ for $L-(\Delta/t_{\rm s})|i\rangle\langle i|$ obeys

$$
|\psi\rangle=\frac{\Delta}{t_{\rm s}}
\langle i|\psi\rangle(L+aI)^{-1}|i\rangle.
$$

Taking its $i$ component gives the secular equation. Its resolvent diagonal is $N^{-1}\sum_\lambda d_\lambda/(\lambda+a)$. This strictly decreases from infinity to zero as $a$ runs from zero to infinity, so the solution is unique. A rank-one negative perturbation of a nonnegative matrix has at most one negative eigenvalue; the uniform trial vector guarantees one. The resolvent of a connected graph Laplacian at $a>0$ is strictly positive, so the ground state can be chosen positive. Normalization gives the formula. $\square$

As $\Delta/t_{\rm s}\to0$, the profile tends to $\mathbf1/N$. As $\Delta/t_{\rm s}\to\infty$, it tends to $e_i$. The screened residues are no longer independently assigned:

$$
w_\lambda(a)=Np(a)^TP_\lambda p(a).
$$

They are rational for rational $a$, because normalization of the resolvent wavefunction leaves a rational expression in its component squares. The calculation uses the five root-relation cells to evaluate these fractions exactly.

| $a$ | $\Delta/t_{\rm s}$ | Charge on the selected vertex | Total screened residue / 239 |
|--:|--:|--:|--:|
| 0.1 | 16.739052 | 0.008558 | 0.000020 |
| 1 | 45.579699 | 0.107081 | 0.010720 |
| 10 | 63.812249 | 0.875652 | 0.765905 |
| 100 | 155.556553 | 0.996420 | 0.992823 |

Values are calculated from the stated defect, not inferred from a measured force. The tabulated total residues are rounded; exact/rational data accompany the article.

![Stationary source localization and screened coupling from a single internal defect. The charge density and the total massive-mode residue are distinct quantities. The uniform source and the nearly vertex-local source are limiting preparations of the same hopping model.](figures/source_localization.pdf){width=91%}

## What happens to the earlier moment identity

For a fixed matched source define

$$
S_j(p)=\sum_{\lambda>0}w_\lambda(p,p)\lambda^{-j}.
$$

Its pole-subtracted coefficients obey

$$
C_0=\frac{S_1(p)}{\mu^2},\quad
C_1=\frac{S_2(p)+\eta S_1(p)}{\mu^4},\quad
C_2=\frac{S_3(p)+2\eta S_2(p)+\eta^2S_1(p)}{\mu^6}.
$$

The elimination identity survives in source-dependent form:

$$
C_0C_2-C_1^2=\mathcal K(p)C_0^4,
\qquad
\mathcal K(p)=\frac{S_1(p)S_3(p)-S_2(p)^2}{S_1(p)^4}.
$$

For a vertex source, $\mathcal K=1.1670731612717976\times10^{-6}$ [2]. For the defect preparation $a=10$, it is approximately $2.0962441612\times10^{-6}$. The same gauge action has both values because the source differs. For the simple profile $p_\epsilon$, $\mathcal K(p_\epsilon)=\mathcal K(e_i)/\epsilon^4$ when $\epsilon>0$. At a uniform profile $C_0=0$ and this normalized statistic is undefined, not a finite prediction.

A source hypothesis therefore belongs in the model statement before a three-coefficient test is performed.

# Finite spatial extent and low-momentum confounding

## The full response must be convolved

Suppose the spatial charge density of each source factorizes from its internal profile and is normalized, nonnegative and spherical. Let $F_1(q),F_2(q)$ be its spatial Fourier form factors. Their product has the expansion

$$
F(q)=F_1(q)F_2(q)=1-Aq^2+Bq^4-Dq^6+O(q^8).
$$

For one extended target and a point probe,

$$
A=\frac{\langle r^2\rangle}{6},\quad
B=\frac{\langle r^4\rangle}{120},\quad
D=\frac{\langle r^6\rangle}{5040}.
$$

For two extended sources the product introduces the corresponding cross terms. For example,

$$
A=\frac{\langle r_1^2\rangle+\langle r_2^2\rangle}{6},\quad
B=\frac{\langle r_1^4\rangle+\langle r_2^4\rangle}{120}
+\frac{\langle r_1^2\rangle\langle r_2^2\rangle}{36}.
$$

These are static spatial-density form factors. Identifying them with relativistic nucleon form factors requires the current and kinematic conventions used in the measurement [5].

Write the screened point-source response as $\mathcal A(q)=C_0-C_1q^2+C_2q^4+O(q^6)$. The *complete* normalized exchange is

$$
\mathcal B(q)=F(q)\left[\frac1{q^2}+\mathcal A(q)\right].
$$

Subtracting only a point Coulomb pole gives

$$
\mathcal B(q)-\frac1{q^2}=D_0-D_1q^2+D_2q^4+O(q^6),
$$

where

$$
\boxed{
\begin{aligned}
D_0&=C_0-A,\\
D_1&=C_1+AC_0-B,\\
D_2&=C_2+AC_1+BC_0-D.
\end{aligned}}
$$

The sixth spatial moment enters the nominal third interaction coefficient because it multiplies the massless $1/q^2$ pole. A charge-radius measurement alone supplies only the first of the required source moments.

## An exact local non-identifiability result

**Theorem 3 — Source-moment confounding.** At fixed point-source coefficients, the map from the source moments $(A,B,D)$ to the measured triple $(D_0,D_1,D_2)$ has nonsingular Jacobian

$$
\frac{\partial(D_0,D_1,D_2)}{\partial(A,B,D)}=
\begin{pmatrix}
-1&0&0\\ C_0&-1&0\\ C_1&C_0&-1
\end{pmatrix},\qquad \det=-1.
$$

Consequently, wherever the physical source-moment domain has an interior, sufficiently small changes of the interaction coefficients can be absorbed by admissible source-moment changes while these three measured coefficients remain fixed.

*Proof.* The displayed coefficient transformation gives the Jacobian. Its inverse can be applied successively: choose $A=C_0-D_0$, then $B=C_1+AC_0-D_1$, then $D=C_2+AC_1+BC_0-D_2$. An interior point permits sufficiently small changes of all three moments. A positive four-shell source supplies an explicit finite-dimensional interior example. $\square$

The converse correction is equally explicit when independent source information is available:

$$
C_0=D_0+A,\quad
C_1=D_1-AC_0+B,\quad
C_2=D_2-AC_1-BC_0+D.
$$

These corrected coefficients, with propagated covariance, are the quantities to which the point-source identity applies.

### A positive-density counterexample

Consider a point probe and a target supported on four concentric thin shells of radii $2,4,6,8$ in a fixed length unit. At $\mu=1$, $\eta=1/20$, give those shells weights $(0.2,0.3,0.3,0.2)$. Keep the same internal vertex profile and change $\mu$ to $1.001$. The new positive shell weights

$$
(0.25900321,\;0.17728368,\;0.38579512,\;0.17791798)
$$

preserve $D_0,D_1,D_2$ exactly when their stored rational values are used. The code solves the moment equations in exact rational arithmetic and verifies positivity and total charge. The two targets and range scales differ, but the first three point-pole-subtracted coefficients are identical. Higher momentum data can distinguish them; the theorem is not a claim that their full responses coincide.

A less dramatic source-size example shows why a tiny spectral invariant can be sensitive to modest corrections. For a point probe and a uniform target ball of radius $b$,

$$
A=b^2/10,\quad B=b^4/280,\quad D=b^6/15120.
$$

At $\mu=1$, $\eta=1/20$ with a vertex profile, treating a target of radius $b=0.05$ as pointlike changes the inferred normalized $\mathcal K$ to approximately $0.20463$ of its correct value. At $b=0.1$ the naive statistic becomes negative. This is a model calculation illustrating source bias, not a bound on any measured charge radius.

![The uncorrected three-coefficient statistic for a finite spherical target. The curve uses the complete source form factor, including its effect on the Coulomb pole. Deconvolution with independently known source moments restores the constant.](figures/form_factor_bias.pdf){width=91%}

# Range relations that survive unknown source size

## Exterior Yukawa fields of spherical sources

There is an alternative to relying on source-sensitive low-order amplitudes. Suppose both spatial densities have compact support with radii $b_1,b_2$, and their centres obey $R>b_1+b_2$. For one normalized spherical source, the exterior Yukawa convolution is

$$
\int d^3r\,\rho(r)\frac{e^{-\kappa|\mathbf R-\mathbf r|}}
{|\mathbf R-\mathbf r|}
=\frac{e^{-\kappa R}}R H_\rho(\kappa),
$$

with

$$
\boxed{H_\rho(\kappa)=\int d^3r\,\rho(r)
\frac{\sinh(\kappa r)}{\kappa r}.}
$$

For $R>r$, the angular average follows by changing variables from the polar cosine to $s=|\mathbf R-\mathbf r|$:

$$
\frac12\int_{-1}^{1}\frac{e^{-\kappa\sqrt{R^2+r^2-2Rru}}}
{\sqrt{R^2+r^2-2Rru}}du
=\frac{e^{-\kappa R}}R\frac{\sinh(\kappa r)}{\kappa r}.
$$

A second spherical average gives the product $H_{\rho_1}(\kappa)H_{\rho_2}(\kappa)$. For a uniform ball,

$$
H_b(\kappa)=\frac{3[\kappa b\cosh(\kappa b)-\sinh(\kappa b)]}
{(\kappa b)^3},\qquad H_b(0)=1.
$$

Thus, outside both sources,

$$
V(R)=\frac{Q_1Q_2\alpha\hbar c}{R}
\left[1+\sum_{\lambda>0}\mathcal B_\lambda e^{-\kappa_\lambda R}\right],
$$

where

$$
\mathcal B_\lambda=\frac{w_\lambda(p,s)}{1+\eta\lambda}
H_{\rho_1}(\kappa_\lambda)H_{\rho_2}(\kappa_\lambda).
$$

The unknown spatial profiles change the amplitudes, but not the inverse ranges. For nonnegative spatial densities $H_\rho(\kappa)>0$, so source size alone cannot cancel a visible positive-residue mode. The statement is exact for separated spherical sources with fixed profiles. Overlap, deformation during the scan, multipoles, and channel-dependent evolving form factors require their own response model.

## Two parameter-independent spectral ratios

**Theorem 4 — Exterior range consistency.** If the modes in the fixed kinetic family are visible and assigned to their graph levels, their squared interaction ranges lie on the affine line

$$
\boxed{\frac1{\kappa_\lambda^2}=\frac\eta{\mu^2}
+\frac1{\mu^2}\frac1\lambda.}
$$

Consequently,

$$
\boxed{
\frac{\kappa_{28}^{-2}-\kappa_{48}^{-2}}
{\kappa_{48}^{-2}-\kappa_{58}^{-2}}=\frac{29}{7},
\qquad
\frac{\kappa_{48}^{-2}-\kappa_{58}^{-2}}
{\kappa_{58}^{-2}-\kappa_{60}^{-2}}=\frac{25}{4}.
}
$$

*Proof.* Invert $\kappa_\lambda^2=\mu^2\lambda/(1+\eta\lambda)$. Consecutive differences cancel $\eta$; their ratios cancel $\mu^{-2}$. Inserting $28,48,58,60$ gives the stated rational values. Finite spherical source factors multiply only the exterior amplitudes and therefore do not affect the result. $\square$

Two distinct assigned poles determine the parameters:

$$
\mu^2=\frac{\lambda_i^{-1}-\lambda_j^{-1}}
{\kappa_i^{-2}-\kappa_j^{-2}},\qquad
\eta=\frac{\mu^2}{\kappa_i^2}-\frac1{\lambda_i}.
$$

The domain requires $\eta\ge0$. Any stability restrictions appropriate to the selected source Hamiltonian are additional checks, not data used to determine the range ratios. With all four modes visible, their order is unambiguous because $\lambda/(1+\eta\lambda)$ strictly increases with $\lambda$. If a mode is absent, missing-level assignments must be considered rather than pretending the surviving three are consecutive.

A positive broader kinetic form $Z=I+\eta L+\zeta L^2$ instead gives

$$
\kappa_\lambda^{-2}=(\eta+\lambda^{-1}+\zeta\lambda)/\mu^2.
$$

The extra term generally violates both ratios. The relations therefore test the specified affine kinetic law rather than positivity or symmetry alone. A different graph with the same relevant pole structure remains an observational alternative.

![The squared interaction ranges form an affine line in inverse graph level. Different kinetic coefficients change its intercept, while the two difference ratios are unchanged. Internal source residues and compact spherical spatial profiles do not enter this plot.](figures/range_invariants.pdf){width=91%}

## Algebraic range reconstruction

After the common term is removed, define

$$
Y(R)=\frac{R V(R)}{Q_1Q_2\alpha\hbar c}-1
=\sum_{j=1}^4\mathcal B_j e^{-\kappa_jR}.
$$

At equally spaced separations $R_n=R_0+nh$, write $Y_n=\sum_j a_j z_j^n$ with $z_j=e^{-\kappa_jh}$. For nonzero residues and distinct rates, eight exact samples determine four rates generically. Form the four-by-four matrices

$$
(H_0)_{rs}=Y_{r+s},\qquad
(H_1)_{rs}=Y_{r+s+1},\qquad r,s=0,1,2,3.
$$

They factor through the same Vandermonde matrix. Their generalized eigenvalues are the four $z_j$, giving $\kappa_j=-\log z_j/h$. This is the elementary exponential-sum matrix-pencil construction; its factorization is included to make the exact-identifiability statement explicit.

The benchmark $\mu=1$, $\eta=1/20$, point sources on one vertex, $R_0=h=0.2$ gives

$$
(\kappa_{28},\kappa_{48},\kappa_{58},\kappa_{60})
=(3.41565026,3.75734575,3.85639662,3.87298335).
$$

At 100-decimal-digit working precision, the noiseless reconstruction agrees to better than $10^{-80}$ relative error. However, $H_0$ has condition number approximately $5.61\times10^{13}$. Its normalized eigenvalues are

$$
1,\quad1.65417\times10^{-4},\quad1.63919\times10^{-8},\quad1.78336\times10^{-14}.
$$

The last two rates differ by only about $0.43\%$. Exact identifiability is therefore not a statement of feasible experimental precision.

![Normalized singular values of the noiseless exponential-sum matrix at the stated benchmark. Their large spread explains why exact multi-range recovery is sensitive to perturbations. The numbers are not instrumental noise measurements.](figures/exponential_conditioning.pdf){width=91%}

# A specified phase observable and its likelihood

## Measurement equation

Consider a quasistatic matter-wave interferometer in which a charged probe samples separations $R_i$ and $R_{\rm ref}$ for the same calibrated dwell time $T$. The sources remain spherical and nonoverlapping, their internal preparation is fixed, and recoil, radiation, path marking and switching transients are negligible at the stated accuracy. The closed-path potential contribution is

$$
\phi_i=-Q_1Q_2\alpha cT\left[
\frac1{R_i}-\frac1{R_{\rm ref}}
+\sum_\lambda\mathcal B_\lambda
\left(\frac{e^{-\kappa_\lambda R_i}}{R_i}
-\frac{e^{-\kappa_\lambda R_{\rm ref}}}{R_{\rm ref}}\right)
\right]+b_i.
$$

The nuisance term $b_i$ represents separately specified apparatus phases. A complete experiment must propagate the uncertainties of the common Coulomb coefficient, separation calibration, dwell time and reference measurement. These must not be absorbed into four freely changing source amplitudes at every separation.

For readout phase settings $\beta_l$, fringe visibility $v_i$ and $N_{il}$ trials, a count model is

$$
n_{il}\sim\operatorname{Binomial}\!\left(N_{il},
\frac{1+v_i\cos(\phi_i+\beta_l)}2\right).
$$

At least two calibrated quadratures and a continuous scan are needed to resolve the phase branch. In a high-count, locally unwrapped regime, a phase-vector likelihood can be written

$$
-2\log\mathcal L=(\widehat\phi-\phi)^T\Sigma^{-1}
(\widehat\phi-\phi)+\chi^2_{\rm independent\ calibration}.
$$

The covariance $\Sigma$ includes correlations introduced by a shared reference. The named observable is a differential matter-wave phase, not a claim that an existing laboratory has prepared the required internal sources. Likelihoods with calibration and nuisance parameters follow standard statistical methods [7].

## Local identifiability after nuisance profiling

Let $D$ be the phase Jacobian with respect to $\vartheta=(\log\mu,\log\eta)$ at an interior point $\eta>0$, and let $Z_{\rm n}$ contain nuisance derivatives. With $W=\Sigma^{-1}$ and no independent nuisance prior, the profiled local information is

$$
\boxed{
I_{\rm eff}=D^TWD-D^TWZ_{\rm n}
(Z_{\rm n}^TWZ_{\rm n})^{-1}Z_{\rm n}^TWD.
}
$$

A pseudoinverse is used for redundant nuisance columns. With independent Gaussian calibration information $P$, replace the middle inverse by $(Z_{\rm n}^TWZ_{\rm n}+P)^{-1}$. The formula follows by minimizing the joint quadratic log likelihood over nuisance displacements. It measures what remains after those adjustments, rather than the sensitivity of a plot with all nuisance parameters fixed.

We evaluate one dimensionless design to expose the conditioning. The benchmark uses $\mu=1$, $\eta=1/20$, two identical defect-selected internal sources at $a=10$, two uniform spatial balls of radius $0.05$, 80 equally spaced separations from $0.2$ to $3$, and reference separation $4$. A fixed exposure is chosen so the largest screened phase is one radian at that benchmark. Writing all distances in a fixed unit $\ell_0$, the exposure is $\tau=\alpha cT/\ell_0=0.0087675376367569$ for unit charge magnitudes. It is not renormalized when derivatives are taken.

The four massive amplitudes may either be independently calibrated or fitted as nuisance parameters. At this strictly positive source profile all four residue directions are locally independent in the broader profile class: their gradients are $2NP_\lambda p$, which are mutually orthogonal and nonzero. Allowing them to vary therefore represents genuine nearby source freedom, not merely an unphysical negative-density perturbation. If the one-defect preparation is independently established, the narrower one-parameter source family should instead be fitted directly.

For independent equal phase errors $\sigma_\phi$, the table gives the per-setting error needed for the larger local standard deviation of $(\log\mu,\log\eta)$ to be $0.1$.

| Source information in the local range fit | Required $\sigma_\phi$ (rad) |
|:--|--:|
| Four exterior amplitudes independently fixed | $4.5194\times10^{-5}$ |
| Four exterior amplitudes fitted | $8.4914\times10^{-11}$ |
| Four amplitudes and one common phase offset fitted | $5.5774\times10^{-11}$ |

This is an illustrative local precision requirement, not a measured sensitivity, an exclusion, or a nonlinear confidence interval. The amplitudes-fixed row holds effective exterior amplitudes fixed by independent calibration; it is not the derivative obtained by imposing a theoretical vertex profile. The count of 80 settings and the phase normalization matter. Correlated errors, imperfect visibility and further nuisance parameters generally worsen the result. Increasing exposure can improve counting precision only within the weak-backreaction and coherence regime.

The small profiled singular values were evaluated at 80 and 100 decimal digits, avoiding cancellation in the Schur complement. A separate double-precision projection/SVD calculation agrees at the quoted precision. The result is a clear design decision: at this benchmark, an uncalibrated four-amplitude range scan is a poor route to precise spectral reconstruction.

![Per-setting phase errors required for 10 percent local precision on both logarithmic range parameters in the stated one-radian benchmark. Independent amplitude calibration changes the result by roughly six orders of magnitude. The comparison holds the sampling design and exposure fixed.](figures/phase_information.pdf){width=91%}

# Model tests and physical interpretation

## Two complementary tests

The low-momentum coefficient relation and the inverse-range relations test different aspects of the model. The coefficient relation uses residues as well as pole positions; it is powerful when the internal profile and spatial moments are independently constrained. The range relations avoid those amplitudes for fixed, separated spherical sources, but require resolvable modes and can be badly conditioned.

A valid comparison must therefore choose its source hypothesis first. The homogeneous hopping ground state predicts no diagonal massive exchange in the leading elastic channel. A defect-selected stationary source predicts definite residues once $\Delta/t_{\rm s}$ is supplied. An ensemble of root labels additionally requires the pair statistics and the detector averaging rule. These are distinct preparations of a fixed interaction, not alternative names for one source.

For an elastic experiment, the measured source gaps must justify remaining in the same internal state. If transitions are accessible, the final-state-resolved or inclusive likelihood must include the matrix elements of Theorem 1. The internal polarizability then contributes before any claim that the massive sector is absent to all orders. A source-size calibration must use a measurement sensitive to the relevant moments or the exterior geometry; a radius inferred from the same contact-like atomic shift is not independent information [5,6].

## Controls and withheld observations

For a coefficient test, fit or calibrate the internal profile, spatial moments and the first two corrected interaction coefficients using a declared calibration subset. Test the third coefficient, with its propagated covariance, on observations not used to choose those inputs. Include broader kinetic laws and ordinary source/background alternatives with the same data handling.

For a range test, fit the full phase or force curve rather than differentiate noisy data into four exponentials. Compare the two-parameter pole pattern with a broader positive four-rate model. A suitable withholding rule is to estimate on one specified separation subset and predict the remainder. A shared source profile must stay shared across force, phase and spectral datasets. The `measurement_protocol.json` file records the observable, fitted parameters, calibrations, null models and acceptance conditions for the illustrative design; it is a protocol template, not an externally preregistered experiment.

## Effective-theory accuracy

The range identities are exact for $\mu^2L$ and $I+\eta L$ at the stated tree-level matching scale. They are not all-order nonrenormalization theorems. Multi-Abelian theories admit kinetic mixing [8]; the added matter fields also generate permitted threshold corrections. A test at a specified precision requires computing or independently bounding the corrections to pole positions and current form factors at that precision.

The dimensionless source parameters $m/\mu$, $t_{\rm s}/\mu$ and $\Delta/t_{\rm s}$ are not derived by choosing the graph. The homogeneous selection theorem and the pinning solution state what these source actions imply. They do not fix their correspondence to electrons, nuclei or a particular material. Quantizing the matter and link interactions introduces a matching problem beyond the quadratic field response used here. Likewise, a positive free spectrum and the effective-Hamiltonian stability domains of [2] do not settle the interacting quantum vacuum.

The extremely small phase-error requirement for the unconstrained benchmark is therefore not a recommended claim of experimental reach. It identifies where independent source information or a different observable is needed before a meaningful numerical constraint can be reported.

# Conclusions

The source problem can be treated dynamically without changing the gauge interaction at each observable. Homogeneous link-covariant hopping selects a unique lightest internal state whose elastic coupling to all massive vector modes vanishes. The same state has calculable inelastic strengths and virtual polarizability. A single local defect supplies an exact stationary interpolation to a localized source, with all four screened residues determined by one preparation parameter.

Finite spatial extent changes the interpretation of low-momentum response coefficients. Because the complete source form factor multiplies a Coulomb pole, recovering the third screened coefficient requires source moments through order six. The nuisance map is locally invertible, and positive spherical sources can reproduce the same first three measured coefficients for different interaction scales. This is a concrete reason to calibrate the source rather than infer a new force from an uncorrected contact statistic.

A more source-independent test survives in the exterior ranges. Unknown compact spherical densities change amplitudes but not exponential rates. The fixed graph and affine kinetic law require the two squared-range difference ratios $29/7$ and $25/4$. A specified phase likelihood makes their statistical difficulty explicit: the illustrative four-mode benchmark is highly ill-conditioned without independent residue calibration. The result is a physical source model, an exact separation of source and propagation signatures, and a quantitative basis for choosing an observable capable of testing the interaction.

# Appendix A: exact and numerical verification {.unnumbered}

The accompanying package is standalone. It generates the 240 doubled-coordinate roots, reconstructs the graph and rational projectors, verifies the minimal-polynomial identity, and evaluates source profiles, gauge-covariant hopping, elastic and inelastic charges, polarizability, pinning, finite-size convolutions and inverse-range relations.

The positive four-shell counterexample is solved in rational arithmetic. Its full fractions are stored with the source radii and both interaction scales. The pinning benchmark has rational residues computed from the five root-relation cells. Source-state energy shifts and spatial convolutions are numerical model checks; their floating-point residuals are not presented as exact interval enclosures.

The inference calculation is repeated at 80 and 100 decimal digits. No experimental observations are included. The near-singular exponential-sum reconstruction is a high-precision numerical check, not a certification of a noisy inverse problem. Exact identities are established by the displayed algebra and rational/integer checks.

The executable suite completes 100 named verification groups. Its fixed random seed is 20260920; random examples supplement, rather than replace, the finite exact identities. Dependencies are Python 3.10 or later, NumPy, SciPy, SymPy, mpmath and Matplotlib. Reproduction requires no network access:

```text
python src/verify.py --out . --precision 80
python src/figures.py --out .
```

The package includes source data, model specifications, the measurement protocol, a dependency ledger, the paper in Markdown and LaTeX, and six numerical figures. AI-assisted symbolic, computational and editorial tools were used in preparation. Standard graph-gauge, form-factor and likelihood methods are attributed below; the definitions, proofs, inputs and verification code make the stated model results independently inspectable.

# References {.unnumbered}

\begingroup
\footnotesize
\setlength{\parskip}{0.25em}

[1] J. Shields, *Collective Fields and Source Response on the $E_8$ Root Graph*. Companion research article (2026).

[2] J. Shields, *Stability and Low-Energy Signatures of an $E_8$-Indexed Abelian Gauge Theory*. Companion research article (2026).

[3] N. Kan and K. Shiraishi, “Divergences in QED on a Graph,” *Journal of Mathematical Physics* **46**, 112301 (2005). arXiv:hep-th/0409268. DOI:10.1063/1.2109687. Graph-incidence gauge masses, link-covariant matter and extra cycle modes.

[4] N. Arkani-Hamed, A. G. Cohen and H. Georgi, “(De)Constructing Dimensions,” *Physical Review Letters* **86**, 4757–4761 (2001). arXiv:hep-th/0104005. DOI:10.1103/PhysRevLett.86.4757. Coupled gauge-theory sites and link fields.

[5] R. J. Hill and G. Paz, “Model independent extraction of the proton charge radius from electron scattering,” *Physical Review D* **82**, 113005 (2010). arXiv:1008.4619. DOI:10.1103/PhysRevD.82.113005. Form-factor shape, correlated calibration and extraction of low-momentum information.

[6] J. Jaeckel and S. Roy, “Spectroscopy as a test of Coulomb's law: A probe of the hidden sector,” *Physical Review D* **82**, 125020 (2010). arXiv:1008.3536. DOI:10.1103/PhysRevD.82.125020. Atomic tests of screened interactions and calibration dependence.

[7] G. Cowan, K. Cranmer, E. Gross and O. Vitells, “Asymptotic formulae for likelihood-based tests of new physics,” *European Physical Journal C* **71**, 1554 (2011). arXiv:1007.1727. DOI:10.1140/epjc/s10052-011-1554-0. Profile likelihood and nuisance-parameter inference.

[8] K. R. Dienes, C. Kolda and J. March-Russell, “Kinetic Mixing and the Supersymmetric Gauge Hierarchy,” *Nuclear Physics B* **492**, 104–118 (1997). arXiv:hep-ph/9610479. DOI:10.1016/S0550-3213(97)00173-9. Allowed mixing in multi-Abelian theories.

\endgroup
