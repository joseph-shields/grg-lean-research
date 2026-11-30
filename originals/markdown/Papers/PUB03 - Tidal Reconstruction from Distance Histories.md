---
title: "Tidal Reconstruction from Distance Histories"
paper_id: PUB03
author: Joseph Shields
version: "0.1"
date: 2026-10-11
content_type: scientific-manuscript
status: author-review
tags: [continuance, scientific-paper, pub03]
---

# Tidal Reconstruction from Distance Histories

*A Conserved Relative-Motion Record Completes the Inverse*

## Abstract
The changing distances within a freely falling probe cloud do not, by themselves, determine its tidal field. We give an explicit inverse for the nonsingular Jacobi model. A twice continuously differentiable positive-definite Gram history, together with one constant skew-symmetric relative-motion matrix, determines the connecting-vector motion and its symmetric tidal operator up to fixed orthogonal axes. Conversely, every compatible motion is obtained in this way. The remaining motion ambiguity therefore has $d(d-1)/2$ real parameters in $d$ dimensions. A symmetric matrix pencil recovers the tidal eigenvalues without integrating the axes, and its trace has a sharp distance-only lower bound. We construct equal-distance histories with different tides and a local Lorentzian realization of each. Deterministic error bounds cover simultaneous errors in the Gram matrix, its first two derivatives and the retained motion record. Explicit controls distinguish constant ruler freedom from scale drift, physical motion from rotating-frame artifacts, and a caustic from a curvature singularity. Finite samples alone do not supply the required differentiable history. The result is a self-contained inverse-data construction using classical Jacobi and Wronskian identities, not a reconstruction of all spacetime curvature or a new gravitational field equation.

## What an expanding shape can hide

A cloud of freely falling markers can expand at the same rate, retain the same shape and exhibit the same labelled distances as another cloud, yet experience different relative gravitational accelerations. Distances discard an overall orientation at each instant. Whether that discarded orientation is stationary or evolving matters when the second derivative of the connecting vectors is interpreted as a tide.

The relevant missing record is not an arbitrary additional function. Symmetry of the tidal operator conserves the antisymmetric part of position--velocity pairing. Once this finite record is specified at one time, the distance history determines how the axes must be carried. In three spatial dimensions it consists of three numbers. The distance history itself remains a function of time; the statement is not that three numbers encode an arbitrary gravitational field.

The distinction leads to an inverse question: given a differentiable history of all relative distances in an infinitesimal, labelled probe arrangement, what additional initial information recovers its motion and the tide producing it? We answer this question over the full class of continuous symmetric tidal operators, rather than first selecting a known metric and integrating its geodesics.

### Relation to the existing machinery

Jacobi tensors, their Riccati equation and conserved Wronskians are classical [[#^ref-eschenburg1980|Eschenburg (1980), Section 2]]. Cariglia and collaborators use conserved Wronskians to obtain first-order equations for Jacobi fields in a prescribed geodesic problem [[#^ref-cariglia2018|Cariglia et al. (2018), Section IV]]. Gravitational-compass constructions recover curvature from controlled test-body accelerations and velocities [[#^ref-puetzfeld2016|Puetzfeld (2016), Section IV]]. These supply the mathematical and physical setting, not the unknown answer to the present inverse problem.

Here the supplied data are the Gram history and an initial skew record; the tidal operator is an output. The main contribution is the resulting complete parameterization, direct spectral inverse and associated limits in one explicitly stated data model. The trace identity is a shape-variable expression of the rotation term in Raychaudhuri's relation, not a new focusing law [[#^ref-raychaudhuri1955|Raychaudhuri (1955)]]; [[#^ref-eschenburg1980|Eschenburg (1980)]]. The core construction was developed in an unpublished research note [[#^ref-shields2026|Shields (2026), Sections 2--7]]; this manuscript supplies a standalone proof sequence, a simultaneous-data error bound and explicit finite-sampling controls. No first-priority claim for the constituent identities is made.

## The physical data and their mathematical type
Fix a geodesic reference observer and a parallel-propagated orthonormal frame in its rest space. Let $t$ be the observer's proper time. In the infinitesimal geodesic-deviation model, $d$ independent connecting vectors form the columns of a real matrix $X(t)$. The Jacobi equation is 

$$
\ddot X=-\mathcal{T} X,\qquad \mathcal{T}^T=\mathcal{T}.\tag{1}
$$
^eq-jacobi

 Dots denote derivatives with respect to that single clock. This is the usual geodesic-deviation equation restricted to the observer's spatial normal bundle [[#^ref-cariglia2018|Cariglia et al. (2018), Eq. (3.4)]]. In four-dimensional spacetime, $d=3$. If $t$ is measured in seconds, $\mathcal{T}$ has units $\mathrm{s}^{-2}$; under the curvature convention used here, 

$$
\mathcal{T}^i{}_j=c^2R^{\hat i}{}_{\hat0\hat j\hat0}.\tag{2}
$$
^eq-physicalunits

 This electric tidal operator is not the full four-dimensional Riemann tensor.

The distance record is 

$$
G(t)=X(t)^TX(t).\tag{3}
$$
^eq-gram

 For tangent-space separations $d_{ij}$, with marker $0$ denoting the reference observer, polarization gives 

$$
G_{ij}=\tfrac12\bigl(d_{0i}^2+d_{0j}^2-d_{ij}^2\bigr).\tag{4}
$$
^eq-polarization

 The probe labels are fixed: permuting them at an unknown time changes the data model. For $d=3$, three reference-to-probe and three probe-to-probe distances specify the six entries of $G$ at an instant.

Equation [[#^eq-polarization|Eq. (4)]] is exact for the linearized tangent-space model. Raw finite radar ranges in a curved spacetime do not automatically satisfy it without synchronization, propagation and finite-separation corrections. Generalized deviation methods address precisely such additional structure [[#^ref-puetzfeld2016|Puetzfeld (2016), Sections II--IV]]. The results below assume that the declared $G(t)$ and its derivatives are available; they do not replace that measurement conversion.

### Admitted class

Let $I$ be an interval, $t_0\in I$, and 

$$
G\in C^2(I,\mathrm{Sym}_{++}(d)),\qquad d\geq1.
$$

 Thus $G$ is positive definite throughout the interval. We seek $C^2$ invertible motions satisfying [[#^eq-gram|Eq. (3)]] and [[#^eq-jacobi|Eq. (1)]], with continuous symmetric $\mathcal{T}$. A fixed orthogonal left action, $X\mapsto OX$ with $O^TO=I_d$, is a change of spatial axes. A time-dependent action is not such a fixed gauge.

For readability, write $H=\dot G$ and $K=\ddot G$ in formulas involving all three data matrices. Their units are respectively length squared, length squared per time and length squared per time squared. Neither $H$ nor $K$ denotes a cosmological parameter in this paper.

## The complete shape-and-motion inverse
Define the material relative-motion record 

$$
W=X^T\dot X-\dot X^TX,\qquad W^T=-W.\tag{5}
$$
^eq-wronskian

 It has units of length squared per time. It is a pairing of labelled connecting vectors and their velocities, not a constant angular velocity, intrinsic particle spin or a new spatial dimension.

#### Lemma 3.1 --- Conserved relative-motion pairing
Every motion satisfying [[#^eq-jacobi|Eq. (1)]] has constant $W$.

**Proof.** The velocity-square terms cancel upon differentiation, leaving 

$$
\dot W=X^T\ddot X-\ddot X^TX
       =-X^T\mathcal{T} X+X^T\mathcal{T}^TX=0.\tag{6}
$$
^eq-Wdot


This is the classical self-Wronskian identity. Our $W$ is the negative of $W(J,J)$ in the convention of Eschenburg and O'Sullivan [[#^ref-eschenburg1980|Eschenburg (1980), Eq. (2.6)]]; the sign is fixed by [[#^eq-wronskian|Eq. (5)]] throughout.

#### Theorem 3.2 --- Complete inverse from shape and a constant skew record
Let $G\in C^2(I,\mathrm{Sym}_{++}(d))$ and let $W$ be any constant real skew-symmetric $d\times d$ matrix. Choose $X_0$ with $X_0^TX_0=G(t_0)$. Define 

$$
A=\tfrac12G^{-1}(H+W).\tag{7}
$$
^eq-A

 The first-order initial-value problem 

$$
\dot X=XA,\qquad X(t_0)=X_0\tag{8}
$$
^eq-lift

 has a unique solution on $I$. It stays invertible, satisfies $X^TX=G$, has the prescribed record [[#^eq-wronskian|Eq. (5)]], and defines a continuous symmetric operator 

$$
\mathcal{T}=-\ddot X X^{-1}.\tag{9}
$$
^eq-inverseT

 Conversely, every invertible motion satisfying [[#^eq-jacobi|Eq. (1)]] and [[#^eq-gram|Eq. (3)]] is obtained this way. For fixed $G$ and $W$, any two choices of $X_0$ differ through the entire interval by one constant orthogonal left factor.

**Proof.** The organizing observation is that $H$ and $W$ are respectively the sum and difference of the same two position--velocity products. If a compatible $X$ exists, then 

$$
X^T\dot X=\tfrac12(H+W),\tag{10}
$$
^eq-XV

 and multiplication by $X^{-T}=XG^{-1}$ forces [[#^eq-lift|Eq. (8)]]. It remains to prove that this forced equation actually gives a compatible motion.

The coefficient $A$ is $C^1$. Standard linear-ODE existence on compact subintervals, followed by continuation across $I$, gives a unique $C^2$ solution. Let $D=X^TX$. Then 

$$
\dot D=A^TD+DA.
$$

 The prescribed $G$ satisfies that same linear equation because 

$$
GA=\tfrac12(H+W),\qquad A^TG=\tfrac12(H-W).
$$

 The initial values agree, hence uniqueness gives $D=G$. Positive definiteness of $G$ now proves that $X$ is invertible everywhere. Moreover $X^T\dot X-\dot X^TX=GA-A^TG=W$.

Constancy of $W$ implies $X^T\ddot X=\ddot X^TX$. Therefore $X^T\mathcal{T} X=-X^T\ddot X$ is symmetric, and congruence by the invertible $X$ shows that $\mathcal{T}$ itself is symmetric. Conversely, Lemma [[#lemma-3.1-conserved-relative-motion-pairing|Lemma 3.1 — Conserved relative-motion pairing]] and [[#^eq-XV|Eq. (10)]] show that any compatible motion solves this very initial-value problem.

Finally, if $Y_0^TY_0=X_0^TX_0$, then $O=Y_0X_0^{-1}$ is orthogonal. Both $Y$ and $OX$ solve [[#^eq-lift|Eq. (8)]] with the same initial value, so $Y=OX$ on $I$.

#### Corollary 3.3 --- Exact remaining motion ambiguity
For fixed $G$, compatible motions modulo constant orthogonal axes are in bijection with the vector space of constant skew-symmetric matrices. The ambiguity therefore has dimension $d(d-1)/2$.

**Proof.** Every such $W$ is realized by Theorem [[#theorem-3.2-complete-inverse-from-shape-and-a-constant-skew-record|Theorem 3.2 — Complete inverse from shape and a constant skew record]]. The pairing [[#^eq-wronskian|Eq. (5)]] is invariant under constant orthogonal left multiplication, and the theorem gives uniqueness for each value of that pairing.

In particular, three initial real values complete a three-dimensional motion record. This is not a universal lower bound on instruments or measurements. Additional restrictions on the source, preparation or target observable may reduce the data needed. Distinct $W$ can also produce the same tidal eigenvalues; the bijection is with motions modulo fixed axes, not with spectra.

The complete history in this theorem is input, not a future prediction. A record supplied only on $[t_0,t_1]$ reconstructs the tide there. Predicting a later tide requires a source evolution law or additional data beyond $t_1$.

## Tidal eigenvalues directly from the readings
Integrating [[#^eq-lift|Eq. (8)]] is needed to compare tensors in a single transported frame. It is unnecessary when only the instantaneous tidal eigenvalues or trace are wanted.

#### Proposition 4.1 --- Material tidal form
For the data in Theorem [[#theorem-3.2-complete-inverse-from-shape-and-a-constant-skew-record|Theorem 3.2 — Complete inverse from shape and a constant skew record]], define 

$$
\mathcal{B}_W=\tfrac14(H-W)G^{-1}(H+W)-\tfrac12K.\tag{11}
$$
^eq-B

 Then $\mathcal{B}_W=X^T\mathcal{T} X$. Consequently the generalized eigenvalues of the symmetric pencil $(\mathcal{B}_W,G)$ are precisely the eigenvalues of $\mathcal{T}$.

**Proof.** Equation [[#^eq-XV|Eq. (10)]] gives 

$$
\dot X^T\dot X=\tfrac14(H-W)G^{-1}(H+W).
$$

 Differentiating [[#^eq-gram|Eq. (3)]] twice and substituting [[#^eq-jacobi|Eq. (1)]] yields 

$$
K=2\dot X^T\dot X-2X^T\mathcal{T} X.
$$

 This proves the material form. Also 

$$
\mathcal{B}_W-\lambda G=X^T(\mathcal{T}-\lambdaI_d)X,
$$

 so the two characteristic equations have identical roots, including multiplicity.

The symmetric matrix $C_W=G^{-1/2}\mathcal{B}_WG^{-1/2}$ is orthogonally similar to $\mathcal{T}$: the orthogonal factor is $XG^{-1/2}$. This gives a convenient numerical representation. Implementations can instead solve the symmetric generalized eigenproblem without explicitly forming an inverse square root.

#### Proposition 4.2 --- Constant basis and scale covariance
A constant invertible material relabelling $X\mapsto XS$ transforms $G,H,K,W,\mathcal{B}_W$ by $M\mapsto S^TMS$ and leaves the tidal eigenvalues unchanged. A common constant ruler factor $\ell>0$ multiplies those five matrices by $\ell^2$ and likewise leaves the eigenvalues unchanged. Under a clock-unit change $\tau=bt$, $b>0$, the tidal eigenvalues acquire the factor $b^{-2}$.

**Proof.** The material transformation follows by substitution and constancy of $S$. The characteristic pencil is transformed by congruence, so its roots are unchanged. A common length factor is the case $S=\ellI_d$. Clock reparameterization multiplies $H,W$ by $b^{-1}$ and $K$ by $b^{-2}$; [[#^eq-B|Eq. (11)]] gives the stated tidal factor.

A general $S$ is an algebraic change of connecting-vector basis, not necessarily a physically performed relabelling of the original probes. Its covariance is useful for checking that the recovered eigenvalues do not depend on the chosen spanning coordinates.

## The sharp distance-only trace bound
If the initial skew record has not been supplied, the same distance history admits a family of tidal interpretations. Its trace is nevertheless constrained.

#### Theorem 5.1 --- Sharp trace minimum
Let $\mathcal{B}_0$ denote [[#^eq-B|Eq. (11)]] with $W=0$. Every compatible motion satisfies 

$$
\operatorname{tr}\mathcal{T}-\operatorname{tr}(G^{-1}\mathcal{B}_0)
 =\tfrac14\left\lVert G^{-1/2}WG^{-1/2}\right\rVert_F^2\geq0.\tag{12}
$$
^eq-trace

 Equality holds exactly when $W=0$. Thus the same zero-skew motion attains the minimum at every point of the interval. For $d\geq2$, there is no finite pointwise upper bound over all constant $W$.

**Proof.** Expand [[#^eq-B|Eq. (11)]] and take the trace after multiplying by $G^{-1}$. The two terms linear in $W$ cancel by cyclicity. The remaining difference is 

$$
-\tfrac14\operatorname{tr}(G^{-1}WG^{-1}W).
$$

 The matrix $J=G^{-1/2}WG^{-1/2}$ is skew-symmetric, so $-\operatorname{tr}(J^2)=\left\lVert J\right\rVert_F^2$. Invertibility of $G^{-1/2}$ gives the equality condition. Theorem [[#theorem-3.2-complete-inverse-from-shape-and-a-constant-skew-record|Theorem 3.2 — Complete inverse from shape and a constant skew record]] realizes $W=0$ and every multiple of any fixed nonzero skew matrix. The latter scales the positive difference quadratically and proves the absence of an upper bound.

The minimization is over the admitted local Jacobi family. A specified Einstein--matter system, energy condition or preparation bound may restrict that family; those constraints are not being assumed here.

To relate [[#^eq-trace|Eq. (12)]] to congruence kinematics, put $L=\dot X X^{-1}$, $D=\operatorname{sym} L$ and $\Omega=\operatorname{skew} L$. Then 

$$
\dot L+L^2+\mathcal{T}=0,\qquad
 \operatorname{tr}\mathcal{T}=-\tfrac{d}{dt}\operatorname{tr} L-\operatorname{tr}(D^2)+\left\lVert \Omega\right\rVert_F^2.
$$

 The first identity is the classical Riccati equation [[#^ref-eschenburg1980|Eschenburg (1980), Eq. (2.2)]]. Shape data fix the first two terms, while $W=2X^T\Omega X$ supplies the rotation term. This is why the trace bound has a definite sign.

### The bound is not a matrix ordering

For $G(t)=\operatorname{diag}((1+t)^2,1)$ near $t=0$, the zero-skew lift is ballistic and has zero tide. At $t=0$, choose 

$$
W=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

 Equation [[#^eq-B|Eq. (11)]] instead gives 

$$
\mathcal{B}_W=\begin{pmatrix}1/4&-1/2\\-1/2&1/4\end{pmatrix},
 \qquad \operatorname{spec}(\mathcal{T})=\{-1/4,3/4\}.\tag{13}
$$
^eq-nonloewner

 Its trace has increased, but one tidal eigenvalue is negative. It is therefore incorrect to replace [[#^eq-trace|Eq. (12)]] by positive-semidefinite ordering or an assertion that every individual eigenvalue increases.

## Identical distance histories with different tides
The following three-dimensional family makes the physical ambiguity explicit. In chosen length and time units, let 

$$
s(t)=1+\alpha t>0,\qquad \theta(t)=\frac{\omega t}{1+\alpha t},
 \qquad X(t)=s(t)R_z(\theta(t)),\tag{14}
$$
^eq-spherical

 where $R_z$ is an ordinary rotation about a fixed axis. All values of $\omega$ give 

$$
G=s^2I_3,\qquad H=2\alpha sI_3,\qquad K=2\alpha^2I_3.\tag{15}
$$
^eq-sphericalG

 Thus every pairwise separation in the represented configuration grows by the same factor, independently of $\omega$.

#### Proposition 6.1 --- Equal shapes, distinct tidal focusing
The family [[#^eq-spherical|Eq. (14)]] solves [[#^eq-jacobi|Eq. (1)]] with 

$$
W=2\begin{pmatrix}0&-\omega&0\\\omega&0&0\\0&0&0\end{pmatrix},
 \qquad \mathcal{T}=\frac{\operatorname{diag}(\omega^2,\omega^2,0)}{s^4}.\tag{16}
$$
^eq-sphericalT


**Proof.** Since $\dot\theta=\omega/s^2$, the coefficient of the skew term in $\ddot X X^{-1}$ is $2\dot s\dot\theta/s+\ddot\theta=0$. The remaining rotation-square term is $-\operatorname{diag}(\omega^2,\omega^2,0)/s^4$, while $\ddot s=0$. Direct substitution in [[#^eq-wronskian|Eq. (5)]] gives the constant $W$.

At $\omega=0$ this is ballistic expansion with zero tide. Nonzero $\omega$ adds initial directed relative motion and the corresponding tidal focusing without changing $G$. The rotation slows: no unexplained constant-rate torque has been inserted. Reversing $\omega$ changes $W$ and the motion but leaves the tidal spectrum unchanged, as anticipated after Corollary [[#corollary-3.3-exact-remaining-motion-ambiguity|Corollary 3.3 — Exact remaining motion ambiguity]].

![[Figures/PUB03-same_shape_tides.png]]

*Figure caption:* All three calculations have the identical distance record $G(t)=(1+0.2t)^2I_3$ and initial orientation $X(0)=I_3$. Changing the initial skew relative motion, with $\omega=0,0.2,0.5$, changes the tidal trace to $2\omega^2/(1+0.2t)^4$. Time and tide are in the displayed model units. These are exact-formula Jacobi examples, not measurements.


### A genuine local Lorentzian realization

The example is not just the second derivative of a camera rotation. For any smooth symmetric $\mathcal{T}(t)$, set $c=1$ and define near $\boldsymbol x=0$ 

$$
ds^2=-\bigl(1+\boldsymbol x^T\mathcal{T}(t)\boldsymbol x\bigr)dt^2
       +d\boldsymbol x^Td\boldsymbol x.\tag{17}
$$
^eq-metric

 Restrict to a neighborhood where the coefficient in parentheses is positive. On every compact time interval such a neighborhood exists.

#### Proposition 6.2 --- Local realization of the reconstructed operator
The central line of [[#^eq-metric|Eq. (17)]] is a geodesic with proper time $t$, the spatial coordinate frame is parallel along it, and its tidal components are $R^i{}_{0j0}=\mathcal{T}^i{}_j$.

**Proof.** All first derivatives of the metric vanish at $\boldsymbol x=0$, so the Christoffel symbols vanish there. In the neighborhood, 

$$
\Gamma^i{}_{00}=\tfrac12\partial_i(1+\boldsymbol x^T\mathcal{T}\boldsymbol x)
               =(\mathcal{T}\boldsymbol x)^i.
$$

 On the central line, the connection-product terms and $\partial_0\Gamma^i{}_{j0}$ vanish. Hence $R^i{}_{0j0}=\partial_j\Gamma^i{}_{00}=\mathcal{T}^i{}_j$ in the stated convention.

The reconstructed $X$ is realized as an infinitesimal Jacobi field with its chosen initial data, not as an exact finite-separation coordinate trajectory in this metric. This construction supplies local geometry. It does not supply a global cosmology, a prescribed material stress tensor or an energy-condition theorem.

## Frames, rulers and force attribution
The inverse is relative to a physically specified nonrotating frame and a common clock. These conditions cannot be certified by checking a matrix identity alone.

Suppose measured coordinates are $Y=O(t)X$, where $O(t)$ is orthogonal, and put $\Omega_c=\dot O O^T$. The actual transformed acceleration is 

$$
O\ddot X=\ddot Y-2\Omega_c\dot Y+(\Omega_c^2-\dot\Omega_c)Y.\tag{18}
$$
^eq-camera

 For a static arrangement $X=I_3$ seen through $O(t)=R_z(\omega t)$, the naive expression $-\ddot Y Y^{-1}$ is $\operatorname{diag}(\omega^2,\omega^2,0)$ even though the physical tide is zero. Equation [[#^eq-camera|Eq. (18)]] restores the zero acceleration. The naive skew record is itself constant in this example: constancy of an inferred $W$ alone does not prove that the camera is nonrotating.

A time-dependent ruler has a different effect. If $Y=s(t)X$, then its skew record is $s(t)^2W$. If the true $X=I_d$ and $W=0$, a drifting ruler $s=e^{ht}$ still gives a constant zero skew record while producing an apparent tide $-h^2I_d$. Only a common *constant* scale factor cancels in Proposition [[#proposition-4.2-constant-basis-and-scale-covariance|Proposition 4.2 — Constant basis and scale covariance]].

A known nongravitational force must similarly be included before interpreting $-\ddot X X^{-1}$ as gravity. A symmetric force gradient can be indistinguishable from an altered tidal operator in these data. The free-fall condition is a physical premise, not something the inverse proves about an uncalibrated apparatus.

## Perturbations of the complete input record
The algebraic inverse is exact; its sensitivity is not automatically small. In this section $\left\lVert \cdot\right\rVert$ denotes the spectral norm. Errors refer to estimates of the differentiable data, not to raw distances whose derivatives have yet to be inferred.

#### Proposition 8.1 --- Two useful one-channel bounds
Fix $G,H,K,W$ and let $\mu=\lambda_{\min}(G)>0$. If only $W$ changes by a skew $E$, $\left\lVert E\right\rVert\leq\epsilon$, each ordered tidal eigenvalue changes by at most 

$$
\frac{2(\left\lVert H\right\rVert+\left\lVert W\right\rVert)\epsilon+\epsilon^2}{4\mu^2}.\tag{19}
$$
^eq-Wbound

 If only $K$ changes by a symmetric $E$, the corresponding bound is 

$$
\frac{\left\lVert E\right\rVert}{2\mu}.\tag{20}
$$
^eq-Kbound


**Proof.** Write $M=H+W$ so that $\mathcal{B}_W=M^TG^{-1}M/4-K/2$. Expand the change under $M\mapsto M+E$, bound its three terms by submultiplicativity, and conjugate by $G^{-1/2}$. Its norm is bounded by [[#^eq-Wbound|Eq. (19)]]. The $K$ perturbation is exactly $-G^{-1/2}EG^{-1/2}/2$, giving [[#^eq-Kbound|Eq. (20)]]. For symmetric matrices, each ordered eigenvalue changes by at most the operator norm of the perturbation, as follows directly from the min--max characterization.

The next bound closes the case in which the shape matrix itself is uncertain, in addition to its derivatives and the carried record.

#### Theorem 8.2 --- Simultaneous-data spectral bound
Let $\widetilde G=G+E_0$, $\widetilde H=H+E_1$, $\widetilde K=K+E_2$ and $\widetilde W=W+E_W$, with the first three perturbations symmetric and the last skew-symmetric. Suppose 

$$
\left\lVert E_0\right\rVert\leq\epsilon_0<\mu,\quad
 \left\lVert E_1\right\rVert\leq\epsilon_1,\quad
 \left\lVert E_2\right\rVert\leq\epsilon_2,\quad
 \left\lVert E_W\right\rVert\leq\epsilon_W.
$$

 Set $\nu=\mu-\epsilon_0$, $a=\left\lVert H+W\right\rVert$, $\eta=\epsilon_1+\epsilon_W$, $b=\left\lVert \mathcal{B}_W\right\rVert$, and define 

$$
\begin{aligned}
 d_B&=\tfrac14\left[\frac{2a\eta+\eta^2}{\nu}
                 +\frac{a^2\epsilon_0}{\mu\nu}\right]+\frac{\epsilon_2}{2},
                 \\
 d_J&=\frac{\epsilon_0}{\sqrt\mu\sqrt\nu(\sqrt\mu+\sqrt\nu)}.
                 
\end{aligned}
$$
^eq-db
^eq-dj

 Then $\widetilde G$ is positive definite and the two ordered generalized tidal spectra satisfy 

$$
\max_i|\widetilde\lambda_i-\lambda_i|
 \leq\frac{d_B}{\nu}
    +b\,d_J\left(\frac1{\sqrt\mu}+\frac1{\sqrt\nu}\right).\tag{23}
$$
^eq-jointbound


**Proof.** Positive definiteness and $\left\lVert \widetilde G^{-1}\right\rVert\leq\nu^{-1}$ follow from the quadratic-form bound. The resolvent identity gives 

$$
\left\lVert \widetilde G^{-1}-G^{-1}\right\rVert\leq\frac{\epsilon_0}{\mu\nu}.
$$

 Expand the material form first in $M=H+W$, then in the inverse metric. Since $\left\lVert \widetilde M-M\right\rVert\leq\eta$, the expansion yields $\left\lVert \widetilde{\mathcal{B}}-\mathcal{B}_W\right\rVert\leq d_B$.

For the inverse square root, let $S=G^{1/2}$ and $\widetilde S=\widetilde G^{1/2}$. The difference $D=\widetilde S-S$ obeys 

$$
\widetilde S D+DS=E_0.
$$

 The integral $D=\int_0^\infty e^{-u\widetilde S}E_0e^{-uS}\,du$ therefore implies $\left\lVert D\right\rVert\leq\epsilon_0/(\sqrt\nu+\sqrt\mu)$. Multiplying $\widetilde S^{-1}-S^{-1}=-\widetilde S^{-1}DS^{-1}$ gives $\left\lVert \widetilde J-J\right\rVert\leq d_J$, where $J=G^{-1/2}$.

Finally expand the symmetric representatives as 

$$
\begin{aligned}
 \widetilde J\widetilde{\mathcal{B}}\widetilde J-J\mathcal{B}_WJ
 ={}&\widetilde J(\widetilde{\mathcal{B}}-\mathcal{B}_W)\widetilde J\\
 &+(\widetilde J-J)\mathcal{B}_W\widetilde J
   +J\mathcal{B}_W(\widetilde J-J).
\end{aligned}
$$

 Its norm is bounded by the right side of [[#^eq-jointbound|Eq. (23)]]. The same symmetric eigenvalue perturbation inequality completes the proof.

This is a deterministic mathematical bound. It is not a confidence interval, and its floating-point evaluation in the companion code is not interval arithmetic. The input error budgets must come from an independently justified measurement and differentiation model. The bound also depends on the chosen material-coordinate norm; the exact recovered spectrum remains basis invariant.

## Caustics and finite sampling
### A singular cloud in flat spacetime

The ballistic family 

$$
X(t)=\operatorname{diag}(1-t,1,1),\qquad W=0
$$

 has zero tide but loses rank at $t=1$. Its Gram matrix has minimum eigenvalue $(1-t)^2$. If the second-derivative record is perturbed by $E=\epsilon\operatorname{diag}(1,0,0)$, the inferred tide changes by 

$$
\Delta\mathcal{T}=\operatorname{diag}\left(-\frac{\epsilon}{2(1-t)^2},0,0\right).\tag{24}
$$
^eq-causticerror

 This attains [[#^eq-Kbound|Eq. (20)]] exactly. The divergence is sensitivity of a rank-deficient probe arrangement, not a curvature singularity. At the caustic the full Jacobi state continues, but the chosen square Gram inverse is unavailable. A new independent probe family or a different data description is required.

![[Figures/PUB03-caustic_sensitivity.png]]

*Figure caption:* An exactly flat ballistic cloud approaches a caustic. The horizontal coordinate is $\lambda_{\min}(G)=(1-t)^2$. Three fixed errors $\epsilon$ in one entry of $\ddot G$ give eigenvalue error $\epsilon/[2\lambda_{\min}(G)]$. Curves and markers are direct generalized-eigenvalue calculations; the analytic bound coincides with them. All quantities are in the stated model units; no instrument noise has been measured.


### Finite samples do not specify the differentiable history

#### Proposition 9.1 --- Finite-sample ambiguity and lack of distance-only stability
Any finite set of distinct times admits two smooth, positive-definite Gram histories which agree there, including their first derivatives, have $W=0$, and have different tides at the sample times. Moreover the inverse from Gram histories in the uniform norm to tidal histories in the uniform norm is not continuous without additional derivative control.

**Proof.** For sample times $t_i$, set $p(t)=\prod_i(t-t_i)^2$ and $s(t)=1+\epsilon p(t)$ with $\epsilon>0$. Compare $X_0=I_d$ with $X_1=sI_d$. Their Gram histories are $I_d$ and $s^2I_d$, both positive. At each $t_i$, $s=1$ and $\dot s=0$, but 

$$
\ddot s(t_i)=2\epsilon\prod_{j\ne i}(t_i-t_j)^2>0.
$$

 Both motions have $W=0$, whereas their tides are $0$ and $-\ddot s\,I_d/s$.

For the stability assertion, take $s_n(t)=1+(1-\cos nt)/n$ on a compact interval containing zero. Then $\left\lVert s_n^2I_d-I_d\right\rVert_{\infty}\leq4/n+4/n^2\to0$, but $\mathcal{T}_n(0)=-nI_d$. Each history is smooth and positive. Thus uniform closeness of distances alone cannot control the recovered tide.

The statement does not rule out inference from a finite record with a justified dynamical or smoothness prior. It says that such a prior is additional information. Figure 3 gives a simple regular-grid example.

![[Figures/PUB03-finite_samples.png]]

*Figure caption:* The scale factors $1$ and $1+0.04\sin^2(\pi t)$ agree at every displayed integer sample, with the same zero first derivative. Both have zero $W$. The second nevertheless has tidal trace $-6(0.04)\pi^2\cos(2\pi t)/[1+0.04\sin^2(\pi t)]$, including a nonzero value at the sample times. The continuous curves are specified models; the markers indicate the common sampled data.


## Reproduction, contribution and endpoint
The companion package contains a self-contained implementation of the matrix inverse and bounds, a dedicated thirty-method verification suite, and fourteen selected unchanged methods from the earlier geometry pass. Both normal and optimized executions of the dedicated suite passed. The inherited methods were run separately on disposable copies. Their overlap is explicit; they are not forty-four independent discoveries.

The checks include 72 exact rational Jacobi states across dimensions one through four, 120 generalized-spectrum comparisons, 240 simultaneous-perturbation cases and a 301-time forward/inverse reconstruction with a noncommuting, externally specified tidal matrix. The forward and inverse solve different differential equations, but share a declared scientific runtime. They are implementation comparisons within the project, not external replication. The complete mathematical proofs, rather than finite test counts, establish the infinite families.

The bounded literature comparison identifies the classical conserved record and Riccati structure [[#^ref-eschenburg1980|Eschenburg (1980)]], conserved-quantity integration of prescribed Jacobi systems [[#^ref-cariglia2018|Cariglia et al. (2018)]], and controlled curvature measurement [[#^ref-puetzfeld2016|Puetzfeld (2016)]]. The present formulation reverses the data flow: a complete positive Gram history and its retained initial skew pairing specify all compatible Jacobi motions and their instantaneous tides. No spacetime integrability, global matter solution, finite-noise observational guarantee or reconstruction of all curvature components is assumed to follow. A specialist comparison of the combined inverse statement remains appropriate before submission.

### Availability and declarations

The author-review package supplies editable manuscript and supplement sources, the scientific bibliography, reusable code, exact input formulas, generated data, figures and execution records. The earlier source note is included for provenance, but no result depends on accepting unpublished framework axioms. No empirical dataset, physical experiment, public DOI, journal submission or remote repository release is claimed for this version.

Astra assisted with source inspection, mathematical development and checking, software, drafting and typesetting. Joseph Shields is the proposed sole author; final author content approval, external review, institutional and funding declarations where applicable, rights and release decisions remain pending. Source custody and executable tests do not replace that review.

### Conclusion

A distance history retains shape but omits carried orientation. In the nonsingular Jacobi model, the omitted motion is completely parameterized by one constant skew-symmetric record. Supplying that record determines a unique motion up to fixed axes and gives a direct tidal pencil. Without it, the distance data still give a sharp trace minimum. With uncertain data, the same formulas expose the derivative and conditioning requirements rather than hiding them. This is the precise sense in which retaining an initial relation completes the specified gravitational reconstruction.


## References

- **eschenburg1980** — Jost-Hinrich Eschenburg, John J. O’Sullivan. **Jacobi tensors and Ricci curvature**. *Mathematische Annalen*. 252, (1), 1-26. 1980. [DOI](https://doi.org/10.1007/BF01420210).
^ref-eschenburg1980
- **cariglia2018** — Marco Cariglia, Tsuyoshi Houri, Pavel Krtouš, David Kubizňák. **On integrability of the geodesic deviation equation**. *The European Physical Journal C*. 78. 2018. [DOI](https://doi.org/10.1140/epjc/s10052-018-6133-1).
^ref-cariglia2018
- **puetzfeld2016** — Dirk Puetzfeld, Yuri N. Obukhov. **Generalized deviation equation and determination of the curvature in General Relativity**. *Physical Review D*. 93. 2016. [DOI](https://doi.org/10.1103/PhysRevD.93.044073).
^ref-puetzfeld2016
- **raychaudhuri1955** — Amalkumar Raychaudhuri. **Relativistic cosmology. I**. *Physical Review*. 98, 1123-1126. 1955. [DOI](https://doi.org/10.1103/PhysRev.98.1123).
^ref-raychaudhuri1955
- **shields2026** — Joseph Shields. **The shape, the carried turn, the clock and the complete history**. 2026.
^ref-shields2026
---

**Related notes:** [[PUB03 - Verification Supplement]] · [[00 - Papers Index]]
