---
title: "Quadrupole Recovery from Orbital Precession"
paper_id: PUB06
author: Joseph Shields
version: "0.1"
date: 2026-10-11
content_type: scientific-manuscript
status: author-review
tags: [continuance, scientific-paper, pub06]
---

# Quadrupole Recovery from Orbital Precession

*Completeness, Balanced Directions and Robustness of Secular Readouts*

## Abstract
A change of orbital plane measures only part of a gravitational source's quadrupole. For a fixed leading-order exterior mass quadrupole, we derive the normalized plane-turn and intrinsic apsidal readouts, then classify their ability to reconstruct an arbitrary real symmetric trace-free source tensor. The null space of a collection of plane turns is determined by the span of the orbital normals and their nonorthogonality graph. Three perpendicular planes remain incomplete; two nonparallel planes become complete when their apsidal information is retained. An exact two-plane sensitivity spectrum shows that perpendicular normals are optimal for equal-noise full-vector readouts, despite their deficiency for plane turns alone. Six icosahedral axes give an explicit isotropic plane-turn inverse and attain the fixed-cost weakest-direction bound. We calculate the information spectra after missing entire orbit records: any three of the six suffice, with a sharp worst-subset stability constant. A matched direction-reversed comparison separates a stated common-rotation nuisance, while covariance-aware reconstruction, calibration bounds and residual tests identify further conditions required for physical inference. These are results for separated secular channels, not an astronomical detection or a complete relativistic orbit fit.

## What a turning orbit reveals
Consider a compact gravitating body and several much lighter objects in orbit around it. A perfectly spherical source supplies the leading Kepler motion. A small nonspherical part of the source changes the direction of each orbital plane and the orientation of its ellipse within that plane. Those changes can constrain the source's shape, but their information content depends on which changes are retained.

An elementary example exposes the issue. Let the source quadrupole in a fixed orthonormal frame be 

$$
Q=\epsilon\,\operatorname{diag}(1,2,-3),\qquad \epsilon\ne0.\tag{1}
$$
^eq-openingQ

 Three orbital planes have normals along the three coordinate axes. None has a leading quadrupole-induced plane turn: each normal is already a principal direction of the source. Nevertheless, the quadrupole is not zero. The corresponding apsidal readings are proportional to $\epsilon,2\epsilon,-3\epsilon$. Discarding those readings hides a physically permitted source distinction. The scale $\epsilon$ carries the quadrupole units and can be chosen small enough for the approximation below.

This paper asks which sets of these particular readings determine the same source tensor, and how their directions affect stability. It does not assume that a greater number of orbital planes necessarily provides greater independent information. It also distinguishes a complete inverse from a statistically informative observation: an inverse may exist at a geometry whose weakest response is too small to measure usefully.

### Position relative to existing work

Orbital precession has long been used to constrain gravitational multipoles. Will's Galactic-centre proposal uses at least two stellar orbits to determine a spin vector and an axis-related quadrupole scalar and test a no-hair relation [[#^ref-will2008|Will (2008)]]. The present unknown is instead an arbitrary five-component stationary mass quadrupole, and its channels are assumed separated from the other effects before the inverse is applied. A two-orbit count is therefore not itself a novel claim or a direct substitute for that relativistic observing programme.

Balanced directional measurements also have established mathematical antecedents. Spherical designs provide finite sets reproducing sphere averages [[#^ref-delsarte1977|Delsarte et al. (1977)]]; Haines applies them to optimal spherical-harmonic regression [[#^ref-haines2025|Haines (2025), Sections 2--4]]. Our plane-turn map is half the tangential gradient of the quadratic function $\boldsymbol{n}^TQ\boldsymbol{n}$, so the relevant norm products have degree at most four. The explicit icosahedral moment calculation below is a specialization of that design principle, not an invention of a new polyhedron. The associated two-dimensional measurement subspaces form a tight fusion frame. Noise and missing subspaces in such frames have been studied by Kutyniok and collaborators [[#^ref-kutyniok2009|Kutyniok et al. (2009), Sections 2--3]].

The plane-turn kernel and balanced inverse were developed in an earlier project note [[#^ref-shieldsPass07|Shields (2026), Sections 2--4]]. Here they are assembled into a self-contained source-to-readout argument, with an exact two-full-orbit sensitivity spectrum, explicit missing-orbit spectra, and calibration and nuisance controls. Direction-reversal cancellation is likewise not new in orbital tests; Iorio gives a recent treatment with explicit matching requirements [[#^ref-iorio2024|Iorio (2024), Sections 2--3]]. The contribution is the combined classification and its usable formulas at the declared scope. Exhaustive historical priority is not asserted.

## A source tensor and its secular measurements
### Domain, units and physical approximation

Let the exterior potential per unit test mass be 

$$
\Phi(\boldsymbol x)=-\frac{\mu}{r}
             -\frac{3}{2r^5}\boldsymbol x^TQ\boldsymbol x,
 \qquad r=\left\lVert \boldsymbol x\right\rVert,\quad Q\in\operatorname{Sym}_0(3).\tag{2}
$$
^eq-potential

 Here $\mu=GM>0$ has units $L^3T^{-2}$ and $Q$ includes $G$, with units $L^5T^{-2}$. The vector space $\operatorname{Sym}_0(3)$ consists of real symmetric trace-free $3\times3$ matrices and has dimension five. The frame is inertial and source-centred. The source is stationary over the averaging interval; the test body remains outside it and the quadrupole acceleration is a small perturbation of the monopole acceleration. A sufficient scale condition is $\left\lVert Q\right\rVert/[\mu a^2(1-e)^2]\ll1$, with the orbit's pericentre outside the source.

All subsequent source inverses are exact for the *leading averaged model* obtained from [[#^eq-potential|Eq. (2)]]. They do not remove the error of truncating that model. Relativistic spin terms, additional multipoles, distributed matter, tides, non-gravitational forces and reference-frame errors either need independent removal or must be included in a joint inference. Estimating a source from finite observed arcs is not replaced by assuming its secular rates are directly measured.

A Kepler orbit is specified by semimajor axis $a>0$, eccentricity $0\le e<1$ and oriented unit angular-momentum normal $\boldsymbol{\ell}$. Set 

$$
h=\sqrt{\mu a(1-e^2)},\qquad
 C=\frac{3}{4a^3(1-e^2)^{3/2}}.\tag{3}
$$
^eq-orbitconstants

 The quantity $h$ is specific angular momentum, not Planck's constant. An apsidal reading requires $e>0$. The circular limit of an equation is not a measurable periapsis on a perfect circle.

### The force determines both readouts

#### Proposition 2.1 --- Normalized secular channels
At leading quadrupole order, the orbit-averaged plane and intrinsic apsidal rates are 

$$
\dot{\boldsymbol{\ell}}=-\frac{2C}{h}\boldsymbol{\ell}\times Q\boldsymbol{\ell},
 \qquad \dot\varpi_{\rm int}=-\frac{3C}{h}\boldsymbol{\ell}^TQ\boldsymbol{\ell}.\tag{4}
$$
^eq-rates

 The intrinsic apsidal rate is the rotation of the eccentricity direction within its instantaneous plane. In nonsingular orbital coordinates it is $\dot\omega+\cos i\,\dot\Omega$. The normalized readings therefore satisfy 

$$
\begin{aligned}
 y_\ell&=\frac h{2C}\boldsymbol{\ell}\times\dot{\boldsymbol{\ell}}
        =(I-\boldsymbol{\ell}\boldsymbol{\ell}^T)Q\boldsymbol{\ell},\\
 s_\ell&=-\frac h{3C}\dot\varpi_{\rm int}
        =\boldsymbol{\ell}^TQ\boldsymbol{\ell},\qquad
 y_\ell+s_\ell\boldsymbol{\ell}=Q\boldsymbol{\ell}.
\end{aligned}
$$
^eq-plane
^eq-full


**Proof.** Write $f$ for true anomaly and $\widehat{\boldsymbol r}$ for the radial unit vector in the orbital plane. With $dt=r^2df/h$ and $r=a(1-e^2)/(1+e\cos f)$, time averaging gives 

$$
\left\langle\frac{\widehat{\boldsymbol r}\widehat{\boldsymbol r}^T}{r^3}\right\rangle
 =\frac{I-\boldsymbol{\ell}\boldsymbol{\ell}^T}{2a^3(1-e^2)^{3/2}}.\tag{7}
$$
^eq-average

 Terms cubic in the sine and cosine of $f$ integrate to zero. Contracting with trace-free $Q$ yields $\langle\Phi_Q\rangle=C\boldsymbol{\ell}^TQ\boldsymbol{\ell}$.

For completeness, regard this averaged Hamiltonian at fixed $a$ as a function of the specific angular-momentum vector $\boldsymbol h=h\boldsymbol{\ell}$. Since $C\propto h^{-3}$, its gradient is $(C/h)[2Q\boldsymbol{\ell}-5(\boldsymbol{\ell}^TQ\boldsymbol{\ell})\boldsymbol{\ell}]$. The angular-momentum rotation bracket gives $\dot{\boldsymbol h}=\nabla_h\langle\Phi_Q\rangle\times\boldsymbol h$. The eccentricity vector transforms under the same rotation generator. Its intrinsic in-plane rate is the component of that gradient along $\boldsymbol{\ell}$, giving the two expressions in [[#^eq-rates|Eq. (4)]]. Normalization and the vector triple-product identity give [[#^eq-plane|Eq. (5)]] and [[#^eq-full|Eq. (6)]]. A separate force and eccentricity-vector integration checks these signs in the companion code.

Plane motion supplies two tangent components. Apsidal motion supplies the longitudinal component missing from them. Their common scale is fixed by [[#^eq-orbitconstants|Eq. (3)]], not separately fitted to each component. Both $y_\ell$ and $s_\ell$ have the units of $Q$.

### The allowed tensor directions have positive sources

#### Lemma 2.2 --- Positive-source realization
Every sufficiently small direction in $\operatorname{Sym}_0(3)$ is realized by a positive mass distribution of fixed total mass and zero dipole on a sphere.

**Proof.** For $A\in\operatorname{Sym}_0(3)$ put mass per solid angle on the sphere of radius $R_0$ equal to 

$$
\sigma(\boldsymbol{n})=\frac M{4\pi}[1+\epsilon\boldsymbol{n}^TA\boldsymbol{n}],\qquad
 |\epsilon|\left\lVert A\right\rVert_2<1.
$$

 This is strictly positive. The sphere's second and fourth moments give total mass $M$, zero dipole, and 

$$
Q=GR_0^2\int\sigma(\boldsymbol{n})(\boldsymbol{n}\boldsymbol{n}^T-I/3)\,d\Omega
   =\frac{2GMR_0^2\epsilon}{15}A.\tag{8}
$$
^eq-positive

 Thus a small positive or negative perturbation in any tensor direction is permitted. This constructs an exterior moment, not a hydrostatic equilibrium for every material source.

## Which directions are hidden from plane turns?
Let $\mathcal{D} Q=(y_{\ell_1},\ldots,y_{\ell_N})$ for a nonempty collection of unit normals. An invisible tensor has $Q\boldsymbol{\ell}_i$ parallel to $\boldsymbol{\ell}_i$: every measured normal is its eigenvector. Symmetry constrains how many different such eigenvalues can survive.

#### Theorem 3.1 --- Exact plane-turn null space
Join normals $i,j$ when $\boldsymbol{\ell}_i\cdot\boldsymbol{\ell}_j\ne0$. Let $c$ be the number of components of that graph, let $r$ be the dimension of the span of all normals, and set $s=3-r$. Then 

$$
\dim\ker\mathcal{D}=c+\frac{s(s+1)}2-1.\tag{9}
$$
^eq-kernel

 In particular, full plane-turn recovery occurs exactly when $r=3$ and $c=1$.

**Proof.** For an invisible $Q$, write $Q\boldsymbol{\ell}_i=\alpha_i\boldsymbol{\ell}_i$. Symmetry implies $(\alpha_i-\alpha_j)\boldsymbol{\ell}_i\cdot\boldsymbol{\ell}_j=0$. Thus $Q$ acts as one scalar on the span of each graph component. Distinct component spans are mutually orthogonal. Symmetry also removes cross terms from the sampled span to its orthogonal complement. An arbitrary symmetric operator remains on that $s$-dimensional complement. There are $c+s(s+1)/2$ scalar parameters before the one independent trace constraint. Conversely every resulting trace-free block operator is invisible, proving equality. The only way the right side can vanish for a nonempty set in three dimensions is the stated full-span, connected case.


  Orbital-normal geometry                       Readable components out of five
  ------------------------------------------- ---------------------------------
  One normal                                                                  2
  Two nonparallel, nonperpendicular normals                                   4
  Two perpendicular normals                                                   3
  Three perpendicular normals                                                 3
  Connected normals spanning only a plane                                     4
  Spanning normals with a connected graph                                     5

  : Exact information in normalized plane-turn readings. Normal directions, source stationarity and channel separation are supplied. A near-zero numerical inner product is not a substitute for the exact graph criterion.

A pair of nonorthogonal normals leaves one tensor direction: equal action on their plane, compensated by the trace in its perpendicular direction. Perpendicular normals allow separate diagonal actions and leave two directions. In the opening example [[#^eq-openingQ|Eq. (1)]], a third perpendicular normal reveals neither of those diagonal distinctions. Actual uncertainties must be assessed through singular values, not by rounding directions into or out of this exact graph.

## Apsidal information changes the preferred geometry
#### Theorem 4.1 --- Two full orbital readings
For any two nonparallel normals, the vectors $v_i=Q\boldsymbol{\ell}_i$, assembled from [[#^eq-full|Eq. (6)]], determine every $Q\in\operatorname{Sym}_0(3)$. One such vector does not. Compatible exact data satisfy 

$$
\boldsymbol{\ell}_1^Tv_2=\boldsymbol{\ell}_2^Tv_1.\tag{10}
$$
^eq-symconsistency


**Proof.** A difference of compatible tensors annihilates the span of the two normals. By symmetry it is supported on their one-dimensional orthogonal complement; trace freedom sets its remaining eigenvalue to zero. A single full reading has a two-dimensional trace-free symmetric kernel on the orthogonal plane.

An explicit inverse makes existence inspectable. Set $c=\boldsymbol{\ell}_1\cdot\boldsymbol{\ell}_2$, $s=\sqrt{1-c^2}$, $e_1=\boldsymbol{\ell}_1$, $e_2=(\boldsymbol{\ell}_2-c\boldsymbol{\ell}_1)/s$ and $e_3=e_1\times e_2$. In this orthonormal basis write $p=E^Tv_1$ and $z=E^T(v_2-cv_1)/s$. The tensor is 

$$
Q=E\begin{pmatrix}p_1&p_2&p_3\\p_2&z_2&z_3\\p_3&z_3&-p_1-z_2\end{pmatrix}E^T,
 \qquad p_2=z_1.\tag{11}
$$
^eq-twoinverse

 The displayed consistency is equivalent to [[#^eq-symconsistency|Eq. (10)]]. Substitution recovers both vectors. No division is made at the excluded parallel case.

For two nonorthogonal plane-turn readings, one apsidal scalar already removes their one-dimensional remaining kernel. For perpendicular plane-turn readings, one apsidal scalar still leaves a diagonal ambiguity; two remove it. These statements concern these particular separated secular observables, not the minimum number of stars for all conceivable orbital inference methods.

#### Proposition 4.2 --- Exact two-orbit sensitivity
Use the Frobenius norm on $\operatorname{Sym}_0(3)$ and Euclidean norms on the two full vectors. Put $c=|\boldsymbol{\ell}_1\cdot\boldsymbol{\ell}_2|$. The five eigenvalues of the full-readout information operator are 

$$
1,\quad\frac{1+c}{2},\quad\frac{1-c}{2},\quad
 \frac{2+\sqrt{1+3c^2}}3,\quad\frac{2-\sqrt{1+3c^2}}3.\tag{12}
$$
^eq-twospectrum

 The smallest is the last. It is maximized at $c=0$, where it equals $1/3$.

**Proof.** The squared reading norm is $\operatorname{tr}[Q^2(\boldsymbol{\ell}_1\boldsymbol{\ell}_1^T+\boldsymbol{\ell}_2\boldsymbol{\ell}_2^T)]$. The matrix in parentheses has eigenvalues $1+c,1-c,0$. Rotate to its eigenbasis. On the three normalized off-diagonal tensor coordinates the information eigenvalues are $1,(1+c)/2,(1-c)/2$. On diagonal trace-free coordinates $(\operatorname{diag}(1,-1,0)/\sqrt2,\operatorname{diag}(1,1,-2)/\sqrt6)$ the matrix is 

$$
\begin{pmatrix}1&c/\sqrt3\\c/\sqrt3&1/3\end{pmatrix}.
$$

 Its eigenvalues give the remaining pair. The inequality between the smaller one and $(1-c)/2$ reduces to $3(1-c)^2\ge0$. It decreases with $c$, proving the optimum.

Thus perpendicular geometry has opposite implications for two different tasks. It is deficient for plane turns alone, but optimal in the stated equal-noise full-vector task. The latter noise model requires equal independent variance in the two tangential components and the normalized apsidal component of each vector. Raw apsidal and nodal errors generally differ. Near-parallel directions also reveal why algebraic uniqueness is insufficient: the smallest information eigenvalue tends to zero.

![[Figures/PUB06-two_plane_conditioning.png]]

*Figure caption:* Exact weakest-direction sensitivity of two full normalized orbital readings. The angle is between unoriented normals. Perpendicular normals attain $1/3$ under the equal full-vector noise convention; parallel normals are singular. This is a theoretical directional comparison, not a forecast for two observed stars.


## Balanced plane turns and missing orbits
### A six-axis inverse

Normalize the six directions 

$$
\begin{gathered}
 (0,1,\varphi),\ (0,1,-\varphi),\ (1,\varphi,0),\ (1,-\varphi,0),\\
 (\varphi,0,1),\ (\varphi,0,-1),\qquad \varphi=\frac{1+\sqrt5}2.
 \end{gathered}\tag{13}
$$
^eq-ico

 They are the six antipodal axes of an icosahedron. A measured angular-momentum direction is still oriented; changing its sign changes $y_\ell$ consistently. The use of this familiar golden-ratio geometry does not assert that physical stars select these directions or that a separate recurrence determines their dynamics.

#### Theorem 5.1 --- Isotropic plane-turn reconstruction
For [[#^eq-ico|Eq. (13)]] and every $Q\in\operatorname{Sym}_0(3)$, 

$$
\sum_{i=1}^6\left\lVert y_i\right\rVert^2=\frac65\left\lVert Q\right\rVert_F^2,
 \qquad Q=\frac56\sum_{i=1}^6\operatorname{sym}(y_i\boldsymbol{\ell}_i^T),\quad
 \operatorname{sym} A=\tfrac12(A+A^T).\tag{14}
$$
^eq-balanced

 Under equal independent isotropic tangent-noise variance $\sigma^2$ per normalized plane reading, the recovered tensor coordinates have covariance $(5/6)\sigma^2I_5$. This design maximizes the weakest directional sensitivity among six such plane measurements.

**Proof.** Coordinate summation using $\varphi^2=\varphi+1$ gives 

$$
\begin{aligned}
 \sum_i\boldsymbol{\ell}_i\boldsymbol{\ell}_i^T&=2I,\\
 \sum_i\ell_{ia}\ell_{ib}\ell_{ic}\ell_{id}
 &=\tfrac25(\delta_{ab}\delta_{cd}+\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}).
\end{aligned}
$$
^eq-moments

 Therefore $\sum_i\left\lVert Q\boldsymbol{\ell}_i\right\rVert^2=2\left\lVert Q\right\rVert_F^2$ and $\sum_i(\boldsymbol{\ell}_i^TQ\boldsymbol{\ell}_i)^2=4\left\lVert Q\right\rVert_F^2/5$. Subtract to obtain the norm identity. The adjoint of $Q\mapsto y_i$ is $y_i\mapsto\operatorname{sym}(y_i\boldsymbol{\ell}_i^T)$, already trace-free for tangent $y_i$. Polarization gives $\mathcal{D}^*\mathcal{D}=6I_5/5$, proving the inverse and covariance.

For any one normal, rotation to $e_3$ shows that its information operator has two eigenvalues $1/2$ and three zeros. Six planes therefore have information trace six. Their smallest eigenvalue cannot exceed the mean $6/5$, and the stated design attains equality in all five directions. This is the usual weakest-variance, or E-optimal, design criterion [[#^ref-boyd2004|Boyd (2004), Section 7.5.2]].

The forward map and inverse have condition number one in these specified tensor and tangent norms. This is not a claim of unit condition number for the full astrometric problem. It also does not make six the minimum number of planes: three suitable normals already give rank five. The extra planes supply balanced sensitivity and redundancy.

![[Figures/PUB06-plane_information.png]]

*Figure caption:* Information eigenvalues per orbital plane for three declared ideal designs, using Frobenius-orthonormal tensor coordinates and equal normalized tangent noise. The perpendicular design leaves two zero directions. The balanced design has five equal directions. Complete numerical input normals are supplied; the comparison does not assume equal errors in real orbital rate estimates.


### What happens when entire orbit records are lost?

#### Corollary 5.2 --- Exact erasure boundary and stability
Any three distinct axes from [[#^eq-ico|Eq. (13)]] suffice for plane-turn recovery; any two do not. For $k$ retained axes, the worst-subset smallest information eigenvalue is 

$$
\begin{array}{c|rrrrrr}
 k&1&2&3&4&5&6\\\hline
 \lambda_{\min}^{\rm worst}&0&0&\frac35-\frac1{\sqrt5}&\frac25&\frac7{10}&\frac65.
 \end{array}\tag{16}
$$
^eq-erasures

 For $k\ge3$, recomputing the least-squares inverse on the retained subset gives the uniform error bound $\left\lVert \widehat Q-Q\right\rVert_F\le\left\lVert e\right\rVert/\sqrt{\lambda_{\min}^{\rm worst}}$.

**Proof.** Distinct axes have absolute dot product $1/\sqrt5$. A triple's Gram determinant is $2/5\pm2/(5\sqrt5)>0$, so it spans three dimensions and has a connected graph. A pair has rank four by [[#theorem-3.1-exact-plane-turn-null-space|Theorem 3.1 — Exact plane-turn null space]].

One omitted plane subtracts a rank-two information operator with eigenvalues $1/2,1/2$ from $6I/5$, giving $7/10,7/10,6/5,6/5,6/5$. For two omitted planes, the two associated tensor subspaces have principal cosines $3/5$ and $1/\sqrt5$. Their information sum therefore has eigenvalues $4/5,1/5,1/2\pm1/(2\sqrt5),0$. Subtraction gives the four-plane minimum $2/5$.

For three retained planes, sign choices make every pairwise dot product $s/\sqrt5$, where $s=\pm1$ is the triple-product sign. In either class the five information eigenvalues are 

$$
\frac35+\frac{s}{\sqrt5},\qquad
 \frac35-\frac{s\sqrt5}{20}\pm\frac{\sqrt{29}}{20}
 \quad\text{(each of the latter two twice).}\tag{17}
$$
^eq-triple

 The explicit information-entry formula and characteristic-polynomial factorization are given in Supplement S2. Equal triple Gram matrices are related by an orthogonal transformation, so these two calculations exhaust the subsets. The least value across both classes is $3/5-1/\sqrt5$. The singular-value bound for the retained inverse gives the final assertion.

This is robustness to known missing *entire* plane records, not correction of an unknown erroneous orbit, a changed source, or arbitrary unlabelled samples. The inverse must be recomputed for the retained set; zero-filling three missing inputs into the original balanced formula is not that inverse. Tight-frame erasure theory is a predecessor [[#^ref-kutyniok2009|Kutyniok et al. (2009)]]; the particular spectra in [[#^eq-erasures|Eq. (16)]] and [[#^eq-triple|Eq. (17)]] follow from the orbital measurement subspaces. No global optimality under every erasure pattern or noise model is claimed.

## A direction-reversed comparison with a specified nuisance
A purely geometric inverse assumes that the quadrupole contribution has been separated. To make one aspect of that requirement constructive, suppose a recorded plane rate additionally contains a common rotation term $\boldsymbol\omega\times\boldsymbol{\ell}$. This can model a specified frame-rate nuisance at the comparison epoch. It is not an arbitrary model for all systematic forces.

Take a matched pair with the same $a,e,\mu$ and opposite angular-momentum directions $\pm\boldsymbol{\ell}$. Set $b=h/(2C)>0$. The normalized observations have the form 

$$
z_+=y_\ell+b(I-\boldsymbol{\ell}\boldsymbol{\ell}^T)\boldsymbol\omega,
 \qquad z_-=-y_\ell+b(I-\boldsymbol{\ell}\boldsymbol{\ell}^T)\boldsymbol\omega.\tag{18}
$$
^eq-reversalmodel

 These signs follow by normalizing the raw rates, not by declaring every physical reversal to be the same operation.

#### Proposition 6.1 --- Separation by paired orientation
Under [[#^eq-reversalmodel|Eq. (18)]], the odd and even combinations recover 

$$
\frac{z_+-z_-}{2}=y_\ell,
 \qquad \frac{z_++z_-}{2}=b(I-\boldsymbol{\ell}\boldsymbol{\ell}^T)\boldsymbol\omega.\tag{19}
$$
^eq-oddeven

 Across matched pairs, any complete nodal design recovers $Q$ from the odd data. Two nonparallel planes suffice to recover the common $\boldsymbol\omega$ from the even data. With the six axes, common $b$ and equal independent per-direction variance $\sigma^2$, the separate covariances are 

$$
\operatorname{Cov}(\widehat q)=\frac{5\sigma^2}{12}I_5,
 \qquad \operatorname{Cov}(\widehat{\boldsymbol\omega})=\frac{\sigma^2}{8b^2}I_3.\tag{20}
$$
^eq-paircov


**Proof.** Addition and subtraction give [[#^eq-oddeven|Eq. (19)]]. The kernel of $I-\boldsymbol{\ell}\boldsymbol{\ell}^T$ is the normal line; two nonparallel such kernels have zero intersection. For six axes, $\sum_i(I-\boldsymbol{\ell}_i\boldsymbol{\ell}_i^T)=4I$. Independent plus/minus noises of equal covariance give odd and even noise covariance $\sigma^2/2$ on each tangent plane and zero cross-covariance. Apply the balanced inverse and the common-rotation normal equations to obtain [[#^eq-paircov|Eq. (20)]].

The doubled data cost accounts for the variance reduction. Counter-orbiting cancellation has established orbital antecedents [[#^ref-iorio2024|Iorio (2024)]]; our statement expresses its parity at the general tensor-readout level. It requires truly matched pairs and one consistent sign and normalization convention. A mismatch in $a,e$ or calibration leaks the nuisance into the odd data. A common rotation may also be indistinguishable from another effect with the same even response, including an appropriate leading spin-precession term in a matched orbit family. The calculation therefore separates response parity, not the unique physical origin of every nuisance. Recovering an absolute tensor orientation also requires the reference-frame conventions already declared.

## Covariance, calibration and tests beyond fitting
### Whiten the actual measurement, then eliminate its nuisances

Choose an orthonormal tangent basis for each plane and collect the $2N$ scalar means into $z$. Let $D$ be the resulting $2N\times5$ design matrix in Frobenius-orthonormal tensor coordinates $q$. With specified nuisance columns $B$ and positive-definite measurement covariance $\Sigma$, the model is 

$$
z=Dq+B\theta+e.\tag{21}
$$
^eq-linear

 The covariance is a property of this measurement model. It may be unequal and correlated after converting orbital rates to the normalized data. Treating normalization estimates as exact must be justified or included in their uncertainty.

#### Proposition 7.1 --- Identifiability after nuisance removal
Let $L\Sigma L^T=I$, let $P$ project orthogonally off $\operatorname{im}(LB)$ and put $A=PLD$. Then $q$ is identifiable from [[#^eq-linear|Eq. (21)]], with unrestricted nuisance coefficients, exactly when $\operatorname{rank} A=5$. In that case 

$$
\widehat q=A^+PLz,\qquad
 \operatorname{Cov}(\widehat q)=(A^TA)^{-1}.\tag{22}
$$
^eq-profile

 For correctly specified zero-mean Gaussian noise with known $\Sigma$, the squared whitened residual has a chi-square distribution with $2N-\operatorname{rank}[LD\ LB]$ degrees of freedom.

**Proof.** Whitening makes the noise covariance identity. Projection removes exactly the nuisance column space. A nonzero $q$ difference is hidden by a nuisance if and only if $Aq=0$, proving the rank criterion. Least squares gives the left inverse in [[#^eq-profile|Eq. (22)]]. Because $PA=A$ and $P=P^T=P^2$, its propagated covariance is $(A^TA)^{-1}$. The final residual is the orthogonal projection of a standard Gaussian onto the complement of $\operatorname{im}[LD\ LB]$; its squared norm is the sum of squares of that many independent standard normals. These are standard linear-estimation operations, written here for the supplied orbital channels [[#^ref-boyd2004|Boyd (2004), Chapters 6--7]].

A six-plane design has twelve tangent means and five coefficients, leaving seven residual directions when no nuisances are fitted. A perturbation in those residual directions can be detected independently of reconstructing $Q$. But an unmodelled term lying in $\operatorname{im}D$ is indistinguishable from a different source tensor and can have zero residual. Goodness of fit is not identification among all possible source models. In particular, nuisance columns that overlap a quadrupole direction can destroy identifiability even when the original $D$ is perfectly balanced.

### A deterministic direction-and-gain bound

Use the stacked Cartesian tangent map for the following norm statement. Let $\widetilde{\boldsymbol{\ell}}_i$ be the true unit direction and $\boldsymbol{\ell}_i$ the nominal one. Define $\delta_i=\left\lVert \widetilde{\boldsymbol{\ell}}_i-\boldsymbol{\ell}_i\right\rVert$ after consistent orientation choices, and let $\gamma_i$ be its multiplicative normalized-gain error.

#### Theorem 7.2 --- Calibration and reconstruction error
Let $\widetilde D$ use blocks $(1+\gamma_i)D_{\widetilde\ell_i}$ and $D$ use $D_{\ell_i}$. Then 

$$
\left\lVert \widetilde D-D\right\rVert_2\le
 \left[\sum_i\left(2\delta_i+\frac{|\gamma_i|}{\sqrt2}\right)^2\right]^{1/2}
 =:\varepsilon_D.\tag{23}
$$
^eq-designerror

 If the true data are $(D+E)q+e$, the nominal full-rank inverse obeys 

$$
\left\lVert \widehat q-q\right\rVert_2\le
 \frac{\left\lVert e\right\rVert+\left\lVert E\right\rVert_2\left\lVert q\right\rVert}{s_{\min}(D)}.\tag{24}
$$
^eq-nominalerror

 When $\left\lVert E\right\rVert_2<s_{\min}(D)$, the calibrated design $D+E$ is still full rank and its noise-only error is at most $\left\lVert e\right\rVert/[s_{\min}(D)-\left\lVert E\right\rVert_2]$.

**Proof.** With $P_n=I-nn^T$, 

$$
D_mQ-D_nQ=P_mQ(m-n)+(P_m-P_n)Qn.
$$

 For unit vectors, $\left\lVert P_m-P_n\right\rVert_2\le\left\lVert m-n\right\rVert$; also $\left\lVert Q\right\rVert_2\le\left\lVert Q\right\rVert_F$. The directional difference therefore has norm at most $2\left\lVert m-n\right\rVert\left\lVert Q\right\rVert_F$. The operator norm of any one $D_m$ is $1/\sqrt2$, as used in [[#theorem-5.1-isotropic-plane-turn-reconstruction|Theorem 5.1 — Isotropic plane-turn reconstruction]]. Splitting the gain term gives the block bound; summing its squares gives [[#^eq-designerror|Eq. (23)]]. A fixed orthonormal projection to the nominal tangent coordinates cannot enlarge it.

The nominal error is $D^+(Eq+e)$, proving [[#^eq-nominalerror|Eq. (24)]]. Finally $\left\lVert (D+E)v\right\rVert\ge[s_{\min}(D)-\left\lVert E\right\rVert_2]\left\lVert v\right\rVert$, which proves the rank and calibrated-inverse bounds.

These are conservative bounds for declared finite errors. They do not replace a stochastic orbit-fitting calculation, nor do they say that $Q$ is known in advance; an independent source bound or a justified a posteriori enclosure is needed to turn [[#^eq-nominalerror|Eq. (24)]] into an absolute certification. Direction uncertainty, scale uncertainty and a changed force law have different roles and should not be absorbed into an arbitrary fitted "information" coefficient.

## What is established, and what an observation still requires
The reconstruction determines one fixed leading mass quadrupole from its specified secular channels. It does not determine all source multipoles, mass and distance calibration, or the complete spacetime metric. The matched and balanced geometries are measurement designs; no claim is made that a suitable observed collection of stars exists or can be reoriented to realize them.

The inherited S301 source recorded a general-quadrupole closure power of $0.0035$ against a false-positive rate of $0.002833$ for its saved single-star programme [[#^ref-shieldsPass07|Shields (2026), Section 4.3]]. That negative sensitivity result is not changed by the present inverse. Those numbers are retained as attributed source context; neither its simulations nor a new S301 fit were run for this manuscript. A real multi-orbit analysis would have to carry spin, finite arcs, source evolution, surrounding matter, light propagation, reference-frame terms and the instrumental likelihood together. A quadrupole test cannot impose the relation it is meant to test while fitting the quadrupole.

The companion provides 34 dedicated mathematical test methods, executed in normal and optimized Python. They include independent force averaging, exact kernel inventories, symbolic information identities, two-plane and erasure spectra, covariance and nuisance tests, and positive-source and calibration controls. A separate run replays 21 selected unchanged quadrupole methods from the prior note; the overlapping calculations are not counted as independent discoveries. The proofs establish the stated families, while the computations test the implementations, coefficients and examples. No empirical curve or formal proof-assistant acceptance is claimed.

## Conclusion

An orbital plane reads a tangent projection of the source tensor. The geometry of the retained normals determines exactly which distinctions that projection hides. Apsidal information repairs the missing longitudinal component and changes which two-plane geometry is best conditioned. A balanced six-axis arrangement gives an isotropic inverse, and its redundancy survives loss of any three whole plane records with an explicit stability bound. Direction-reversed comparisons and nuisance-aware estimation state what additional separation is required when the recorded turns contain more than one cause. These results provide a finite, inspectable measurement-design problem within the adopted gravitational model, rather than an observational claim inferred from algebra alone.

## Availability and declarations
The author-review companion contains editable manuscript and supplement sources, Python implementations, exact symbolic checks, calculated CSV tables, figure generators, source/claim records and execution logs. It supplies the relevant prior project report and unchanged selected-test source. The bundle is not an approved public release and has no assigned DOI. All numerical examples use declared model units; no new measurements were collected. Astra assisted with mathematical development, drafting, code and verification. Joseph Shields's final content, authorship, funding, competing-interest and release declarations remain for confirmation. External peer review and local-PC reproduction have not been obtained in this work session.


## References

- **will2008** — Clifford M. Will. **Testing the general relativistic “no-hair” theorems using the galactic center black hole Sgr A***. *The Astrophysical Journal Letters*. 674, L25-L28. 2008. [DOI](https://doi.org/10.1086/528847).
^ref-will2008
- **delsarte1977** — Philippe Delsarte, Jean-Marie Goethals, Johan Jacob Seidel. **Spherical codes and designs**. *Geometriae Dedicata*. 6, (3), 363-388. 1977. [DOI](https://doi.org/10.1007/BF03187604).
^ref-delsarte1977
- **haines2025** — Linda M. Haines. **Optimal designs for spherical harmonic regression**. *Statistical Papers*. 66. 2025. [DOI](https://doi.org/10.1007/s00362-024-01630-5).
^ref-haines2025
- **kutyniok2009** — Gitta Kutyniok, Ali Pezeshki, Robert Calderbank, Taotao Liu. **Robust dimension reduction, fusion frames, and Grassmannian packings**. *Applied and Computational Harmonic Analysis*. 26, (1), 64-76. 2009. [DOI](https://doi.org/10.1016/j.acha.2008.03.001).
^ref-kutyniok2009
- **iorio2024** — Lorenzo Iorio. **Using the difference of the inclinations of a pair of counter-orbiting satellites to measure the Lense–Thirring effect**. *Universe*. 10, (12). 2024. [DOI](https://doi.org/10.3390/universe10120447).
^ref-iorio2024
- **boyd2004** — Stephen Boyd, Lieven Vandenberghe. **Convex optimization**. *Cambridge University Press*. 2004. [DOI](https://doi.org/10.1017/CBO9780511804441).
^ref-boyd2004
- **shieldsPass07** — Joseph Shields. **One source, several gravitational readings**. 2026.
^ref-shieldsPass07
---

**Related notes:** [[PUB06 - Verification Supplement]] · [[00 - Papers Index]]
