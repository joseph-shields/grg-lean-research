---
title: "Positive Source-Pair Preparations for Separating Screened Field Responses"
paper_id: PUB04
author: Joseph Shields
version: "0.1g-working"
date: 2026-10-20
content_type: scientific-manuscript
status: proof-aligned-working-draft
reading_edition: proof-package-working-copy
tags: [continuance, scientific-paper, pub04]
---

# Positive Source-Pair Preparations for Separating Screened Field Responses

*Fixed Marginals, Sharp Contrast and Finite-Source Range Recovery*

> [!info] Proof and status
> [[PUB04 - Proof Package|Result map, readable proofs and current verification]] · [[PUB04 - Verification Supplement|Verification Supplement]]

## Abstract
A joint source preparation can alter an interaction while leaving the distribution of either source unchanged. The construction uses that freedom to separate spectral sectors of a fixed linear field response. Orthogonal projectors give two nonnegative, uniform-marginal preparations whose mean difference isolates one sector. For a finite response table, the analysis determines the largest possible two-preparation contrast and constructs its extremizers from the positive and negative parts of the inverse row. On the 240-root $E_8$ graph, five relation classes recover the common response and four screened sectors. Their sharp contrast coefficients are $240/29$, $40/3$, $80$ and $30$, compared with coefficient two in the symmetric projector construction. The underlying gauge model is Abelian; the root system supplies its internal graph, not an exceptional Lie gauge symmetry. Finite defect-localized sources preserve sector separation, and fixed compact spherical source profiles change only the amplitudes of the exterior exponentials. Their assigned inverse ranges can therefore be recovered without knowing those amplitudes. The derivation establishes class-allocation variance formulas, a preparation-leakage bound, a relative-error rate bound and two common-law residuals. The result is a theoretical preparation and inference protocol, with exact finite certificates and reproducible model checks; it does not establish that the required internal source control is available in ordinary matter.

## Source preparations and field response

Choose the internal label of each of two sources uniformly. This does not determine how the labels are paired. Independent choices and a shared random label give the same distribution at either source, but generally different average interactions. The retained joint preparation can therefore serve as a control variable without changing either marginal source distribution.

The task here is more selective than detecting that difference. The question is whether two allowed preparations can cancel the common response and every unwanted screened sector, leaving one assigned sector in their difference. The field equation and its parameters are held fixed. Only the joint preparation changes.

One example is especially simple. In the graph model below, pair labels according to their inner product. Preparation $+$ uses the same label with probability $1/3$ and inner product $-1$ with probability $2/3$. Preparation $-$ uses inner product $1$ with probability $2/3$ and opposite labels with probability $1/3$. Both individual labels remain uniform. Their normalized responses are 

$$
\begin{aligned}
 \overline Y_+&=1+15F_{48}+40F_{58}+24F_{60},\\
 \overline Y_-&=1+15F_{48}-40F_{58}+24F_{60}.
\end{aligned}
$$
^eq-opening

 Thus their difference is exactly $80F_{58}$. The other sectors remain in the field and can remain in each trial; they cancel in the chosen comparison. The proof establishes that 80 is the largest coefficient achievable by two normalized preparations that isolate this sector uniformly over the admitted response table.

![[Figures/PUB04-positive_preparations.png]]

*Figure caption:* Two nonnegative preparations isolating sector 58. Choose the first label uniformly, then the second uniformly within the selected relation class. Both marginals are uniform over 240 labels. Bars are exact class probabilities, not observed frequencies. The two ensembles have disjoint class support and attain the sharp contrast in [[#Theorem 5.1 — Largest cancelling contrast|Theorem 5.1 — Largest cancelling contrast]].


### Mathematical setting and contribution

Fixed-marginal distributions expanded in orthogonal functions have a classical history in Lancaster's work; a contemporary formulation explicitly treats positivity of such expansions [[#^ref-lancaster1958|Lancaster (1958)]]; [[#^ref-szablowski2022|Szabłowski (2022)]]. The present finite projector construction belongs to that tradition. The change between relation classes and spectral projectors is the standard Bose--Mesner change of basis [[#^ref-godsil2010|Godsil (2010), Sections 1.3--1.5 and 3.1--3.2]]. Contrast optimization is a signed-measure problem, and the allocation result is a finite linear-design calculation in the setting of classical $c$-optimality [[#^ref-elfving1952|Elfving (1952)]]; [[#^ref-dette2009|Dette (2009)]]. These antecedents are not being claimed as new inventions.

Graph-indexed Abelian fields with Laplacian mass matrices also precede this work [[#^ref-kan2005|Kan (2005), Section III]]. The particular source model, finite pinning and exterior range laws were developed in earlier project manuscripts [[#^ref-shieldsSource|Shields (2026)]]; [[#^ref-shieldsStability|Shields (2026)]]. An intermediate note gave balanced pair filters and a five-class inverse [[#^ref-shieldsPass04|Shields (2026)]]. Here those constructions are assembled into one self-contained protocol and extended to the sharp contrast limit, its relation to allocation variance, and deterministic error controls. The contribution is this constrained construction and its consequences, not a new field equation or a claim of first priority for spectral projection.

## Field-response model
Let $L$ be the real symmetric Laplacian of a connected graph on $N$ internal labels. Its orthogonal spectral projectors are $P_\lambda$, with 

$$
LP_\lambda=\lambda P_\lambda,\quad
 P_\lambda P_\rho=\delta_{\lambda\rho}P_\lambda,\quad
 \sum_\lambda P_\lambda=I,\quad P_0=\frac{\mathbf{1}\mathbf{1}^T}{N}.\tag{2}
$$
^eq-projectors

 The spatial coordinate is in ordinary three-dimensional Euclidean space. Internal graph labels are not extra spatial positions.

The adopted static linear sector is 

$$
\bigl[-Z\nabla^2+\mu^2L\bigr]\Phi=j,\qquad Z=I+\eta L,
 \quad \mu>0,\quad \eta\geq0.\tag{3}
$$
^eq-field

 The vector $\Phi$ has $N$ field components, $j$ is their prescribed source, $\eta$ and $L$ are dimensionless, and $\mu$ has units of inverse length. For ordinary sources and fields whose action and first two variation terms are integrable, stationarity under smooth compactly supported variations gives the weak form of [[#^eq-field|Eq. (3)]] by varying the quadratic functional 

$$
\frac12\int\left[\sum_{a=1}^3(\partial_a\Phi)^TZ(\partial_a\Phi)
           +\mu^2\Phi^TL\Phi-2j^T\Phi\right]d^3x.\tag{4}
$$
^eq-energy

 When the field-equation residual is continuous, the weak equation holds pointwise. The singular point-source Green matrix below is instead treated distributionally; no finite value of this action is asserted for that singular field. For the gauge interpretation it is the static conserved-current sector of the specified Abelian model. No loop correction, radiation process or dynamical source backreaction is computed here.

#### Proposition 2.1 — Spectral Green function
The following matrix is a distributional point Green matrix of [[#^eq-field|Eq. (3)]] and decays at spatial infinity:

$$
K(R)=P_0+\sum_{\lambda>0}f_\lambda(R)P_\lambda,\qquad
 f_\lambda(R)=\frac{e^{-\kappa_\lambda R}}{1+\eta\lambda},\qquad
 \kappa_\lambda^2=\frac{\mu^2\lambda}{1+\eta\lambda}.\tag{5}
$$
^eq-kernel

Write $G(x)=K(|x|)/(4\pi|x|)$ away from the source. It is unique among competing point Green kernels $H=G+D$ satisfying the same distributional point-source equation, where $D$ extends to a globally continuous real matrix field on $\mathbb R^3$ and $D(x)\to0$ as $|x|\to\infty$. Thus $D(x)=0$ at every spatial point, and the chosen kernels agree pointwise away from the source.

**Proof.** Applying $P_\lambda$ reduces the operator to $(1+\eta\lambda)(-\nabla^2+\kappa_\lambda^2)$ on that eigenspace. Away from the origin, $e^{-\kappa R}/R$ solves the radial equation. Its small-sphere flux fixes the delta normalization $4\pi$. The zero level has $\kappa=0$. Summing the orthogonal sectors gives the stated Green matrix. For a smooth compactly supported spatial test, integration over punctured balls and the shrinking-sphere limit give $(-Z\nabla^2+\mu^2L)G=I\delta_0$ in distributions, including the zero sector.

If $H=G+D$ has the same point source, subtraction gives a zero-source weak equation for $D$. Continuity and decay make every entry of $D$ bounded, so this equation also holds for its associated tempered distribution. In each positive graph sector, the Fourier multiplier $(1+\eta\lambda)|\xi|^2+\mu^2\lambda$ is strictly positive. Its reciprocal preserves Schwartz tests, so that sector is zero as a distribution; continuity makes it zero at every point.

In the zero sector, each projected entry $u$ is continuous, decays at infinity and satisfies $\int u\,\Delta\varphi=0$ for every Schwartz test $\varphi$. Convolve $u$ with a normalized smooth compact bump $\rho_\varepsilon$. The convolution $u_\varepsilon$ is $C^2$, still decays, and tends pointwise to $u$ as the bump shrinks. Differentiating the compact convolution twice and testing the weak equation with $y\mapsto\rho_\varepsilon(x-y)$ gives $\Delta u_\varepsilon(x)=0$. The closed-ball maximum principle applied to its real and imaginary parts gives $u_\varepsilon=0$. Pointwise recovery yields $u=0$; projector completeness then gives $D=0$.

**Integrable competitor class.** There is a second precise uniqueness statement with a different equality conclusion. Let $H=G+D$ have the same distributional point-source identity on every real smooth compactly supported spatial test, and suppose each entry of the real matrix field $D$ belongs to $L^1(\mathbb R^3)$. Then $D=0$ almost everywhere, so $H$ and $G$ are the same distribution and agree almost everywhere as locally integrable kernels. No smoothness of $D$ is required. Projecting its homogeneous weak equation eliminates the four screened sectors. In the zero sector, the $L^1$ Fourier transform is continuous; its product with squared frequency vanishes as a distribution, hence everywhere. Continuity at zero and Fourier injectivity eliminate that sector too. A distributional equation cannot select values on a null set, so this statement does not assert pointwise equality of arbitrary $L^1$ representatives.

Normalize the interaction of vertex preparations $i,j$ as 

$$
V_{ij}(R)=\frac{\mathcal{C}}{R}Y_{ij}(R),\qquad
 Y_{ij}(R)=NK_{ij}(R).\tag{6}
$$
^eq-potential

 The fixed nonzero constant $\mathcal{C}$ contains the charge and energy--length normalization. It is not a fitted graph coefficient. The same $\mathcal{C}$ is used for every class and separation. In the physical electrostatic convention it can be $Q_1Q_2\alpha\hbar c$, but no particular charge calibration is needed for the normalized results below.

A preparation is a nonnegative joint distribution $\Pi_{ij}$ with 

$$
\sum_j\Pi_{ij}=\frac1N,\qquad \sum_i\Pi_{ij}=\frac1N.\tag{7}
$$
^eq-marginals

 Its mean is $\overline Y_\Pi=\sum_{ij}\Pi_{ij}Y_{ij}$. These are classical mixtures of separately repeated two-source trials. They are not simultaneous many-source configurations, and no quantum entanglement between source labels is required by the construction.

## A nonnegative projector preparation
Suppose a nonzero projector $P_l$ satisfies $P_l\mathbf{1}=0$ and has constant diagonal $d_l/N$, where $d_l=\operatorname{tr} P_l$ is its rank. These conditions hold in the graph used below.

#### Theorem 3.1 — Balanced fixed-marginal sector filter
The two distributions 

$$
\Pi^{l,\pm}_{ij}=\frac1{N^2}\pm\frac{(P_l)_{ij}}{Nd_l}\tag{8}
$$
^eq-balanced

 are nonnegative, normalized and satisfy [[#^eq-marginals|Eq. (7)]]. For any real coefficient kernel $K=\sum_\lambda F_\lambda P_\lambda$, 

$$
\overline Y_{l,\pm}=F_0\pm F_l,\qquad
 \frac{\overline Y_{l,+}-\overline Y_{l,-}}2=F_l.\tag{9}
$$
^eq-balancedresponse

 Within the symmetric family $N^{-2}\pm bP_l/(Nd_l)$, the largest allowed $b\geq0$ is one.

**Proof.** Positive semidefiniteness gives $|(P_l)_{ij}|\leq\sqrt{(P_l)_{ii}(P_l)_{jj}}=d_l/N$, so both entries in [[#^eq-balanced|Eq. (8)]] are nonnegative. The zero row and column sums of $P_l$ give the marginals. For the mean, the uniform term selects $F_0$, while symmetry and orthogonality give 

$$
\frac1{d_l}\sum_{ij}(P_l)_{ij}K_{ij}
 =\frac1{d_l}\operatorname{tr}(P_lK)=F_l.
$$

 At a diagonal entry the minus distribution in the enlarged family is $(1-b)/N^2$, ruling out $b>1$.

The plus and minus signs label ordinary probability distributions, not negative probabilities or a reversal of the electric charge. The result selects an entire spectral eigenspace. It does not distinguish its individual degenerate basis vectors.

Constant diagonal simplifies the normalization; it is not essential for existence. If a real symmetric projector has $P\mathbf{1}=0$ and maximum diagonal $m_P$, then $N^{-2}\pm\varepsilon P/N$ is feasible for $0\leq\varepsilon\leq1/(Nm_P)$. Its difference is $2\varepsilon\operatorname{tr}(P)F_P$. This follows from the same entry bound. The subsequent sharp design uses additional finite response structure.

## Five relation classes on the root graph
Use the 240 vectors of squared norm two in the $E_8$ root system: 112 permutations of $(\pm1,\pm1,0,\ldots,0)$ and 128 half-integer sign vectors with an even number of minus signs [[#^ref-aimE8|American Institute of Mathematics]]. Join two labels when their inner product is one. Every vertex has 56 neighbours. The Laplacian and its ranks are 

$$
L=56I-A_1,\quad
 \lambda=(0,28,48,58,60),\quad d=(1,8,35,112,84).\tag{10}
$$
^eq-e8spectrum

 This is an $E_8$-indexed $\mathfrak u(1)^{240}$ model, not a gauge theory with Lie algebra $\mathfrak e_8$.

Pairs have five possible inner products $s=(2,1,0,-1,-2)$, with populations $n_s=(1,56,126,56,1)$ from each fixed first vertex. Let $w_s=n_s/N$ and let $c_\lambda(s)=N(P_\lambda)_{ij}$ for a pair in relation $s$. The exact coefficients are listed in 1.


| Level $\lambda$ | Rank $d_\lambda$ | $2$ | $1$ | $0$ | $-1$ | $-2$ |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 1 | 1 | 1 | 1 |
| 28 | 8 | 8 | 4 | 0 | -4 | -8 |
| 48 | 35 | 35 | 5 | -5 | 5 | 35 |
| 58 | 112 | 112 | -4 | 0 | 4 | -112 |
| 60 | 84 | 84 | -6 | 4 | -6 | 84 |
| Class population $n_s$ |  | 1 | 56 | 126 | 56 | 1 |

  : Spectral coefficients for the five root relations. The table is reconstructed from all 240 doubled-coordinate roots using [[#^eq-projectorpoly|Eq. (11)]]; no coefficients are fitted.

The complete machine-readable table is supplied. Exact finite certificates verify 

$$
P_\lambda=\prod_{\rho\ne\lambda}\frac{L-\rho I}{\lambda-\rho},
 \qquad \sum_s w_s c_\lambda(s)c_\rho(s)=d_\lambda\delta_{\lambda\rho}.\tag{11}
$$
^eq-projectorpoly

 The identities $LP_\lambda=\lambda P_\lambda$, pairwise orthogonality and completeness certify the stated spectrum, rather than assuming it from a floating-point eigensolver. The five class matrices form the corresponding real commutative association algebra. The orthogonality is the standard relation between its two bases [[#^ref-godsil2010|Godsil (2010), Theorem 3.2.1]].

#### Proposition 4.1 — Class preparation and exact inverse
For every probability vector $p_s$, the joint distribution 

$$
\Pi_{ij}=\frac{p_{s(i,j)}}{Nn_{s(i,j)}}\tag{12}
$$
^eq-classprep

 has uniform marginals. If $Y_s=\sum_\lambda c_\lambda(s)F_\lambda$ are the five class means, their coefficients are recovered by 

$$
F_l=\sum_s a_l(s)Y_s,\qquad
 a_l(s)=\frac{w_sc_l(s)}{d_l}.\tag{13}
$$
^eq-inverse

 With $x_s=\sqrt{w_s}Y_s$ and $z_l=\sqrt{d_l}F_l$, this inverse is an orthogonal transform with entries $O_{ls}=\sqrt{w_s/d_l}\,c_l(s)$.

**Proof.** Each row and each column contains $n_s$ members of class $s$, so [[#^eq-classprep|Eq. (12)]] sums to $1/N$ in either direction. Substituting $Y_s$ in [[#^eq-inverse|Eq. (13)]] and using [[#^eq-projectorpoly|Eq. (11)]] yields $F_l$. The same identity gives $OO^T=I$.

The condition number is one in the declared weighted coordinates, not for every physical noise model. Removing a class destroys recovery of five arbitrary coefficients from four class means. Additional constraints, such as a known $F_0$, define a narrower task and must be stated separately.

#### Proposition 4.2 — Individually pure preparations
A class mixture with coefficient vector $F_0+\gamma F_l$ has the unique class probabilities 

$$
p_s=w_s\left(1+\frac{\gamma c_l(s)}{d_l}\right).\tag{14}
$$
^eq-pureprob

 For the table above it is feasible precisely when 

$$
-1\leq\gamma\leq-\frac{d_l}{\min_s c_l(s)}.\tag{15}
$$
^eq-pureinterval

 The four intervals are $[-1,1]$, $[-1,7]$, $[-1,1]$ and $[-1,14]$.

**Proof.** Invert the class coefficient matrix using [[#^eq-projectorpoly|Eq. (11)]]. Nonnegativity of every term in [[#^eq-pureprob|Eq. (14)]] is necessary and sufficient. The largest table entry is $d_l$, reached on the same-label class; the smallest entry is negative. These give the two endpoints, and all other entries give weaker inequalities.

This separates two design restrictions. Balanced pairs place their responses symmetrically about $F_0$. Individually pure pairs need not be symmetric. The strongest difference filter need not require either preparation to be individually pure at all.

## The sharp two-preparation contrast
The next theorem uses only an invertible class-response table with a common constant row, not a special root drawing. It is stated in the notation of [[#^eq-inverse|Eq. (13)]].

#### Theorem 5.1 — Largest cancelling contrast
Fix $l>0$. Suppose two normalized nonnegative class mixtures satisfy 

$$
\sum_s(p_s^+-p_s^-)Y_s=D_lF_l
 \quad\text{for every coefficient vector }(F_0,\ldots,F_4),
 \qquad D_l>0.\tag{16}
$$
^eq-contrasttask

 Then 

$$
D_l\leq D_l^{\max}:=\frac{2}{\sum_s|a_l(s)|}.\tag{17}
$$
^eq-Dmax

 Equality is attained by 

$$
p_s^+=\frac{[a_l(s)]_+}{A_l},\qquad
 p_s^-=\frac{[-a_l(s)]_+}{A_l},\qquad
 A_l=\frac12\sum_s|a_l(s)|.\tag{18}
$$
^eq-optimalp

 These extremal class distributions are unique and have disjoint support. They lift to uniform-marginal joint preparations by [[#^eq-classprep|Eq. (12)]]. The bound also applies to arbitrary, not necessarily class-uniform, joint preparations whose response is given by this same table.

**Proof.** The inverse row in [[#^eq-inverse|Eq. (13)]] is unique, so [[#^eq-contrasttask|Eq. (16)]] forces $p^+-p^-=D_la_l$. Its sum is zero, because the common-mode coefficient vanishes; equivalently $\sum_s a_l(s)=0$. Any two probability vectors have $\ell^1$ distance at most two. Therefore $D_l\sum_s|a_l(s)|\leq2$.

The positive and negative parts of $a_l$ have equal nonzero mass $A_l$. Normalizing each gives [[#^eq-optimalp|Eq. (18)]], whose difference is $a_l/A_l$ and hence attains [[#^eq-Dmax|Eq. (17)]]. At equality, the two probabilities have no common mass; otherwise their $\ell^1$ distance would be below two. Their difference then fixes both separately.

Finally, any joint distribution has nonnegative relation totals $p_s=\sum_{s(i,j)=s}\Pi_{ij}$. Since the response is constant within each relation, these totals retain its complete mean. They obey the same bound. Conversely, the class lift attains it with uniform marginals. Uniqueness concerns relation totals; distribution within a class may retain further unmeasured freedom.

The proof is a finite total-variation calculation. It does not optimize every conceivable instrument or a preparation that depends on the unknown response. Requiring cancellation for every coefficient vector prevents tuning a cancellation at one selected radius and calling it a sector filter.


| Level | Balanced | Individually pure | Cancelling optimum | Ratio to balanced |
| --- | --- | --- | --- | --- |
| 28 | 2 | 2 | $240/29$ | $120/29$ |
| 48 | 2 | 8 | $40/3$ | $20/3$ |
| 58 | 2 | 2 | 80 | 40 |
| 60 | 2 | 15 | 30 | 15 |

  : Exact contrast coefficients in three nested preparation classes. The balanced choice has difference $2F_l$. The best individually pure choice uses the two endpoints of [[#^eq-pureinterval|Eq. (15)]]. Allowing equal nuisance contributions in the two preparations gives the sharp cancelling optimum.

For the four selected levels, [[#^eq-optimalp|Eq. (18)]] gives 

$$
\begin{aligned}
 p_{28}^+&=(1/29,28/29,0,0,0),& p_{28}^-&=(0,0,0,28/29,1/29),\\
 p_{48}^+&=(1/18,4/9,0,4/9,1/18),&p_{48}^-&=(0,0,1,0,0),\\
 p_{58}^+&=(1/3,0,0,2/3,0),&p_{58}^-&=(0,2/3,0,0,1/3),\\
 p_{60}^+&=(1/8,0,3/4,0,1/8),&p_{60}^-&=(0,1/2,0,1/2,0).
\end{aligned}
$$
^eq-alloptimal

 All weights depend only on the finite response table, not on $R$, $\mu$, $\eta$ or the observed curves. In particular, the level-58 rows of [[#^eq-alloptimal|Eq. (19)]] reproduce [[#^eq-opening|Eq. (1)]]. Its forty-fold contrast gain is not a forty-fold precision claim: the two mixtures can have different label-induced variances and preparation errors.

![[Figures/PUB04-contrast_limits.png]]

*Figure caption:* The sharp contrast depends on what each preparation is required to contain. Values are exact results of thm:balanced,prop:pure,thm:optimal; the field and its source normalization remain fixed. This comparison is not a detector sensitivity forecast.


## Finite sources do not require ideal point labels
A stationary internal source should be specified dynamically rather than declared to be an isolated root label. The inherited matter model uses a single retaining defect in a homogeneous hopping operator [[#^ref-shieldsSource|Shields (2026), Section "A stationary localized source from one defect"]]. Its relevant profile has a compact expression.

For $a>0$, let $G_a=(L+aI)^{-1}$. A wavefunction proportional to $G_ae_i$ is an eigenstate of 

$$
L-\Delta_a e_ie_i^T,\qquad \Delta_a=1/(G_a)_{ii},\tag{20}
$$
^eq-defect

 with eigenvalue $-a$: multiply by $G_ae_i$ and use $(L+aI)G_ae_i=e_i$. The source probability profile is the squared wavefunction, not the resolvent itself.

#### Proposition 6.1 — Spectral preservation under finite pinning
For the specified root graph, define 

$$
Q_a=\frac{G_a\circ G_a}{D_a},\qquad
 D_a=(G_a^2)_{ii}=\frac1N\sum_\lambda\frac{d_\lambda}{(\lambda+a)^2}.\tag{21}
$$
^eq-Qa

 Then $Q_a$ is symmetric, positive entrywise, doubly stochastic and positive definite. It belongs to the class algebra and has the expansion 

$$
Q_a=\sum_\lambda h_\lambda(a)P_\lambda,\qquad
 h_0=1,\qquad 0<h_\lambda(a)<1\quad(\lambda>0).\tag{22}
$$
^eq-pinexp

 Replacing the two vertex sources by fixed profiles of depths $a,b$ changes $K$ to $Q_aKQ_b$. Every filter above still isolates the assigned sector, now with coefficient $h_l(a)h_l(b)f_l(R)$.

**Proof.** For a connected 56-regular graph, $G_a=(a+56)^{-1}\sum_{m\geq0}[A_1/(a+56)]^m$, so all its entries are positive. Its symmetric square is positive entrywise. The diagonal of $G_a^2$ is constant by the spectral expansion; dividing by it normalizes each row sum of $G_a\circ G_a$. Symmetry gives column normalization.

For $v\ne0$ and its diagonal matrix $D_v$, 

$$
v^T(G_a\circ G_a)v
 =\operatorname{tr}(G_aD_vG_aD_v)
 =\left\lVert G_a^{1/2}D_vG_a^{1/2}\right\rVert_F^2>0.
$$

 The strict inequality follows from invertibility of $G_a^{1/2}$. Each entry of $G_a$ depends only on the root relation; its entrywise square does too, and hence lies in the five-dimensional class algebra. Positive definiteness makes all its eigenvalues positive. A positive stochastic matrix has only one unit eigenvalue and all remaining eigenvalues of magnitude less than one, proving [[#^eq-pinexp|Eq. (22)]]. Multiplying its spectral expansion on the two sides of $K$ proves the filtered response.

As $a\to0$, the profile tends to $\mathbf{1}\mathbf{1}^T/N$ and all screened elastic responses disappear. As $a\to\infty$, it tends to the vertex preparation. At every finite positive depth the four amplitudes remain nonzero. The source action's positive-mass, maintenance and backreaction conditions are not inferred from this matrix identity; they remain requirements of its physical realization.

### Spatial size and exterior propagation

Let $\rho_A,\rho_B$ be normalized, nonnegative, spherically symmetric spatial source densities, with compact supports of radii $b_A,b_B$. Their shapes are fixed and factor from the internal label preparation. Work at separations $R>b_A+b_B$.

#### Theorem 6.2 — Fixed finite-source range preservation
For fixed pinning depths and spatial profiles, the normalized filtered potential satisfies 

$$
\frac{R}{\mathcal{C} D_l}(\overline V_+-\overline V_-)
 =F_l(R)=\mathcal A_l e^{-\kappa_lR},\qquad \mathcal A_l>0,\tag{23}
$$
^eq-finitesignal

 where $D_l$ is the preparation contrast, and 

$$
\begin{aligned}
 \mathcal A_l&=\frac{h_l(a)h_l(b)}{1+\eta l}
             H_{\rho_A}(\kappa_l)H_{\rho_B}(\kappa_l),\\
 H_\rho(\kappa)&=\int \rho(\mathbf r)
             \frac{\sinh(\kappa|\mathbf r|)}{\kappa|\mathbf r|}\,d^3r.
 
\end{aligned}
$$
^eq-amp
^eq-formfactor

 The inverse range is unchanged by those fixed, potentially unknown amplitudes.

**Proof.** For $R>r$, substitute $u=\cos\theta$ and then $d=\sqrt{R^2+r^2-2Rru}$ to obtain 

$$
\frac12\int_{-1}^1\frac{e^{-\kappa\sqrt{R^2+r^2-2Rru}}}
 {\sqrt{R^2+r^2-2Rru}}du
 =\frac{e^{-\kappa R}}R\frac{\sinh(\kappa r)}{\kappa r}.\tag{26}
$$
^eq-angular

 Radial integration gives one form factor. Non-overlap permits the same exterior average about the second centre, giving their product. Positivity and normalization give $H_\rho>0$ and $H_\rho(0)=1$. The internal profile is diagonal in the same spectral basis by [[#Proposition 6.1 — Spectral preservation under finite pinning|Proposition 6.1 — Spectral preservation under finite pinning]], so the class inverse and contrast still remove every other sector.

The two-distance identity is consequently 

$$
\kappa_l=\frac{\log F_l(R_1)-\log F_l(R_2)}{R_2-R_1},\qquad R_2>R_1.\tag{27}
$$
^eq-rate

 One must first remove the geometric factor $1/R$. Taking the slope of $\log|V_+-V_-|$ without that normalization adds a spurious contribution. A common unknown multiplicative calibration can cancel as well, but separate uncalibrated gains at the two radii cannot.

#### Corollary 6.3 — Deterministic two-distance error bound
If measured normalized signals satisfy $\widehat F_i=F_i(1+e_i)$ with $|e_i|\leq\delta_i<1$, at exact specified $R_1<R_2$, then 

$$
|\widehat\kappa_l-\kappa_l|\leq
 \frac{1}{R_2-R_1}\max\left\{
 \log\frac{1+\delta_2}{1-\delta_1},\,
 \log\frac{1+\delta_1}{1-\delta_2}\right\}.\tag{28}
$$
^eq-ratebound

 The endpoint sign choices attain the two one-sided limits.

**Proof.** The error is $[\log(1+e_1)-\log(1+e_2)]/(R_2-R_1)$. Monotonicity of the logarithm gives its extrema at opposite endpoints of the two allowed intervals.

This bound assumes positive signals and does not control a logarithm of a noise-dominated or sign-changing estimate. Distance uncertainty, correlations and exposure normalization need their own error model. Multiple separations and a likelihood on the native measurements are preferable for a real experiment.

![[Figures/PUB04-isolated_modes.png]]

*Figure caption:* Four isolated responses calculated from the positive class preparations, with $\mu=1$, $\eta=1/20$, pinning depths $a=b=10$ and two uniform balls of radius 0.05. Distances use one model length unit. Straight semilogarithmic trends express the retained single exponential; closely spaced rates are assigned by preparation, not identified by sorting a mixed fit. Curves are theoretical outputs, not measurements.


## Contrast, randomization and measurement variance
A larger mean difference need not yield the same multiplicative improvement in precision. A randomly mixed ensemble samples different class means, producing variation even before instrumental noise is included. For $n$ independent trials in each sign, 

$$
\operatorname{Var}(\widehat F_l)=\frac{\operatorname{Var}(Y_+)+\operatorname{Var}(Y_-)}{D_l^2n}.\tag{29}
$$
^eq-randomvar

 With the total trial count $M=2n$, its coefficient is $2[\operatorname{Var}(Y_+)+\operatorname{Var}(Y_-)]/D_l^2$. This is a variance of a linear mean estimator; it is not an uncertainty on the fitted inverse range.

An alternative is to retain the class label and estimate each class mean separately. Let the single-trial instrumental variances be $\sigma_s^2>0$. Class identity is fixed within a stratum, so there is no extra variance from randomly changing the class inside that mean.

#### Theorem 7.1 — Allocation for one sector and for all sectors
For independent class means based on $m_s$ trials, the unique linear estimator unbiased for every coefficient vector is [[#^eq-inverse|Eq. (13)]]. Its variance is 

$$
\operatorname{Var}(\widehat F_l)=\sum_s\frac{a_l(s)^2\sigma_s^2}{m_s}.\tag{30}
$$
^eq-classvar

 Under a continuous total allocation $\sum_s m_s=M$, its minimum and attaining fractions are 

$$
\operatorname{Var}_{\min}=\frac{(\sum_s|a_l(s)|\sigma_s)^2}{M},\qquad
 \frac{m_s}{M}=\frac{|a_l(s)|\sigma_s}{\sum_t|a_l(t)|\sigma_t}.\tag{31}
$$
^eq-allocation

 Zero coefficients need no trials for that one target. If $\sigma_s=\sigma$, then $\operatorname{Var}_{\min}=4\sigma^2/[M(D_l^{\max})^2]$. Alternatively, population allocation $m_s=Mw_s$ under equal single-trial variance gives 

$$
\operatorname{Cov}(\widehat F_l,\widehat F_k)=\frac{\sigma^2}{Md_l}\delta_{lk}.\tag{32}
$$
^eq-balancedcov


**Proof.** Unbiasedness for all coefficients fixes the inverse row because the response table is nonsingular. Independence gives [[#^eq-classvar|Eq. (30)]]. Cauchy--Schwarz gives 

$$
\left(\sum_s|a_l(s)|\sigma_s\right)^2
 \leq\left(\sum_s\frac{a_l(s)^2\sigma_s^2}{m_s}\right)\sum_s m_s,
$$

 with equality at the displayed allocation. The common-variance identity uses [[#^eq-Dmax|Eq. (17)]]. For population allocation, substitute $a_l=w_sc_l/d_l$ and use the orthogonality in [[#^eq-projectorpoly|Eq. (11)]].

The continuous allocation is an exact optimum of this variance expression, not a promise about integer trial counts. Rounding must retain nonzero allocation to required classes and its variance must be recomputed. The known-variance calculation is a finite special case of optimal linear-design reasoning; it does not invoke the more general parameter-dependent variance conclusions of [[#^ref-dette2009|Dette (2009)]].

For the finite-source example at $R=0.2$, random label mixing alone gives variance coefficients $M\operatorname{Var}(\widehat F_{58})$ of approximately $2.23165$ for the balanced pair and $0.0371905$ for the optimal cancelling pair. These are calculated variances under equal sign counts, with no instrumental noise. Their ratio is about sixty, not $40^2$. Controlled class stratification addresses the label-mixing component, but its remaining accuracy depends on the actual readout variances.

## What preparation errors change
Uniform marginals do not certify that the required correlations were prepared. Let the actual class probabilities be $\widetilde p^\pm=p^\pm+e^\pm$, still normalized and nonnegative. For a design of contrast $D_l$, 

$$
\widehat F_l-F_l=\frac{(e^+-e^-)^TY}{D_l}.\tag{33}
$$
^eq-leakage

 The error can carry other screened sectors even though the common mode cancels exactly.

#### Proposition 8.1 — Preparation-leakage bound
At a fixed separation, let $\epsilon_\pm=\operatorname{TV}(\widetilde p^\pm,p^\pm)=\tfrac12\left\lVert e^\pm\right\rVert_1$. Then 

$$
|\widehat F_l-F_l|\leq
 \frac{\epsilon_++\epsilon_-}{D_l}
 \left(\max_sY_s-\min_sY_s\right).\tag{34}
$$
^eq-tvbound


**Proof.** A zero-sum signed vector $e$ has equal positive and negative mass $\left\lVert e\right\rVert_1/2$. Therefore $|e^TY|\leq\operatorname{TV}(e)\,[\max Y-\min Y]$. Apply that bound to $e^+$ and $e^-$ and divide by $D_l$.

The right side uses the actual or independently bounded class-response range; it is not a universal error constant. A calibrated mixing matrix may be inverted when identifiable. Its entries cannot be adjusted independently at each separation merely to enforce the expected rates.

### Fixed profiles and linear readouts are essential

Changing the source pinning, source size or class-dependent spatial profile during a scan creates an $R$-dependent amplitude. Then $-\partial_R\log F_l$ includes the extra term $-\partial_R\log\mathcal A_l(R)$. The same field can appear to change its interaction range. The supplement supplies an explicit pinning-drift example.

Differentiation and other linear readouts commute with a fixed class filter. For the radial force $-dV/dR$, normalization by $R^2/\mathcal{C}$ replaces the isolated potential coefficient by $F_l(R)(1+\kappa_lR)$. For a quasistatic phase difference at fixed dwell time $T$, the isolated contribution is 

$$
-\frac{\mathcal{C} T}{\hbar}
 \left[\frac{F_l(R_1)}{R_1}-\frac{F_l(R_2)}{R_2}\right].\tag{35}
$$
^eq-phase

 This uses an unwrapped, calibrated class phase or its underlying linear potential response. In general $\mathbb{E}[\cos\phi]\ne\cos\mathbb{E}[\phi]$. A signed combination of raw fringe intensities is not the same observable as a signed combination of phases; a full count likelihood must keep the class labels and apparatus terms. These measurement conditions are inherited from the specified source experiment [[#^ref-shieldsSource|Shields (2026)]].

## One interaction law across the recovered ranges
After assigning the levels by their preparations, set $x_l=\kappa_l^{-2}$. The kinetic family in [[#^eq-field|Eq. (3)]] requires 

$$
x_l=\frac\eta{\mu^2}+\frac{1}{\mu^2l}.\tag{36}
$$
^eq-rangelaw

 Two distinct assigned levels determine its slope and intercept; the remaining levels test them rather than receiving separate fitted propagation laws.

#### Proposition 9.1 — Range residuals and a specified kinetic extension
For [[#^eq-rangelaw|Eq. (36)]], 

$$
\begin{pmatrix}\mathcal R_1\\\mathcal R_2\end{pmatrix}
 =\begin{pmatrix}7&-36&29&0\\0&4&-29&25\end{pmatrix}
 \begin{pmatrix}x_{28}\\x_{48}\\x_{58}\\x_{60}\end{pmatrix}=0.\tag{37}
$$
^eq-nulls

 For $Z=I+\eta L+\zeta L^2$, with positive eigenvalues, the same vector becomes 

$$
(\mathcal R_1,\mathcal R_2)=\frac\zeta{\mu^2}(150,10).\tag{38}
$$
^eq-mutation


**Proof.** The two rows in [[#^eq-nulls|Eq. (37)]] annihilate the constant vector and the vector with components $1/l$. In the extended family $x_l=(\eta+l^{-1}+\zeta l)/\mu^2$; multiplying the level vector gives $(150,10)^T$.

This is the division-free form of the inherited squared-range difference ratios $29/7$ and $25/4$ [[#^ref-shieldsSource|Shields (2026)]]. If $\Sigma_x$ is the covariance of the four inferred squared ranges, the residual covariance is $A\Sigma_xA^T$ for the displayed matrix $A$. A nonzero vector in the direction of [[#^eq-mutation|Eq. (38)]] is consistent with that extension, not a unique diagnosis of it. Source drift or other model errors can imitate it. Passing the nulls does not identify a unique graph among all possible response models.

## Calculated verification and physical endpoint
The source package reconstructs the 240 roots, integer Laplacian and scaled spectral projectors. It verifies all 57,600 ordered pairs and all 25 projector products in exact integer arithmetic. For the eight balanced and eight extremal joint preparations, nonnegativity and marginal checks cover each $240\times240$ entry. Independent linear programs reproduce the four sharp contrast values.

The dedicated suite has 32 named methods, each executed in normal and optimized Python. It includes 225 exact targets from general invertible response tables, 200 coefficient reconstructions, 144 finite-source two-distance recoveries, 600 rate-error endpoint checks, 200 leakage-bound cases, 300 allocation checks and 30,000 synthetic Gaussian batches for a covariance control. The maximum relative inverse-range residual in the stated noiseless recovery sweep is approximately $6.9\times10^{-15}$; this is numerical agreement, not physical measurement precision. Twenty-one selected unchanged methods from the earlier filtering note were also replayed, with their overlap stated separately. The supplement records a corrected development-test fixture, the precise commands and all execution scopes.

The protocol requires controlled joint internal labels, stable defect depths, fixed factorized spherical source profiles, a calibrated linear readout and sufficient repetitions. Positivity of a preparation distribution proves its mathematical admissibility, not the availability of a source actuator. No experiment with electrons, nuclei or laboratory matter has been performed here. No additional gauge symmetry, microscopic universality or quantum-vacuum stability follows from the filter construction.

Within the declared model, the endpoint is constructive: changing only the relation between the sources can isolate a screened sector; the maximal such contrast is known; fixed finite source effects retain the rate; and the errors that spoil the inference have explicit forms. The remaining physical task is to implement and calibrate that control without silently changing the field or the measurement being tested.

## Reproducibility

The source edition, proof coverage and computational evidence are indexed in [[PUB04 - Proof Package]].

## References

- **godsil2010** — Chris Godsil. **Association schemes**. *University of Waterloo*. 2010. [Source](https://www.math.uwaterloo.ca/~cgodsil/pdfs/assoc2.pdf).
^ref-godsil2010
- **szablowski2022** — Paweł J. Szabłowski. **On positivity of orthogonal series and its applications in probability**. *Positivity*. 26. 2022. [DOI](https://doi.org/10.1007/s11117-022-00883-4).
^ref-szablowski2022
- **lancaster1958** — H. O. Lancaster. **The structure of bivariate distributions**. *The Annals of Mathematical Statistics*. 29, (3), 719-736. 1958. [DOI](https://doi.org/10.1214/aoms/1177706532).
^ref-lancaster1958
- **kan2005** — Nahomi Kan, Kiyoshi Shiraishi. **Divergences in quantum electrodynamics on a graph**. *Journal of Mathematical Physics*. 46. 2005. [DOI](https://doi.org/10.1063/1.2109687).
^ref-kan2005
- **dette2009** — Holger Dette, Tim Holland-Letz. **A geometric characterization of c-optimal designs for heteroscedastic regression**. *The Annals of Statistics*. 37, (6B), 4088-4103. 2009. [DOI](https://doi.org/10.1214/09-AOS708).
^ref-dette2009
- **elfving1952** — G. Elfving. **Optimum allocation in linear regression theory**. *The Annals of Mathematical Statistics*. 23, (2), 255-262. 1952. [DOI](https://doi.org/10.1214/aoms/1177729442).
^ref-elfving1952
- **aimE8** — American Institute of Mathematics. **What is E_8?**. [Source](https://aimath.org/e8/e8.html).
^ref-aimE8
- **shieldsSource** — Joseph Shields. **Source selection and range tests in an E_8-indexed gauge theory**. 2026.
^ref-shieldsSource
- **shieldsStability** — Joseph Shields. **Stability and low-energy signatures of an E_8-indexed abelian gauge theory**. 2026.
^ref-shieldsStability
- **shieldsPass04** — Joseph Shields. **Separating the field modes by retaining the relation between sources**. 2026.
^ref-shieldsPass04
---

**Related notes:** [[PUB04 - Verification Supplement]] · [[00 - Papers Index]]
