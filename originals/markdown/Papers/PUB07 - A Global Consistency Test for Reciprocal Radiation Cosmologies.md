---
title: "A Global Consistency Test for Reciprocal Radiation Cosmologies"
paper_id: PUB07
author: Joseph Shields
version: "1.4.1"
date: 2026-10-05
content_type: scientific-manuscript
status: author-review
tags: [continuance, scientific-paper, pub07]
---

# A Global Consistency Test for Reciprocal Radiation Cosmologies

*Equal Bridge Curvature, a Preserved Cosmological Constant, and the Einstein-Static Threshold*

## Abstract
Within a constant-inversion radiation-FLRW ansatz, equal bridge and physical scalar curvature cannot coexist with a preserved positive cosmological constant and full expanding Big-Bang-to-future-infinity histories. The matching conditions select $m\Lambda=9k^2/4$, while the required global branch exists only for $m\Lambda>9k^2/4$. At the Einstein-static double root, the local reciprocal map exactly exchanges two critical branches: one has a bang but no future infinity; the other has future infinity but no bang. We derive the incompatibility directly, identify its normalization assumptions, and give explicit solutions. The fixed-point relation and radiation branch classification are established ingredients; the result is their conditional compatibility test, not a new static solution or a general prohibition on conformal cyclic cosmology. Tod's alternative normalization preserves the physical constants without equal bridge curvature and admits supercritical branches, demonstrating why that extra prescription is essential. A short matter-content calculation shows that reciprocal dust becomes a cubic Friedmann term rather than dust. The conclusions concern the stated homogeneous classical equations, not an observed crossover or generic field-matching theorem.

## The physical result
A proposed cosmological history must reach the boundary at which its matching rule is applied. Returning the same parameters is not enough. Here one particular matching prescription selects a history that approaches a finite size instead of reaching future infinity. Changing the bridge prescription removes this obstruction without changing the physical cosmological constant.

## Question and established ingredients

An algebraic relation between two metric descriptions need not connect two complete physical histories. This paper tests one such relation in a radiation-filled Friedmann--Lemaître--Robertson--Walker (FLRW) model motivated by conformal cyclic cosmology (CCC). Its question is narrow: can the constant-inversion ansatz preserve a positive cosmological constant, impose equal bridge and old-side scalar curvature, and provide an expanding bang-to-future-infinity history on each side?

The ingredients are not claimed as new. Markwell and Stevens give the matching rule and its same-parameter fixed point [[#^ref-MarkwellStevens2023|Markwell and Stevens(2023), Section 2.2, Eqs. (12)--(14)]]. Friedrich classifies the pure-radiation branches, including the critical double-root case [[#^ref-Friedrich2024|Friedrich(2024), Section 1, Eq. (1.6)]]. The Einstein-static instability and related emergent histories have a classical origin [[#^ref-Eddington1930|Eddington(1930)]]. Tod supplies the alternative parameter-preserving normalization [[#^ref-Tod2015|Tod(2015), Section 3]]. We combine the fixed-point condition with the endpoint requirement and exhibit the resulting incompatibility. No exhaustive novelty or priority claim is made.

Tod defines an aeon by its Big-Bang and future-conformal endpoints, while allowing radiation to be assumed only near future infinity [[#^ref-Tod2015|Tod(2015), Sections 1 and 3]]. Markwell and Stevens also formulate their matching in a bandage region [[#^ref-MarkwellStevens2023|Markwell and Stevens(2023), Sections 1--2]]. We test the exact radiation ansatz when assigned to a whole history, not a merely asymptotic approximation. The local matching itself need not fail when this additional global test fails.

The obstruction is derived in Sections 2--4. Section 5 shows the established alternative and its local signed continuation. Section 6 explains why a dust era is a different matching problem. The wider questions of observational metric reconstruction, mass-scale erasure and generic conformal evolution are not needed for this proof. They remain separate from it.

## Physical model and endpoint requirement
Use signature $(-,+,+,+)$, $c=1$, and the convention in which de Sitter has scalar curvature $R=4\Lambda>0$. Einstein's equation is $G_{ab}+\Lambda g_{ab}=\kappa T_{ab}$, with $\kappa=8\pi G$. The same length-unit and spatial-curvature normalization are used on the two sides.

The physical metric is 

$$
\widehat g=-dt^2+a(t)^2d\Sigma_k^2,
 \qquad d\eta=dt/a,\tag{1}
$$
^eq-metric

 where $a>0$ has length units, $t$ is cosmic proper time in length units, and $d\Sigma_k^2$ is a dimensionless spatial metric of constant curvature $k>0$. One may normalize $k=1$; retaining $k$ makes the dependence explicit. Conformal time $\eta$ is dimensionless in this convention. A dot denotes $d/dt$ and a prime $d/d\eta$.

Radiation fills the entire history under test, with energy density $\rho>0$ and pressure $p=\rho/3$. Conservation gives $\dot\rho+4(\dot a/a)\rho=0$. Thus 

$$
m:=\kappa\rho a^4>0\tag{2}
$$
^eq-m

 is constant within an aeon and has length-squared units. It is a radiation integration constant, not the mass of a particle or black hole. The cosmological constant $\Lambda>0$ has inverse-length-squared units. The Friedmann equations are 

$$
\begin{aligned}
 (a')^2&=F(a):=\frac m3-ka^2+\frac{\Lambda}{3}a^4,
 \\
 \frac{\ddot a}{a}&=\frac{\Lambda}{3}-\frac{m}{3a^4}.
 
\end{aligned}
$$
^eq-friedmann
^eq-acceleration

 These use the coupling-absorbed radiation constant, as in Tod's conformal-time equation [[#^ref-Tod2015|Tod(2015)]]. If the density constant is defined without $\kappa$, it must be multiplied by $\kappa$ before applying these formulas.

#### Definition 2.1 --- Required expanding history
A full expanding history in this paper has $a=0$ at finite past proper time, $a>0$ and $\dot a>0$ thereafter, and $a\to\infty$ at infinite future proper time, with finite remaining conformal duration. This is an endpoint requirement for the specified FLRW solution. It is not a claim of geodesic completeness at the bang.

An asymptotic radiation model confined to a small crossover neighbourhood is a different hypothesis. The conclusion below applies only when the same radiation equations are assigned to the entire history being tested.

## What the matching prescription selects
The bridge metric $g$ is an auxiliary conformal description, not the physical metric of either aeon. Adopt 

$$
\widehat g=\widehat\Omega^2g,\qquad
 \check g=\check\Omega^2g,\qquad
 \widehat\Omega\check\Omega=-1,\tag{5}
$$
^eq-reciprocity

 and the homogeneous ansatz $\widehat\Omega=c_1a_-$, with a positive constant $c_1$ of inverse-length units [[#^ref-Tod2015|Tod(2015)]]; [[#^ref-MarkwellStevens2023|Markwell and Stevens(2023)]]. Writing $b=c_1^{-2}>0$ gives 

$$
g=b(-d\eta^2+d\Sigma_k^2),\qquad R[g]=\frac{6k}{b}.\tag{6}
$$
^eq-bridge

 Here $b$ has length-squared units. Because physical radiation is trace-free, the old physical scalar curvature is $R[\widehat g]=4\Lambda_-$. Requiring equal scalar curvature for bridge and old physical metric therefore gives 

$$
R[g]=4\Lambda_-
 \quad\Longrightarrow\quad
 b=\frac{3k}{2\Lambda_-}.\tag{7}
$$
^eq-equal

 This is an additional prescription, not an identity of conformal geometry. With $b>0$ and $\Lambda_->0$, it requires $k>0$ in this ansatz; $k\leq0$ does not supply another real positive normalization satisfying the same equation.

### Reciprocal coefficients

On an inversion domain, positive scale-factor magnitudes satisfy $a_+=b/a_-$. Applying the chain rule to [[#^eq-friedmann|Eq. (3)]] yields 

$$
(a_+')^2=\frac{b^2\Lambda_-}{3}-ka_+^2
                   +\frac{m_-}{3b^2}a_+^4.\tag{8}
$$
^eq-inverse

 Therefore the reciprocal radiation coefficients are 

$$
m_+=b^2\Lambda_-,\qquad \Lambda_+=\frac{m_-}{b^2}.\tag{9}
$$
^eq-map

 This is a coefficient identity. It does not choose a time orientation or demonstrate a new physical domain. A signed continuation will be treated separately in Section 5.

Substitution of [[#^eq-equal|Eq. (7)]] recovers the Markwell--Stevens rule, 

$$
m_+=\frac{9k^2}{4\Lambda_-},\qquad
 \Lambda_+=\frac{4m_-\Lambda_-^2}{9k^2}.\tag{10}
$$
^eq-recurrence

 The rule is derived here directly, avoiding any reliance on the closed-form indexing of the recurrence in the source.

### Preserving the physical constant

Suppose adjacent aeons have the same positive $\Lambda$ in the stipulated common normalization. This is a physical model premise, not a measurement across a crossover. Equation [[#^eq-recurrence|Eq. (10)]] immediately gives 

$$
\boxed{\Lambda_+=\Lambda_->0
 \quad\Longleftrightarrow\quad
 m_-\Lambda_-=\frac94k^2.}\tag{11}
$$
^eq-fixed

 It also gives $m_+=m_-$. This fixed-point relation is already stated by Markwell and Stevens [[#^ref-MarkwellStevens2023|Markwell and Stevens(2023), Eq. (13)]].[^1]

For comparison, iteration preserves $P=m_i\Lambda_i$. With 

$$
r=\frac{4P}{9k^2},\qquad
 \Lambda_i=\Lambda_0r^i,\qquad m_i=m_0r^{-i},\tag{12}
$$
^eq-iterations

 uniform upper and positive lower bounds on both sequences force $r=1$. Markwell and Stevens already describe the off-fixed-point runaway and call the fixed point an unstable bifurcation [[#^ref-MarkwellStevens2023|Markwell and Stevens(2023), Section 2.2, Eqs. (14)--(15)]]. Uniform boundedness is an alternative premise, not a necessary assumption for [[#^eq-fixed|Eq. (11)]]. Positive finite parameters at every finite cycle do not imply uniform bounds over infinitely many cycles.

A separate change of units in each aeon can make numerical constants appear equal without preserving a specified physical normalization. That is not the premise being tested. The branch diagnostic $m\Lambda/k^2$ is dimensionless under a common change of units.

## The global branch test
Set $x=a^2$ and define the critical squared radius and positive late-time rate by 

$$
x_E:=a_E^2=\frac{3k}{2\Lambda},\qquad
 H_\Lambda=\sqrt{\Lambda/3}.
$$

 Completing the square gives 

$$
F(a)=\frac{\Lambda}{3}(a^2-x_E)^2
             +\frac m3-\frac{3k^2}{4\Lambda}.\tag{14}
$$
^eq-minimum

 At the fixed point [[#^eq-fixed|Eq. (11)]], the second term vanishes: 

$$
\boxed{F(a)=\frac{\Lambda}{3}(a^2-x_E)^2.}\tag{15}
$$
^eq-double

 This is the radiation Einstein-static double root. Friedrich's classification gives the same threshold in inverse-scale variables: $R[h]^2=16\rho_*\Lambda$ becomes $36k^2=16m\Lambda$ in the present normalization [[#^ref-Friedrich2024|Friedrich(2024)]].

The structural reason is already visible before imposing the fixed point: equal curvature gives $b=x_E$ for every $m$. Thus the inversion's self-dual squared radius is the location of the minimum of $F$, and at the fixed point the reciprocal relation is $x_+=x_E^2/x_-$.

### Both critical expanding branches

Since $\dot x=2a'=2\sqrt{F(a)}$ on an expanding branch, the critical equation is 

$$
\dot x=2H_\Lambda|x-x_E|.
$$

 The bang-starting solution below $x_E$ is 

$$
\boxed{a^2(t)=x_E\left[1-e^{-2H_\Lambda(t-t_B)}\right],
 \qquad t>t_B.}\tag{17}
$$
^eq-lower

 It approaches $a_E$ and its expansion rate tends to zero. Because $a$ approaches a finite positive value, its remaining conformal duration diverges. It never reaches the future endpoint required in Definition [[#definition-2.1-required-expanding-history|Definition 2.1 — Required expanding history]].

The upper expanding family is 

$$
\boxed{a^2(t)=x_E+C e^{2H_\Lambda t},\qquad C>0.}\tag{18}
$$
^eq-upper

 It has an unbounded future, but approaches $a_E$ as $t\to-\infty$ and has no bang. The exactly static solution is $a=a_E$. Direct substitution verifies [[#^eq-lower|Eq. (17)]] and [[#^eq-upper|Eq. (18)]] in both Friedmann equations. The right-hand side of the equation for $x$ is locally Lipschitz at $x_E$: these histories cannot be spliced through that radius at finite time. The integral across the double zero also diverges logarithmically.

The critical branches nevertheless fit the local reciprocal matching exactly. Put the crossover at $\eta=0$ and let $\alpha=H_\Lambda\sqrt{x_E}$. The old upper branch has a reciprocal field whose smooth extension is 

$$
s(\eta)=-\frac{1}{\sqrt{x_E}}\tanh(\alpha\eta).
$$

 For $\eta<0$, $a_-=1/s>0$ is the upper history [[#^eq-upper|Eq. (18)]]. For $\eta>0$, the next physical scale factor and proper time are 

$$
\begin{aligned}
 a_+&=-bs=\sqrt{x_E}\tanh(\alpha\eta),\\
 t_+-t_B&=H_\Lambda^{-1}\ln\cosh(\alpha\eta).
 \end{aligned}
$$

 Since $dt_+=a_+d\eta$, these give exactly the lower history [[#^eq-lower|Eq. (17)]]. The old future and new bang are locally joined, but the resulting next history approaches a static radius and has no further future-infinity endpoint. This does not splice either physical history through $a_E$.

#### Proposition 4.1 --- Endpoint criterion
For the radiation model of Section 2, a full expanding history exists if and only if 

$$
\boxed{m\Lambda>\frac94k^2.}\tag{19}
$$
^eq-criterion


**Proof.** The minimum in [[#^eq-minimum|Eq. (14)]] is strictly positive exactly when [[#^eq-criterion|Eq. (19)]] holds. Then the positive branch $a'=\sqrt{F(a)}$ has no turning point for $a\geq0$. Near zero, $dt/da=a/\sqrt{F(a)}$ is integrable. At infinity it is asymptotic to $1/(H_\Lambda a)$ and has a divergent integral, whereas $d\eta/da=1/\sqrt{F(a)}$ is asymptotic to $1/(H_\Lambda a^2)$ and is integrable. This proves the required endpoints. At equality the explicit critical branches fail one endpoint each. Below equality the two roots in $x=a^2$ are positive, and the bang branch reaches the first turning point before a forbidden interval. It cannot continue expanding to infinity.

#### Corollary 4.2 --- Conditional incompatibility
Assume radiation with $m>0$ throughout each FLRW history, $\Lambda_->0$, fixed positive $k$, the reciprocal ansatz [[#^eq-reciprocity|Eq. (5)]] with $\widehat\Omega=c_1a_-$, equal bridge/old physical scalar curvature, and $\Lambda_+=\Lambda_-$ in a common normalization. These assumptions do not provide full expanding bang-to-future-infinity radiation histories on both sides. []

**Proof.** The matching prescription and constant-$\Lambda$ premise force equality in [[#^eq-fixed|Eq. (11)]]. Proposition [[#proposition-4.1-endpoint-criterion|Proposition 4.1 — Endpoint criterion]] requires the strict inequality [[#^eq-criterion|Eq. (19)]]. At equality [[#^eq-lower|Eq. (17)]] and [[#^eq-upper|Eq. (18)]] identify the missing endpoints. The conflict therefore concerns the assigned global histories, not the validity of the reciprocal coefficient substitution.

### An explicit check away from the threshold

For $r=4m\Lambda/(9k^2)>0$ and $u=2H_\Lambda(t-t_B)$, the bang-starting family, restricted to its positive-radius interval, is 

$$
\frac{a^2(t)}{x_E}=1-\cosh u+\sqrt r\,\sinh u.\tag{20}
$$
^eq-family

 Indeed, $x=a^2$ satisfies 

$$
\begin{aligned}
 \dot x^2&=4H_\Lambda^2\big[(x-x_E)^2+x_E^2(r-1)\big],\\
 \ddot x&=4H_\Lambda^2(x-x_E),
\end{aligned}
$$

 which imply [[#^eq-friedmann|Eq. (3)]] and [[#^eq-acceleration|Eq. (4)]] wherever $x>0$. For $r>1$ the branch expands without bound. At $r=1$ it is [[#^eq-lower|Eq. (17)]]. For $0<r<1$ it turns at $u=\operatorname{arctanh}\sqrt r$ and recollapses at twice that value. This calculation independently tests the branch classification; it does not infer endpoints from a finite numerical plot.

![[Figures/PUB07-figure1.png]]

*Figure caption:* The normalized polynomial is $(y-1)^2+r-1$. A negative interval blocks an expanding passage; a double zero is approached only asymptotically; a strictly positive minimum permits both required endpoints. The curves illustrate the exact equations, not observed data.


## An alternative that removes the obstruction
Keep the physical $m$ and $\Lambda$ fixed, but do not impose equal bridge and physical scalar curvature. Tod's choice is 

$$
c_1^4=\frac{\Lambda_-}{m_-},\qquad
 b^2=\frac{m_-}{\Lambda_-}.\tag{23}
$$
^eq-tod

 Equation [[#^eq-map|Eq. (9)]] now gives $m_+=m_-$ and $\Lambda_+=\Lambda_-$ for arbitrary positive input values [[#^ref-Tod2015|Tod(2015)]]. Choosing $r>1$ supplies the full radiation branch. The bridge instead obeys 

$$
\frac{R[g]}{4\Lambda_-}
 =\frac{6k\sqrt{\Lambda_-/m_-}}{4\Lambda_-}
 =\frac1{\sqrt r}<1.\tag{24}
$$
^eq-ratio

 For an exact illustrative choice of length unit, $k=1$, $\Lambda=3$ and $m=3$ give $r=4$, $b=1$, $R[g]=6$ and $R[\widehat g]=12$. The resulting positive branch meets both endpoints; these are model parameters, not measured cosmological values.

Thus constant $\Lambda$ and radiation alone are not excluded. The incompatible extra requirement was the equal-curvature prescription. At $r=1$ the two normalizations coincide, so merely renaming the normalization there does not change the dynamics.

The local signed continuation can also be checked. Near the old expanding future let $s=1/a_->0$. In the common conformal time, 

$$
s'=-\sqrt{\frac{\Lambda_-}{3}-ks^2+\frac{m_-}{3}s^4}.\tag{25}
$$
^eq-inverse-ode

 The right-hand side is smooth and nonzero at $s=0$, so this chosen branch extends uniquely locally through zero. On the next side take the physical scale factor $a_+=-bs>0$. Its squared equation is [[#^eq-inverse|Eq. (8)]], and under [[#^eq-tod|Eq. (23)]] it is the same supercritical radiation equation. On that side $dt_+=a_+d\eta>0$ fixes the expanding physical orientation. This is a homogeneous local continuation followed by the endpoint result already proved; it is not a uniqueness theorem for generic CCC fields or their quantum states.

A related reciprocal extension appears explicitly in Friedrich's pure-radiation case (iii), where $R[h]^2<16\rho_*\lambda$ [[#^ref-Friedrich2024|Friedrich(2024), Section 1, Eq. (1.7)]]. In his normalization, $\omega=-1/\Omega$ interchanges $\lambda$ and $\rho_*$ in the quartic near the end described as a crunch in the preceding physical chart. The transformed equation has a positive constant term, so it extends through $\omega=0$. This is a coefficient-swap construction, distinct from Tod's parameter-preserving normalization; it neither imposes equal bridge curvature nor establishes a physical crossover beyond the homogeneous model.

One can instead retain equal curvature and allow $\Lambda$ to vary. For $r>1$, [[#^eq-iterations|Eq. (12)]] gives positive finite parameters at every finite step but no uniform bound across infinitely many steps. This removes the fixed-parameter assumption rather than disproving Corollary thm:obstruction.

### What changes, and what does not
The equal-curvature, fixed-$\Lambda$ choice selects the critical radius and fails the full-history test. Tod's parameter-preserving choice permits $r>1$ by changing the bridge curvature, not the physical constants. Both statements concern this exact radiation ansatz; neither is a verdict on every CCC construction.

## Why adding a dust era is a new problem
As a diagnostic, let $d_m=\kappa\rho_d a_-^3>0$ be a conserved dust constant, with length units. A positive-scale-factor radiation--dust model has 

$$
(a_-')^2=\frac{m_r}{3}+\frac{d_m}{3}a_-
              -ka_-^2+\frac{\Lambda_-}{3}a_-^4.
$$

 On a positive inversion domain, $a_+=b/a_-$ gives 

$$
(a_+')^2=\frac{b^2\Lambda_-}{3}-ka_+^2
              +\frac{d_m}{3b}a_+^3+\frac{m_r}{3b^2}a_+^4.\tag{27}
$$
^eq-dust

 Dust is linear in the original conformal-time polynomial and cubic in the reciprocal one. A separately conserved constant-$w$ perfect fluid contributes a power $a^{1-3w}$. Inversion sends a power $p$ to $4-p$, hence 

$$
w_+=-\frac23-w_-,\qquad
 w_-=0\ \Longrightarrow\ w_+=-\frac23.
$$

 The dust/domain-wall and radiation/cosmological-constant pairings are established scale-factor dualities [[#^ref-CamaraLimaSotkov2016|Camara da Silva et al.(2016)]]. Here $w=-2/3$ is an effective homogeneous scaling, not a derived microscopic conversion of dust into walls.

A signed continuation must also be specified: for $a_+=-b/a_-$ the odd cubic coefficient in the transformed chart has the opposite sign. Positivity of a continued physical matter state cannot be inferred from the positive-magnitude substitution alone. Dust also changes the trace relation to $R[\widehat g]=4\Lambda_-+\kappa\rho_d$. Thus the radiation proof neither rules out matter-era alternatives nor establishes them. Their altered source and matching equations require a new analysis.

## Scope, verification and conclusion

### What this result establishes

The obstruction has five substantive ingredients: a radiation-only full history, fixed positive spatial-curvature normalization, constant scale-factor inversion, equal bridge and old physical scalar curvature, and one preserved positive physical $\Lambda$. The endpoint requirement is stated separately. The displayed proofs show their incompatibility and the explicit branches identify the failed endpoint. The alternative in Section 5 demonstrates that dropping the bridge prescription changes the conclusion.

This is a compatibility result assembled from established mathematics. It is not an observational claim, a determination of our universe's global geometry, a proof that curvature fails, or a general no-go theorem for CCC. No claim is made that all omitted hypotheses are necessary in every broader model. More general conformal factors, nonhomogeneous solutions, different matter histories and different curvature prescriptions are outside the theorem's domain.

The earlier extended manuscript retains the broader local reconstruction and boundary-data discussion as a separate background document. None of its additional reconstruction claims is required for the proof given here. In particular, generic conformal-factor selection, common extension, mass-scale dynamics and next-bang field admissibility remain separate questions; they are not solved by this restricted calculation.

### Method and reproducibility

The analysis states the hypotheses first, derives the coefficient map, tests its selected parameters in the physical evolution, and compares an alternative under an explicitly changed premise. The author's working name for this hypothesis-dependency protocol is *Ductus*; its role is discovery and bookkeeping, not evidence for the result.

The analytic arguments are supplied in full. The accompanying SymPy script independently checks the reciprocal coefficients, recurrence, square completion, explicit histories, acceleration equation, alternative normalization and dust powers. A successful computation verifies its stated identity, not generic existence or empirical realization. The added checks also verify the critical signed bridge, its proper-time relation, and the coefficient swap in Friedrich's reciprocal equation. A source note records the journal equation numbers, source correction and deliberately limited priority claim.

No empirical dataset is introduced. Joseph Shields developed the questions and is responsible for the claims; drafting and mathematical checking used AI assistance. Editable sources and test outputs accompany the paper. No external referee approval or proof-assistant certification is asserted.

### Conclusion

The specified equal-curvature, constant-$\Lambda$ reciprocal radiation model selects $m\Lambda=9k^2/4$, whereas its required full expanding history needs $m\Lambda>9k^2/4$. At equality the two critical expanding histories each lack one endpoint, even though the upper history's future and the lower history's bang join under the local reciprocal map. The mismatch is therefore global and dynamical, not an error in the reciprocal algebra. Tod's normalization removes this particular obstruction by relaxing equal bridge curvature. This identifies both the limitation and a concrete alternative without extending the conclusion beyond the model that was tested.

[^1]: Equation numbers here refer to the journal version. Its sentence immediately after Eq. (15) prints $m\lambda=(4/9)k^2$, inconsistent with Eq. (13) and the recurrence (14). Direct substitution gives $9k^2/4$, which is the value used here.


## References

- **CamaraLimaSotkov2016** — U. Camara da Silva, A. L. Alves Lima and G. M. Sotkov, "Scale factor duality for conformal cyclic cosmologies," *Journal of High Energy Physics* **2016**(11), 090 (2016). [doi:10.1007/JHEP11(2016)090](https://doi.org/10.1007/JHEP11(2016)090).
^ref-CamaraLimaSotkov2016
- **Eddington1930** — A. S. Eddington, "On the Instability of Einstein's Spherical World," *Monthly Notices of the Royal Astronomical Society* **90**, 668--678 (1930). [doi:10.1093/mnras/90.7.668](https://doi.org/10.1093/mnras/90.7.668).
^ref-Eddington1930
- **Friedrich2024** — H. Friedrich, "Cosmologies with positive $\lambda$: hierarchies of future behaviour," *Philosophical Transactions of the Royal Society A* **382**, 20230044 (2024). [doi:10.1098/rsta.2023.0044](https://doi.org/10.1098/rsta.2023.0044). Preprint: [arXiv:2306.01564](https://arxiv.org/abs/2306.01564).
^ref-Friedrich2024
- **MarkwellStevens2023** — O. Markwell and C. Stevens, "Toward fixing a framework for conformal cyclic cosmology," *General Relativity and Gravitation* **55**, 93 (2023). [doi:10.1007/s10714-023-03142-3](https://doi.org/10.1007/s10714-023-03142-3).
^ref-MarkwellStevens2023
- **Tod2015** — P. Tod, "The equations of Conformal Cyclic Cosmology," *General Relativity and Gravitation* **47**, 17 (2015). [doi:10.1007/s10714-015-1859-7](https://doi.org/10.1007/s10714-015-1859-7). Preprint: [arXiv:1309.7248](https://arxiv.org/abs/1309.7248).
^ref-Tod2015
---

**Related notes:** [[PUB07 - Source Notes]] · [[00 - Papers Index]]
