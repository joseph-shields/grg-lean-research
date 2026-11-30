# PUB03 — finite sampling and distance-only stability

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 9.1 — Finite-sample ambiguity and lack of distance-only stability|Proposition 9.1]].
**Formal status:** Lean checked for every positive matrix dimension. The two clauses have separate source-level declarations in `Continuance/TidalReconstruction/FiniteSampleBounds.lean`.

## Finite samples cannot determine the tide

Let $S$ be any finite set of real sample times. Define

$$p(t)=\prod_{u\in S}(t-u)^2,\qquad s(t)=1+p(t).$$

At each $u\in S$, the polynomial and its first derivative vanish. Its second derivative is

$$p''(u)=2\prod_{v\in S\setminus\{u\}}(u-v)^2>0.$$

Lean proves these polynomial-jet facts, including the strict positivity from the distinct elements of a finite set. Polynomial smoothness and nonnegativity give $s(t)\geq1$ on the whole real line. Compare the constant motion $X_0(t)=I_d$ with $X_1(t)=s(t)I_d$. Their Gram histories are $G_0=I_d$ and $G_1=s^2I_d$, both smooth and positive definite; their skew records are zero. Lean checks that the actual first two derivatives of $G_1$ are $2ss'I_d$ and $2((s')^2+ss'')I_d$.

At every sample, $G_1=G_0=I_d$ and $G_1'=G_0'=0$. The reconstructed tide there is $-s''(u)I_d$, while the constant history has zero tide. Since $s''(u)>0$, the tides differ. `finite_sample_gram_history_ambiguity` states the smoothness, positivity, derivative identities, sampled agreement and tidal difference together; `scalar_motion_gram_and_zero_skew` checks that scalar identity-matrix motions have exactly these Gram and zero-skew records. The empty sample set makes the sampled conclusion vacuous, as in the source's universal wording.

## Uniform Gram closeness does not control the tide

For frequency $f>0$, use the smooth scale

$$s_f(t)=1+\frac{1-\cos(ft)}{f},\qquad G_f(t)=s_f(t)^2I_d.$$

Lean proves $s_f\geq1$, the actual first and second Gram derivatives, and the global operator-norm bound

$$\|G_f(t)-I_d\|\leq\frac4f+\frac4{f^2}\quad\text{for every real }t.$$

At zero, $G_f(0)=I_d$ and $G_f'(0)=0$, but $G_f''(0)=2fI_d$. The checked matrix reconstruction gives $T_f(0)=-fI_d$, so $\|T_f(0)\|=f$. For every positive Gram tolerance, Lean chooses a sufficiently large frequency with smaller Gram error at **every** time and tidal error at least one at zero. `smooth_positive_gram_inverse_not_uniformly_continuous` negates the corresponding tolerance implication while explicitly requiring smoothness, positive definiteness and the actual derivative identities. Global closeness is stronger than closeness on any compact interval containing zero, so this establishes the source's uniform-norm discontinuity clause. The proof uses a real frequency parameter; integer frequencies give the paper's displayed sequence.

The proposition is a deterministic obstruction. It does not exclude inference from finite samples with additional dynamical or smoothness bounds, and it does not turn the paper's numerical checks into a proof. The supplied methods 26–27 remain finite supporting examples.

[[PUB03 - Proof Package|PUB03 package]] · [[Proof standard|Evidence labels]]
