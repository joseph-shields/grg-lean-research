# PUB07 — conditional incompatibility of reciprocal radiation histories

**Source:** Corollary 4.2 and the homogeneous reciprocal prescription in Sections 2–4 of the supplied PUB07 paper.

**Status:** Lean checked within the paper's exact homogeneous FLRW radiation coefficient model. This is a conditional mathematical result. It makes no claim about an observed crossover, a dust era, generic conformal geometry, or the physical validity of assigning pure radiation to an entire aeon.

## The equations being compared

The source writes the conformal-time radiation equation as $(a')^2=F_{m,k,\Lambda}(a)$, with

$$
F_{m,k,\Lambda}(a)=\frac m3-ka^2+\frac\Lambda3a^4.
$$

For positive old scale $a$ and bridge scale $b>0$, the reciprocal magnitude is $a_+=b/a$. `reciprocal_scale_hasDerivAt` proves its derivative is $-b a'/a^2$. The exact polynomial identity `reciprocal_friedmann_potential_identity` then proves

$$
\left(\frac b{a^2}\right)^2F_{m_-,k,\Lambda_-}(a)
=F_{b^2\Lambda_-,k,m_-/b^2}(b/a).
$$

`reciprocal_friedmann_equation` combines the chain rule and this identity. Thus the reciprocal *coefficient* map is $m_+=b^2\Lambda_-$ and $\Lambda_+=m_-/b^2$. The theorem assigns no new time orientation or global physical domain; neither is needed for the obstruction.

## Fixed point of the scalar-curvature prescription

The source's homogeneous bridge has scalar-curvature expression $R[g]=6k/b$, while its physical radiation metric has $R[\widehat g]=4\Lambda_-$. `equal_curvature_fixes_bridge_scale` proves that the stipulated equality, with positive $b$ and $\Lambda_-$, fixes

$$
 b=\frac{3k}{2\Lambda_-}.
$$

The further premise $\Lambda_+=\Lambda_-$ in the same normalization becomes $m_-/b^2=\Lambda_-$. `reciprocal_equal_lambda_forces_fixed_product` derives

$$
 m_-\Lambda_-=\frac94 k^2.
$$

This is equality at the Einstein-static double zero, not the strict parameter range of a full expanding history.

## Why the required histories cannot coexist

The separate [[PUB07 - Endpoint criterion proof|endpoint proof]] establishes the **necessary** direction of Proposition 4.1 directly from a global proper-time history. Continuity from a finite bang and unbounded future radius imply every positive radius is attained. The proper-time Friedmann equation and positive expansion then imply $F(a)>0$ at every attained radius; $m>0$ covers $a=0$. Lean concludes $m\Lambda>9k^2/4$.

`reciprocal_equal_lambda_no_full_old_history` combines this strict inequality with the fixed equality above and rules out an old full-range expanding radiation history. `pub07_corollary_4_2` states the requested two-sided conclusion: no pair of old and reciprocal new expanding histories can satisfy all the stipulated equations. It proves the stronger fact that the old side already fails. The source's additional finite-future-conformal-duration condition only narrows the class of permitted histories, so the contradiction applies to it as well.

The formal bridge uses the source's reduced homogeneous curvature expressions as explicit assumptions. It does not formalize a general spacetime scalar-curvature calculation from a metric tensor or the physical interpretation of conformal continuation. Proposition 4.1's converse, which constructs a full history above threshold, is Lean checked in the separate endpoint package; this corollary uses only the necessary direction.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Source paper]].
