# PUB01 — complementary roots and signed readings

**Source:** frozen `paper.tex`, lines 515–516 and 537. **Status:** the complementary-root and signed-product/discriminant sentences are Lean checked under the printed root-existence assumption.

## The second root

Work in $\mathbb Z/q\mathbb Z$, with $q>0$, and assume $\beta^2=\kappa\beta+1$. Define $\gamma=\kappa-\beta$. Substitution gives

$$\gamma^2=\kappa\gamma+1,\qquad \beta\gamma=-1.$$

`complementary_root` and `complementary_roots_product` prove these equations over any commutative ring. Since $\beta(-\gamma)=1$, `scalar_root_is_unit` proves $\beta$ is a unit; the same argument proves `complementary_root_is_unit` for $\gamma$. No primality assumption is used, so this covers composite moduli. The root equation is assumed; none of these implications asserts that a root always exists.

## Product and its sign after one update

For a pair $(a,f)$ define $r=a+\beta f$ and $s=a+\gamma f$. The earlier `dual_reading_product` checks the exact identity

$$rs=a^2+\kappa af-f^2=Q_\kappa(a,f).$$

`joint_reading_diagonal_update` proves that the actual updated pair of readings is $(\beta r,\gamma s)$. The new `joint_reading_product_changes_sign` combines this with $\beta\gamma=-1$ and proves **on those actual readings** that $r's'=-rs$. This agrees with the independently checked oriented-area sign reversal.

## Discriminant and recovery

Write $\Delta=\gamma-\beta$. `root_gap_discriminant` proves

$$\Delta^2=\kappa^2+4\pmod q.$$

The two-reading map is injective exactly when $\Delta$ is a unit; a residue is a unit exactly when its gcd with $q$ is 1. Because a residue is a unit exactly when its square is a unit, `joint_recovery_iff_discriminant_gcd` proves, **assuming the displayed root exists**, that the two readings recover the state exactly when

$$\gcd(q,(\kappa^2+4)\bmod q)=1.$$

This is the manuscript's $\gcd(q,\kappa^2+4)=1$ criterion, since reducing the second argument modulo $q$ does not change the gcd. It is a recovery criterion under the root assumption, not a root-existence test.

| Printed clause | Checked declaration |
| --- | --- |
| $\gamma$ is a second root and $\beta\gamma=-1$ | `complementary_root`, `complementary_roots_product` |
| Both roots are units, including composite moduli | `scalar_root_is_unit`, `complementary_root_is_unit` |
| $rs=Q_\kappa(a,f)$ and $r's'=-rs$ | `dual_reading_product`, `joint_reading_diagonal_update`, `joint_reading_product_changes_sign` |
| $\Delta^2=\kappa^2+4$ and injectivity iff the discriminant gcd is 1 | `root_gap_discriminant`, `joint_recovery_iff_discriminant_gcd` |

**Code:** `Continuance/NumberOcean/QuadraticCarrier.lean` and `DualModular.lean`. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Dual recovery proof|Full recovery theorem]] · [[PUB01 - Proof Package|PUB01 result map]]
