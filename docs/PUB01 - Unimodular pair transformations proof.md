# PUB01 — unimodular pair transformations

**Source:** frozen `paper.tex`, lines 254–259. **Status:** the integer-pair gcd, oriented determinant, primitive and adjacency consequences, continued-fraction matrix product sign, and transformed-denominator restriction are Lean checked.

## Integer pairs and matrix action

Represent a fraction by an integer pair $v=(p,q)$, keeping numerator and denominator as separate coordinates. For

$$A=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad
Av=(ap+bq,cp+dq),\qquad \det A=ad-bc,$$

`pair_matrix_apply` identifies the explicit pair formula with Mathlib's actual `Matrix.mulVec`; `pair_matrix_det` identifies $ad-bc$ with its determinant. The central results take an arbitrary integer $2\times2$ matrix, with $\det A=1$ or $-1$.

## Gcd and orientation

The gcd of $p,q$ divides both coordinates of $Av$. Conversely, if a number divides both coordinates of $Av$, it divides the adjugate combinations

$$d(ap+bq)-b(cp+dq)=(ad-bc)p,\qquad
 a(cp+dq)-c(ap+bq)=(ad-bc)q.$$

When $ad-bc=\pm1$, it divides $p$ and $q$. `pair_gcd_transform` proves the two divisibilities; `integer_matrix_pair_gcd` binds them to the actual matrix. In particular a primitive pair, whose gcd is one, remains primitive (`integer_matrix_preserves_primitive`). No positivity assumption on either coordinate is needed for this integer identity.

For two pairs $u,v$, let $\det(u,v)=u_1v_2-u_2v_1$. Exact expansion gives

$$\det(Au,Av)=\det(A)\det(u,v).$$

This is `integer_matrix_pair_determinant`. If $|\det(u,v)|=1$, the absolute determinant remains one when $\det A=\pm1$ (`integer_matrix_preserves_adjacent`). Thus the source's adjacent-fraction condition survives, while its orientation sign may flip.

## Continued-fraction matrices and denominator domain

The printed matrix is represented exactly as

$$M(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad \det M(a)=-1.$$

`continuedFractionProduct` multiplies the actual matrices in list order. Its determinant is $(-1)^k$ for any $k$ coefficients (`continued_fraction_product_det`). The indexed version with $n+1$ coefficients yields the source's $(-1)^{n+1}$ (`continued_fraction_n_plus_one_det`). The result concerns matrix action on a pair; it does not identify that action with multiplication on one fixed residue space.

A rational fraction from a transformed pair is typed with a proof that its **new** denominator is nonzero (`pairFraction`, `transformedPairFraction`). This restriction matters: $M(1)$ sends the valid pair $(0,1)$ to $(1,0)$, for which a rational quotient has no nonzero denominator (`pair_swap_changes_denominator`).

| Source clause | Checked Lean declaration |
| --- | --- |
| Integer matrix action and determinant | `pair_matrix_apply`; `pair_matrix_det` |
| Gcd and primitive preservation for determinant ±1 | `integer_matrix_pair_gcd`; `integer_matrix_preserves_primitive` |
| Oriented determinant and adjacent-pair preservation | `integer_matrix_pair_determinant`; `integer_matrix_preserves_adjacent` |
| Continued-fraction matrix and alternating product sign | `continued_fraction_matrix_det`; `continued_fraction_n_plus_one_det` |
| Nonzero transformed-denominator scope | `transformedPairFraction`; `pair_swap_changes_denominator` |

**Code:** `Continuance/NumberOcean/PairTransform.lean`. All calculations are exact integer identities; simulation is unnecessary. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
