# PUB04 — pinning endpoint profiles

**Source:** current working PUB04 paper, line 306. **Status:** both profile limits and the fixed-kernel screened-response consequence are Lean checked as `PUB04/PINNING-UNIFORM-LIMIT` and `PUB04/PINNING-VERTEX-LIMIT`.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Spectral preservation under finite pinning proof|Finite positive depth]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

## What converges

For the actual 240-root graph, let $G_a=(L+aI)^{-1}$ at depth $a>0$. Its pinning profile is the entrywise square of $G_a$, divided by the common diagonal of $G_a^2$. Lean proves both **entrywise** limits:

$$
\lim_{a\to0^+}Q_a(i,j)=\frac1{240},
\qquad
\lim_{a\to\infty}Q_a(i,j)=\delta_{ij}
\quad (i,j\in\{1,\ldots,240\}).
$$

Thus the shallow-depth profile approaches the uniform preparation, while the deep-depth profile approaches the vertex preparation. The limits describe mathematical source profiles. Physical preparation at arbitrarily small or large depth is not asserted.

## Why the normalization matters

The unscaled resolvent diverges as $a\to0^+$ because the graph has a zero mode. Instead, Lean takes the finite limit of $aG_a$. The zero-mode projector has every entry $1/240$, while every positive-eigenvalue term vanishes. At large depth, $aG_a$ approaches the identity because the five projectors sum to the identity.

The shared diagonal normalization scales in the same way:

$$
a^2 d_a=\sum_k(aG_a(i,k))^2
\longrightarrow
\begin{cases}1/240,&a\to0^+,\\1,&a\to\infty.\end{cases}
$$

For positive $a$, $Q_a(i,j)=(aG_a(i,j))^2/(a^2d_a)$. Both denominators have nonzero limits, giving the stated profiles. `Continuance/SourcePairFiltering/PinningLimits.lean` checks these steps against the actual root spectral table and existing resolvent and stochastic-profile definitions.

## Screened response at shallow depth

The paper's screened-response conclusion needs a second step beyond profile convergence. Lean uses the exact five-class inverse to prove that each positive graph sector's pinning factor tends to zero. For any **fixed** five-sector linear response, the checked two-sided filter has that sector's trace coefficient equal to

$$
q_l(a)\,F_l\,q_l(a)\longrightarrow 0\qquad(l\ne0).
$$

This is the mathematical screened-response limit in the source's fixed-response model. It does not assert a maintained physical source at an endpoint. At every finite positive depth, the four factors remain nonzero by the checked [[PUB04 - Spectral preservation under finite pinning proof|spectral theorem]].
