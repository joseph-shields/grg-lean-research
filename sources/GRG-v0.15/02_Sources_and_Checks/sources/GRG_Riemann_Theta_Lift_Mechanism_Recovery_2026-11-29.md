# Riemann: retained carry and the theta-lift mechanism

29 November 2026. Reconstruction of the 27 November discussion for Generative Relational Geometry. Originating research programme: Joseph Shields; recovery and algebraic exposition: ChatGPT. This is an explanatory reconstruction, not a transcript, independent proof of RH, or priority claim. Preserve the November 27 result as a major chapter. The external proof comparison is Rubinstein, *The Alpöge–Claude proof of the Riemann hypothesis explained for the Riemann zeta function*, v2, working draft 22 November 2026: https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf, especially §§I.1, I.4.3, I.7–I.8, II.4–5, III.5. The source quotes some estimates from the formal development; this recovery uses those estimates rather than replacing their proofs.

## 1. Retained arithmetic carry

For positive integer N and amplification b, put L(t)=lcm(1,...,t), L(1)=1. Define

A_b(N)= product over p^h<=N of p^{floor(b(N/p^h-1))}.

The exponent counts integers j with b<j<=floor(bN/p^h). Reorder the finite product:

A_b(N)=product_{j=b+1}^{bN} L(floor(bN/j)).

Both sides have the same valuation at every prime. Taking logarithms and dividing by b approximates S(N)=sum_{p^h<=N}(N/p^h-1)log p, with error nonnegative and at most psi(N)/b, where psi(N)=sum_{p^h<=N}log p. This is the original retained-carry grid identity. b here is a rounding amplification, not the number of theta lifts.

## 2. Limited absorption and the same ramp

At a linked place the source's determinant has the elementary dependence det(X+sB,Y+tB)=det(X,Y)+s det(B,Y)+t det(X,B); there is no st term because det(B,B)=0. A product of w minors can therefore absorb at most w derivatives in the specified linked row. With available main-term amount a/p^h, the lower bound for what survives is (a/p^h-w_h)_+, up to the source's digit, orbit and lattice-index losses. This is a lower bound, not a universal exact valuation. At w_h=w>0 and a=wx, the main term is w(x/p^h-1)_+. Thus dividing by w gives precisely the ramp in S(x). Inert-prime Frobenius/conjugation selects odd h in this local formula; the source's character sums and averaging supply the global extraction, not an assumption that these are all prime powers. The earlier two-site illustration 3u+v=12,u+3v=8 has u=7/2,v=3/2; addition gives u+v=5. It illustrates shared capacity, not a replacement for the theta estimate. The uncapped odd reciprocal sum is sum_{h odd>=1}p^{-h}=p/(p^2-1); do not conflate this with the capped remainder.

## 3. Retention through composition

If integral maps T_i send a source lattice into p^{e_i} times its target lattice, their composite sends the initial lattice into p^{sum e_i} times the final lattice. This is an elementary model of multiplicity by successive transfer. In the actual theta chain the stated integrality, minor bounds, slopes, denominator and norm estimates must hold together. They supply the quantitative link between divisibility and size; the map must not vanish on the relevant subspace. One-time errors spread over the m gains while accumulated costs grow. Rubinstein (I.35), (M), (A) gives, up to x^{C epsilon} and constants, the normalized error x/m+xm/k+m+k/n^2. Here m counts lifts, k is rank, n table scale. At m~sqrt(x), k~x^{9/2}, n~x^2, the four terms have orders sqrt(x), x^{-3}, sqrt(x), sqrt(x). The dominant balance is exact: x/m+m-2sqrt(x)=(m-sqrt(x))^2/m>=0. This identifies the half exponent, not an independent proof of the error estimate.

## 4. Why this yields the critical line

Let G(x)=S(x)-x log x+(1+gamma)x. The source derives a one-sided G(x)<=x^{1/2+epsilon} (with the exponent adjusted for constants) on arbitrarily large intervals [Y,Y^{3/2}] from the full comparison and character estimates. Its interval criterion excludes all zeros to the right of any theta>1/2. The functional equation excludes the reflected left half. Thus the explanatory spine is: retain a local ramp, preserve its gain through a chain, compare against size, optimize the competing costs, and apply the analytic criterion. The reduced mechanism explains the source's proof structure, while the original estimates are the mathematical justification for its application. The floor-grid identity alone does not supply the automorphic comparison.

## Custody

Recovered 27 November conversation excerpts include the retained-carry product, grid, capped remainder, two-site flow and square-root balance. Full transcript not recovered. The identities and source correspondence above are re-derived; no claim of a shorter independent RH proof or new verification of the whole Lean archive. Retain the Riemann chapter as major research; the original Pass 49 universal-cancellation placeholder did not capture the theta-lift comparison. No source manuscript changed.
