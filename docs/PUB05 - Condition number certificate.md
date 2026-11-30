# PUB05 — condition number of the fifteen-mean matrix

**Source:** current working paper 0.1c, line 209. **Status:** Lean checked as `PUB05/CONDITION-NUMBER`, with an independent exact rational computation.

[[PUB05 - Proof Package|Numbered results]] · [[PUB05 - Explicit fifteen-mean inverse proof|Exact matrix and inverse]] · [[PUB05 - Unnumbered assertions inventory|Source-line map]]

## The claim

Let $M$ be the paper's ordered $15\times15$ real measurement matrix. Its Euclidean condition number is the largest singular value divided by the smallest. The paper prints approximately $9.3191$. Lean proves the stricter interval

$$
9.31905<\kappa_2(M)<9.31915,
$$

so four-decimal rounding gives $9.3191$. The theorem uses the actual real measurement operator and its already checked least-singular-value definition.

## Why the bounds hold

The proof starts with the exact rational Gram matrix $G=M^\mathsf{T}M$. Lean checks both identities below entry by entry and checks that every diagonal entry of $D_1$ and $D_2$ is positive:

$$
G-0.03663000I=L_1D_1L_1^\mathsf{T},\qquad
3.18117I-G=L_2D_2L_2^\mathsf{T}.
$$

Casting those identities to real matrices makes both shifts positive semidefinite. Thus, for every real input vector $x$,

$$
0.03663000\,\|x\|^2\leq\|Mx\|^2\leq3.18117\,\|x\|^2.
$$

Two explicit integer trial vectors, stored in `ConditionNumber.lean`, give strict inequalities in the other directions: one has squared gain below $0.03663014$, and the other has squared gain above $3.18116$. Lean checks these as rational inequalities and casts them to real. Together with the all-vector inequalities, they give

$$
3.18116<\|M\|_2^2\leq3.18117,
\qquad
\frac1{0.03663014}<\|M^{-1}\|_2^2\leq\frac1{0.03663000}.
$$

The already checked inverse and least-singular-value theorem identifies $\kappa_2(M)=\|M\|_2\|M^{-1}\|_2$. Lean multiplies the strict bounds, compares their squares to the two rounding midpoints, and proves `source_condition_number_interval`.

## Independent arithmetic check

`tools/certify_pub05_condition.py` compares all 225 source CSV entries to Lean's rational matrix, reconstructs both exact $LDL^\mathsf{T}$ factorizations, evaluates the two Rayleigh witnesses and checks the endpoint arithmetic using only Python's `Fraction`. The full verifier reruns it and saves `verification/computations/PUB05-condition-rational.json` with source hashes and exact fractions. This is an independent computational cross-check; the Lean theorem establishes the interval. A separate NumPy SVD remains a floating-point diagnostic.
