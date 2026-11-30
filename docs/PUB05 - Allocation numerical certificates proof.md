# PUB05 — allocation example and certified risk values

**Status: Lean checked.** The supplement's fifteen positive integer counts total exactly 30,000. Exact rational arithmetic and proved square-root intervals certify the printed risk comparison for the source raw inverse.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Minimax allocation proof|Probability and minimax proof]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## The source allocation

The frozen table and paragraph are at `sources/PUB05/source/supplement.tex`, lines 98–110. Rows use the original fifteen-measurement order. The weight $w_i$ is the squared Euclidean norm of column $i$ of the exact inverse $K$.

| Source row | Exact weight $w_i$ | Integer shots $n_i$ |
|---|---|---|
| 1 | $11/4$ | 1615 |
| 2 | $11/4$ | 1615 |
| 3 | $19/4$ | 2122 |
| 4 | $11/4$ | 1615 |
| 5 | $11/4$ | 1615 |
| 6 | $19/4$ | 2122 |
| 7 | $4$ | 1947 |
| 8 | $6$ | 2385 |
| 9 | $6$ | 2385 |
| 10 | $3$ | 1686 |
| 11 | $6$ | 2384 |
| 12 | $6$ | 2384 |
| 13 | $8$ | 2753 |
| 14 | $3$ | 1686 |
| 15 | $3$ | 1686 |

Lean proves every count is positive and their sum is 30,000. The full verifier independently extracts all fifteen labeled source entries, compares the counts with the Lean definition, and compares the weights with exact rational column norms from the source inverse CSV.

## Which risk is being compared

The checked independent binary-shot model gives the actual expected squared matrix Frobenius loss of the raw inverse. Its maximum over physical states is attained at the maximally mixed state and equals

$$
R(n)=\frac14\sum_{i=1}^{15}\frac{w_i}{n_i}.
$$

The continuous optimum for a positive-real budget $B$ has $N_i=B\sqrt{w_i}/S$, where $S=\sum_i\sqrt{w_i}$. Its risk is $S^2/(4B)$. Here $B=30{,}000$; equal allocation uses 2,000 shots in each row.

| Design | Printed worst-case risk | Certificate |
|---|---|---|
| Continuous optimum | $0.00791287448$ | Proved interval of width $10^{-11}$ around this decimal |
| Displayed integer design | $0.00791287488$ | Exact rational value and proved interval of width $10^{-11}$ |
| Equal allocation | $0.0081875$ | Exact equality |

The continuous design is a relaxation permitting positive real counts. The displayed integer design has lower risk than equal allocation. Its exact integer optimality is not claimed.

## Exact integer and equal-allocation arithmetic

Substituting the source table gives

$$
R(n)=\frac{322546865359508699}{40762285555922474610}.
$$

Lean checks this identity by exact rational arithmetic and proves

$$
0.007912874875<R(n)<0.007912874885.
$$

These endpoints certify rounding to the displayed eleven decimal places. For equal allocation, the exact risk is $0.0081875$. The two designs' risks are also bound to their physical-state suprema in the finite shot model.

## Continuous optimum: bounding the square roots

Grouping the fifteen weights gives

$$
S=4\sqrt{11/4}+2\sqrt{19/4}+2+4\sqrt6+3\sqrt3+\sqrt8.
$$

Each radical is enclosed between positive rational endpoints. Lean proves the endpoint inequalities by squaring, then combines them to obtain

$$
30.8146870428359<S<30.8146870428373.
$$

Squaring this positive interval and dividing by 120,000 gives

$$
0.007912874475<\frac{S^2}{120000}<0.007912874485.
$$

The continuous minimax theorem identifies this quantity with the optimal allocation's physical worst-state risk in the continuous model. The bounds certify its printed decimal; a floating-point approximation is not a premise of the Lean proof.

## The percentage comparison

Both the continuous and displayed integer designs have relative reduction from equal allocation satisfying

$$
0.03345<1-\frac{R_{\mathrm{design}}}{R_{\mathrm{equal}}}<0.03355.
$$

The reduction therefore lies between 3.345% and 3.355%, certifying the supplement caption's “about 3.35%” comparison. It describes the stated calculated quadratic risk. No measured performance, fidelity optimum or projected-estimator risk follows from this calculation.

## Formal evidence

The source is `Continuance/SpinReadout/AllocationNumerics.lean`; the assembled declaration is `source_allocation_example_theorem`. Separate declarations certify the physical risk equalities, continuous physical risk interval and percentage comparison. All are covered by the transitive axiom audit.

`claim-registry.json` records `PUB05/ALLOCATION-NUMERICS`. The source-table correspondence check is `pub05_allocation_source_binding` in `tools/verify.py`, recorded in the current verification receipt. The original supplement and CSV remain unchanged.
