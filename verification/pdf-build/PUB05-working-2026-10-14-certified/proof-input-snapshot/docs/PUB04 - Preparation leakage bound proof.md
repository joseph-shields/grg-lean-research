# PUB04 — preparation leakage bound

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 8.1 — Preparation-leakage bound|Proposition 8.1]].
**Formal status:** Lean checked under normalized actual and nominal class laws, positive contrast and a nominal design that isolates the selected sector. The exact class-response range appears in the bound.

## One signed preparation error

Let $e_s$ be a signed class-law error with $\sum_s e_s=0$. Define its total variation as $\epsilon=\tfrac12\sum_s|e_s|$. Let $Y_s$ lie between a lower and an upper response value. `zero_mass_readout_range_bound` proves

$$\left|\sum_s e_sY_s\right|\leq\epsilon(\text{upper}-\text{lower}).$$

The proof subtracts the midpoint of the response interval from every $Y_s$. Because the error has zero total mass, this leaves $\sum_s e_sY_s$ unchanged. Every centered $Y_s$ has magnitude at most half the interval width; the triangle inequality then gives the result. `preparation_leakage_max_min_bound` takes the actual maximum and minimum of the finite class table, exactly as in the manuscript.

## Two preparations and the measured sector

If actual and nominal plus/minus class laws each sum to one, `normalized_preparation_error_zero_mass` proves both errors have zero total mass. `normalized_preparation_leakage_bound` combines their contributions and divides by the positive design contrast $D_l$:

$$|\widehat F_l-F_l|\leq
\frac{\epsilon_++\epsilon_-}{D_l}
\left(\max_sY_s-\min_sY_s\right).$$

`preparation_leakage_sector_bound` states the same inequality for a nominal design whose ideal normalized contrast is the selected sector value. This isolation premise is supplied by the earlier preparation result; the concrete 240-root graph binding remains an open task under Proposition 4.1.

The readout range is the actual finite class-response range, or an independent bound on it. Uniform marginals alone do not control the joint preparation error. This deterministic inequality does not assign a variance or a physical error rate.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
