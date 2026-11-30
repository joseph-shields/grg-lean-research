# PUB01 — invertible sliding-word transfer proof

**Result:** Theorem 9. **Status:** Lean checked for a positive modulus, base greater than one and positive word width.

## Claim in plain language

Take a periodic sequence of canonical remainders of length $L$ that follows the one-digit update. Read a $k$-digit word at **every original index**, wrapping around the cycle. The word signal is a linear transform of the remainder signal. No Fourier coefficient is lost, and the transform is invertible on the entire $L$-dimensional complex space of periodic signals. Its singular values and Euclidean condition number obey the intervals printed in the paper.

## Proof

The checked quotient–remainder identity, applied after $k$ actual digit updates, gives

$$qW_k(r_n)=\beta^k r_n-r_{n+k}.$$

Lean represents the periodic indices by `ZMod L`. Its `cycleDFT` uses the paper's unnormalized **negative-exponent** Fourier convention. Reindexing the finite sum shows that a forward shift by $k$ multiplies the coefficient at $j$ by $e^{2\pi ijk/L}$. Applying the DFT to the pointwise identity gives exactly

$$\widehat W_{k,j}=\frac{\beta^k-e^{2\pi ijk/L}}q\widehat r_j.$$

The phase has norm one. Since $\beta^k>1$, the numerator cannot vanish; hence the two Fourier coefficients are zero together.

For the **complete** periodic-signal space, Lean defines the linear map $A=(\beta^k I-S^k)/q$, where $S^k$ is the circular coordinate shift. It proves $S^k$ preserves the Euclidean norm. The triangle and reverse-triangle inequalities then give, for every complex signal $x$,

$$\frac{\beta^k-1}{q}\lVert x\rVert_2\leq\lVert Ax\rVert_2\leq\frac{\beta^k+1}{q}\lVert x\rVert_2.$$

The positive lower bound proves injectivity, hence bijectivity in this finite-dimensional space. Lean applies the same lower and upper bounds to an eigenvector of $A^*A$ for each of the $L$ singular values, giving the paper's interval. The forward and inverse operator-norm bounds give the stated condition-number bound. A separate equality identifies $A$ applied to the **actual cycle remainder signal** with its sliding-word signal, so this whole-space operator is the extension of the quotient construction used in the Fourier statement.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| One-digit cycle implies the actual $k$-step update | `digit_cycle_is_block_cycle` |
| Printed negative-exponent DFT and positive shift phase | `cycleDFT`; `cycle_dft_forward_shift`; `cycle_phase_eq_exponential` |
| Exact sliding-word Fourier formula | `sliding_word_source_dft_formula` |
| Coincidence of spectral zeros | `sliding_word_dft_zero_iff` |
| Complete-signal operator equals the actual cycle word signal | `slidingTransfer`; `sliding_transfer_on_cycle` |
| Each of the $L$ singular values lies in the interval | `sliding_transfer_singular_value_bounds` |
| Euclidean condition-number bound | `sliding_transfer_condition_bound` |
| Numbered clauses together | `invertible_sliding_word_transfer` |

**Scope:** `L>0` and `q>0` are represented by `NeZero`; `β>1` and `k>0` are explicit. The cycle need not be declared minimal: every genuine period works. The all-signals operator is defined on the complex Euclidean space, while actual remainder and word signals are its integer-valued members. The source's intermediate statement that normalized DFT multiplier **magnitudes equal** the singular values is not separately formalized; the numbered interval and condition-number conclusions are proved directly from the same operator's Euclidean bounds. Independent mathematical review remains open.

**Code:** `Continuance/NumberOcean/SpectralTransfer.lean` and `Continuance/NumberOcean/SpectralOperator.lean`.  
**Source:** preserved original review snapshot `PUB01/paper.tex`, Theorem 9 and proof, lines 403–424.

[[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All proof packages]]
