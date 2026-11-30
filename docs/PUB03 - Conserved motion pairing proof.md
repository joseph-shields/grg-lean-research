# PUB03 — conserved relative-motion pairing

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Lemma 3.1 — Conserved relative-motion pairing|Lemma 3.1]].
**Status:** Lean checked under the stated Jacobi model. Independent mathematical
review remains open.

## Objects and assumptions

| Symbol | Meaning |
| --- | --- |
| $I$ | A convex time interval, including any admitted endpoints |
| $d$ | Number of independent connecting vectors |
| $X(t)$ | Their $d\times d$ position matrix |
| $V(t)$ | Their velocity matrix, $X'(t)$ |
| $\mathcal T(t)$ | Symmetric tidal operator, $\mathcal T(t)^T=\mathcal T(t)$ |
| $W(t)$ | $X(t)^TV(t)-V(t)^TX(t)$ |

The derivative hypotheses state the Jacobi equation as $X'=V$ and
$V'=-\mathcal T X$. They are entrywise within-interval derivatives. This
form covers endpoints without extending the motion beyond the stated time
interval. This lemma does not require $X$ to be invertible; the later inverse
theorem does.

## Why $W$ is constant

1. Transposition reverses the two products, so $W^T=-W$. This fixes the
   record's sign convention.
2. Differentiate each matrix entry. The two velocity products cancel:

   $$W'=V^TV+X^TV'-V'^TX-V^TV=X^TV'-V'^TX.$$

3. Substitute $V'=-\mathcal T X$. Since $\mathcal T^T=\mathcal T$,

   $$W'=-X^T\mathcal T X+X^T\mathcal T^TX=0.$$

4. A real-valued entry with zero derivative everywhere on a convex
   interval is constant there by the mean-value inequality. Apply this to
   every entry to obtain $W(t_1)=W(t_2)$ for any $t_1,t_2\in I$.

## Exact Lean correspondence

All declarations are in `Continuance.TidalReconstruction`.

| Manuscript component | Checked declaration |
| --- | --- |
| Definition and sign convention of $W$ | `relativeMotionPairing`, `relative_motion_pairing_skew` |
| Symmetric-tide cancellation | `jacobi_skew_acceleration_zero` |
| Entrywise product form | `relative_motion_pairing_entry` |
| Constancy throughout the interval | `relative_motion_pairing_conserved` |

Formal file: `Continuance/TidalReconstruction/Wronskian.lean`.
The Lean theorem assumes a convex set $I$, an entrywise derivative of $X$
equal to $V$, an entrywise derivative of $V$ equal to $-\mathcal T X$, and
symmetry of $\mathcal T$ at each time in $I$. These are exactly the
analytic conditions used by the manuscript's $C^2$ Jacobi motion. The
theorem concludes equality of the full matrices at any two times in $I$.
The current build and axiom receipt provide formal verification; the
supplied finite tests are separate implementation checks.

[[PUB03 - Proof Package|PUB03 package]] · [[Proof standard|Evidence labels]]
