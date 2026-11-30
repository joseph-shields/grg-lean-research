# PUB01 — trajectory merging and finite images

**Source:** frozen `PUB01/paper.tex`, lines 207–210 in the cycle and transient section. **Status:** the two displayed trajectory formulas are Lean checked. The preceding prime power split and the following shell cycle inventory remain under audit.

## When two trajectories merge

The update is multiplication by $\beta$ modulo $q$. After $n$ updates, states $r$ and $s$ therefore agree exactly when their difference is killed by $\beta^n$:

$$T^n(r)=T^n(s)\quad\Longleftrightarrow\quad q\mid\beta^n(r-s).$$

Lean proves this for any positive modulus, natural base and step count, and any two canonical residues. In the integer expression, $r$ and $s$ are their canonical representatives. The test also covers $n=0$; at that step it reduces to equality of states.

## How many states remain after $n$ updates

Multiplication by $\beta^n$ maps the $q$ residues onto exactly

$$|\operatorname{im}T^n|=\frac{q}{\gcd(q,\beta^n)}$$

residues. The proof identifies the iterated update with the already checked additive scalar map. Its image cardinality is the quotient by the gcd of the modulus and the scalar. The polynomial residue lemma shows that reducing $\beta^n$ modulo $q$ leaves this gcd unchanged.

These formulas describe a **finite step**. The source's maximum transient entry time, eventual image size and shell cycle counts require additional claims about prime power factors and multiplicative orders. They have not been marked checked by this page.

## A conditional bridge to the eventual image

Suppose a supplied factorization $q=q_{\rm tr}q_{\rm cyc}$ satisfies $\gcd(q_{\rm cyc},\beta)=1$ and $q_{\rm tr}\mid\beta^h$. Lean proves three consequences for every $n\ge h$:

1. Every state on the $q_{\rm tr}$ component has reached zero.
2. Multiplication by $\beta$ permutes the $q_{\rm cyc}$ component.
3. The full image has exactly $q_{\rm cyc}$ states.

These are *conditional* results: the module does not yet construct the source's complete prime power factors, prove that its displayed valuation maximum gives the least uniform $h$, or identify the Chinese remainder coordinates. The third result follows from the finite-step image formula because the gcd is exactly $q_{\rm tr}$ once that factor divides $\beta^h$.

## Exact Lean correspondence

| Source formula | Checked declaration |
| --- | --- |
| $T^n(r)=T^n(s)\iff q\mid\beta^n(r-s)$ | `trajectories_merge_iff_dvd` |
| $\lvert\operatorname{im}T^n\rvert=q/\gcd(q,\beta^n)$ | `trajectory_image_card` |
| Eventual image size, given an explicit split and divisibility bound | `eventual_image_card_of_split` |
| Cyclic-component permutation and transient-component zero | `cyclic_component_bijective`; `transient_component_zero` |

**Code:** `Continuance/NumberOcean/CycleTransient.lean`. The proof uses `modular_successor_iterate`, `scalar_reading_image_card` and `polynomial_residue_gcd`; the last two were already checked in the numbered Theorem 2 package. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Polynomial state-law proof|Theorem 2]] · [[PUB01 - Proof Package|PUB01 result map]]
