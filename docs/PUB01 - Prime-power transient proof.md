# PUB01 — prime-power transient and eventual image

**Source:** frozen `PUB01/paper.tex`, lines 201–206. **Status:** the complete prime-power split, its CRT dynamics, the printed maximum entry time and eventual image size are Lean checked for the manuscript's positive modulus and nonzero base.

## Split the actual modulus

Write the nonzero modulus as its product of **complete** prime powers. Put the entire factor $p^{v_p(q)}$ in $q_{\rm tr}$ when $p\mid\beta$, and put it in $q_{\rm cyc}$ otherwise. Lean defines both products from Mathlib's canonical factorization and proves

$$q=q_{\rm tr}q_{\rm cyc},\qquad \gcd(q_{\rm tr},q_{\rm cyc})=1,\qquad \gcd(q_{\rm cyc},\beta)=1.$$

The CRT ring equivalence then gives coordinates in $\mathbb Z/q_{\rm tr}\mathbb Z\times\mathbb Z/q_{\rm cyc}\mathbb Z$. Lean checks that **every iterate** of the full state update maps to multiplication by $\beta^n$ in each component. The cyclic component update is bijective.

## The exact transient bound

Mathlib's natural ceiling division represents the printed ratio. The maximum is taken over the primes dividing $\gcd(q,\beta)$:

$$h=\max_{p\mid\gcd(q,\beta)}\left\lceil\frac{v_p(q)}{v_p(\beta)}\right\rceil.$$

An empty set has maximum zero. The decisive Lean equivalence is

$$q_{\rm tr}\mid\beta^n\quad\Longleftrightarrow\quad h\le n.$$

Therefore every state on the transient component is zero at step $n$ exactly when $n\ge h$. At an earlier step, the component state $1$ has not reached zero. This proves **the least uniform entry time**, not just an upper bound for a chosen trajectory. When $q_{\rm tr}=1$, the condition already holds at step zero.

## Eventual image

The finite-step formula proved on the preceding page gives $\lvert\operatorname{im}T^n\rvert=q/\gcd(q,\beta^n)$. Lean instantiates the canonical split and proves the sharper equivalence

$$\lvert\operatorname{im}T^n\rvert=q_{\rm cyc}\quad\Longleftrightarrow\quad h\le n.$$

The image **sets themselves** first stabilize at $h$: Lean proves $\operatorname{im}T^n=\operatorname{im}T^h$ exactly when $h\le n$. Their nestedness and equal finite cardinalities prove the forward stabilization; the converse follows from the exact size test. The CRT coordinates identify the zero transient component and the permuted cyclic component. When $q_{\rm cyc}=1$, the eventual image is the single zero state.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| Products of complete prime powers and $q=q_{\rm tr}q_{\rm cyc}$ | `transientFactor`; `cyclicFactor`; `transient_mul_cyclic` |
| Coprimality and CRT coordinate update at every step | `cyclic_factor_coprime`; `transient_cyclic_coprime`; `chinese_remainder_iterate` |
| Printed valuation maximum and empty maximum convention | `transientEntry`; `transient_entry_source_form` |
| Exact killing threshold and maximum entry time | `transient_factor_dvd_pow_iff`; `transient_all_zero_iff` |
| Eventual image size, first occurrence and equality of image sets | `eventual_image_card`; `image_card_eq_eventual_iff`; `image_stabilizes_iff` |

**Code:** `Continuance/NumberOcean/CycleTransient.lean`. All source assumptions $q,\beta\ge2$ satisfy the formal nonzero assumptions. The following unit-base shell cycle inventory at lines 211–212 remains a separate open audit. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Trajectory merging and image proof|Finite-step formulas]] · [[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
